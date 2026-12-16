'use strict';

const assert = require('node:assert/strict');
const http = require('node:http');
const crypto = require('node:crypto');
const { webcrypto } = crypto;
const jsQR = require('./vendor/jsQR.js');
const { createApp, encodeQR, renderQrSvg, renderQrTerminal, deriveAuthToken } = require('./live-qr.js');

function modulesToRgba(qr, scale = 4, quiet = 4) {
  const full = qr.size + quiet * 2;
  const imgSize = full * scale;
  const rgba = new Uint8ClampedArray(imgSize * imgSize * 4);
  rgba.fill(255);
  for (let r = 0; r < qr.size; r++) {
    for (let c = 0; c < qr.size; c++) {
      if (qr.modules[r * qr.size + c] !== 1) continue;
      for (let dy = 0; dy < scale; dy++) {
        const py = (r + quiet) * scale + dy;
        for (let dx = 0; dx < scale; dx++) {
          const px = (c + quiet) * scale + dx;
          const idx = (py * imgSize + px) * 4;
          rgba[idx] = 0;
          rgba[idx + 1] = 0;
          rgba[idx + 2] = 0;
          rgba[idx + 3] = 255;
        }
      }
    }
  }
  return { data: rgba, width: imgSize, height: imgSize };
}

function testQrEncoderClosedLoop() {
  const cases = [
    { label: 'V1 短文本', text: 'hello' },
    { label: 'V3-4 URL', text: 'https://example.com/login?token=abc123&from=mobile' },
    { label: 'UTF-8 中文与 Emoji', text: '你好，世界！中文 UTF-8 二维码实时投递测试 🚀' },
    { label: 'V7+ 长 URL (18-bit Version Info)', text: 'https://qr.example.com/auth/callback?' + 'k=v123456789&'.repeat(24) },
    { label: 'V15+ 超长多块交错文本 (16-bit 长度字段)', text: ('LiveQR-Block-Interleave-Test-2026#').repeat(26) },
  ];

  for (const c of cases) {
    const qr = encodeQR(c.text);
    const { data, width, height } = modulesToRgba(qr, 4, 4);
    const decoded = jsQR(data, width, height);
    assert.ok(decoded, `jsQR 解码失败: ${c.label} (version=${qr.version})`);
    assert.equal(decoded.data, c.text, `解码内容不一致: ${c.label}`);

    const svg = renderQrSvg(c.text);
    assert.match(svg, /^<svg[^>]+><rect[^>]+><path[^>]+><\/svg>$/, `SVG 结构不合法: ${c.label}`);

    const term = renderQrTerminal(c.text);
    assert.ok(term.includes('█') || term.includes('▀') || term.includes('▄'), `终端二维码输出异常: ${c.label}`);
    console.log(`  ✓ [QR 闭环] ${c.label} -> Version ${qr.version} (${qr.size}x${qr.size})`);
  }

  assert.ok(encodeQR(cases[3].text).version >= 7, '长 URL 应触发 Version >= 7');
  assert.ok(encodeQR(cases[4].text).version >= 15, '超长文本应触发 Version >= 15');
}

function httpRequest(url, options = {}, bodyStr = null) {
  return new Promise((resolve, reject) => {
    const req = http.request(url, options, (res) => {
      const chunks = [];
      res.on('data', (d) => chunks.push(d));
      res.on('end', () => {
        resolve({
          status: res.statusCode,
          headers: res.headers,
          body: Buffer.concat(chunks).toString('utf8'),
        });
      });
    });
    req.on('error', reject);
    if (bodyStr !== null) req.write(bodyStr);
    req.end();
  });
}

async function deriveWebAesKey(secret) {
  const hash = await webcrypto.subtle.digest('SHA-256', new TextEncoder().encode('liveqr-enc:' + secret));
  return webcrypto.subtle.importKey('raw', hash, { name: 'AES-GCM' }, false, ['encrypt', 'decrypt']);
}

async function webEncrypt(aesKey, text) {
  const iv = webcrypto.getRandomValues(new Uint8Array(12));
  const ctBuf = await webcrypto.subtle.encrypt(
    { name: 'AES-GCM', iv },
    aesKey,
    new TextEncoder().encode(text)
  );
  return {
    iv: Buffer.from(iv).toString('base64url'),
    ct: Buffer.from(ctBuf).toString('base64url'),
  };
}

async function webDecrypt(aesKey, ivStr, ctStr) {
  const iv = Buffer.from(ivStr, 'base64url');
  const ct = Buffer.from(ctStr, 'base64url');
  const plainBuf = await webcrypto.subtle.decrypt({ name: 'AES-GCM', iv }, aesKey, ct);
  return new TextDecoder().decode(plainBuf);
}

async function testE2eeHttpAndPoll() {
  const secret = 'test-shared-secret-2026';
  const { server, authToken, closeAll } = createApp({ port: 0, host: '127.0.0.1', secret });
  assert.equal(authToken, deriveAuthToken(secret));

  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve));
  const { port } = server.address();
  const base = `http://127.0.0.1:${port}`;

  try {
    // 1. 静态入口、内联脚本语法与微信跳转特性校验、离线解码库
    const home = await httpRequest(`${base}/`);
    const upload = await httpRequest(`${base}/u`);
    assert.equal(home.status, 200);
    assert.equal(upload.status, 200);
    assert.match(home.headers['content-type'], /text\/html/);

    const scriptMatch = upload.body.match(/<script>\s*([\s\S]*?)<\/script>/);
    assert.ok(scriptMatch && scriptMatch[1], '未找到内联前端脚本');
    new Function(scriptMatch[1]); // 校验零语法错误
    for (const kw of ['autoOpenCheck', 'openTargetBtn', 'renderQrPngDataUrl', 'weixin://', 'wxaurl\\.cn', 'MicroMessenger', 'zoomRange', 'zoomBar', 'enhanceContrast', 'decodeCanvasEnhanced', 'WindowsWechat']) {
      assert.ok(upload.body.includes(kw), `页面缺少接收端微信跳转特性关键字: ${kw}`);
    }
    for (const oldKw of ['openWxBtn', 'autoWxCheck']) {
      assert.ok(!upload.body.includes(oldKw), `页面不应再包含已移除的上传端微信控件: ${oldKw}`);
    }

    const jsQrRes = await httpRequest(`${base}/vendor/jsQR.js`);
    assert.equal(jsQrRes.status, 200);
    assert.ok(jsQrRes.body.length > 100000);

    // 2. 鉴权失败（无 x-auth 或错误 x-auth）均返回 403
    const pollNoAuth = await httpRequest(`${base}/api/poll?since=-1`);
    const pollBadAuth = await httpRequest(`${base}/api/poll?since=-1`, { headers: { 'x-auth': 'bad' } });
    const pushNoAuth = await httpRequest(
      `${base}/api/push`,
      { method: 'POST', headers: { 'content-type': 'application/json' } },
      JSON.stringify({ iv: 'aa', ct: 'bb' })
    );
    assert.equal(pollNoAuth.status, 403);
    assert.equal(pollBadAuth.status, 403);
    assert.equal(pushNoAuth.status, 403);

    // 3. 参数校验（无效 iv/ct）
    const badIv = await httpRequest(
      `${base}/api/push`,
      { method: 'POST', headers: { 'content-type': 'application/json', 'x-auth': authToken } },
      JSON.stringify({ iv: 'not$valid', ct: 'abc' })
    );
    assert.equal(badIv.status, 400);

    // 4. 初始轮询立刻返回 seq: 0
    const initRes = await httpRequest(`${base}/api/poll?since=-1`, { headers: { 'x-auth': authToken } });
    assert.equal(initRes.status, 200);
    const initData = JSON.parse(initRes.body);
    assert.equal(initData.seq, 0);

    // 5. AES-256-GCM 端到端加密推送与长轮询唤醒
    const aesKey = await deriveWebAesKey(secret);
    const wrongKey = await deriveWebAesKey('wrong-secret');
    const plain = 'https://pay-or-login.example.com/auth?code=中文测试🔒';
    const encPayload = await webEncrypt(aesKey, plain);

    const waitPromise = httpRequest(`${base}/api/poll?since=0&timeout=5000`, {
      headers: { 'x-auth': authToken },
    });
    await new Promise((r) => setTimeout(r, 120));

    const pushRes = await httpRequest(
      `${base}/api/push`,
      { method: 'POST', headers: { 'content-type': 'application/json', 'x-auth': authToken } },
      JSON.stringify(encPayload)
    );
    assert.equal(pushRes.status, 200);
    // 确保服务端响应不包含任何明文
    assert.ok(!pushRes.body.includes('中文测试'), '推送响应不应包含明文');

    const wakeRes = await waitPromise;
    assert.equal(wakeRes.status, 200);
    assert.ok(!wakeRes.body.includes('中文测试'), '轮询响应不应包含明文');

    const wakeData = JSON.parse(wakeRes.body);
    assert.equal(wakeData.seq, 1);
    const decrypted = await webDecrypt(aesKey, wakeData.iv, wakeData.ct);
    assert.equal(decrypted, plain);

    // 错误密钥解密必须抛错
    await assert.rejects(() => webDecrypt(wrongKey, wakeData.iv, wakeData.ct));

    // 6. 超时返回 unchanged: true
    const timeoutRes = await httpRequest(`${base}/api/poll?since=1&timeout=1000`, {
      headers: { 'x-auth': authToken },
    });
    assert.equal(timeoutRes.status, 200);
    const timeoutData = JSON.parse(timeoutRes.body);
    assert.equal(timeoutData.unchanged, true);
    assert.equal(timeoutData.seq, 1);

    // 7. /healthz 不暴露密钥或密文
    const healthRes = await httpRequest(`${base}/healthz`);
    assert.equal(healthRes.status, 200);
    assert.ok(!healthRes.body.includes(secret));
    assert.ok(!healthRes.body.includes(wakeData.ct));

    console.log('  ✓ [E2EE 加密闭环] 鉴权拦截、AES-256-GCM 加解密、长轮询唤醒与防泄漏全部通过');
  } finally {
    await closeAll();
  }
}

async function main() {
  console.log('开始运行 Live-QR 极简端到端加密版测试…');
  testQrEncoderClosedLoop();
  await testE2eeHttpAndPoll();
  console.log('全部测试通过！');
}

main().catch((err) => {
  console.error('测试失败:', err);
  process.exit(1);
});
