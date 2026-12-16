'use strict';

const http = require('node:http');
const https = require('node:https');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const os = require('node:os');

// ============================================================================
// 1. 自包含纯 JS QR Code 编码器（前后端共用一份源码，ISO/IEC 18004 Byte UTF-8 M级）
// ============================================================================

function createQrEngine() {
  const GF_EXP = new Uint8Array(512);
  const GF_LOG = new Uint8Array(256);
  {
    let x = 1;
    for (let i = 0; i < 255; i++) {
      GF_EXP[i] = x;
      GF_LOG[x] = i;
      x <<= 1;
      if (x & 0x100) x ^= 0x11d;
    }
    for (let i = 255; i < 512; i++) {
      GF_EXP[i] = GF_EXP[i - 255];
    }
  }

  function gfMul(a, b) {
    if (a === 0 || b === 0) return 0;
    return GF_EXP[GF_LOG[a] + GF_LOG[b]];
  }

  const RS_POLY_CACHE = new Map();
  function rsGenPoly(ecLen) {
    if (RS_POLY_CACHE.has(ecLen)) return RS_POLY_CACHE.get(ecLen);
    let poly = [1];
    for (let i = 0; i < ecLen; i++) {
      const next = new Array(poly.length + 1).fill(0);
      const factor = GF_EXP[i];
      for (let j = 0; j < poly.length; j++) {
        next[j] ^= poly[j];
        next[j + 1] ^= gfMul(poly[j], factor);
      }
      poly = next;
    }
    RS_POLY_CACHE.set(ecLen, poly);
    return poly;
  }

  function rsEncode(data, ecLen) {
    const gen = rsGenPoly(ecLen);
    const res = new Uint8Array(data.length + ecLen);
    res.set(data, 0);
    for (let i = 0; i < data.length; i++) {
      const coef = res[i];
      if (coef !== 0) {
        for (let j = 1; j < gen.length; j++) {
          res[i + j] ^= gfMul(gen[j], coef);
        }
      }
    }
    return res.slice(data.length);
  }

  // EC Level M 分块参数表（Version 1..40）：[ecPerBlock, g1Blocks, g1DataCW, g2Blocks, g2DataCW]
  const QR_M_TABLE = [
    null,
    [10, 1, 16, 0, 0],     // V1
    [16, 1, 28, 0, 0],     // V2
    [26, 1, 44, 0, 0],     // V3
    [18, 2, 32, 0, 0],     // V4
    [24, 2, 43, 0, 0],     // V5
    [16, 4, 27, 0, 0],     // V6
    [18, 4, 31, 0, 0],     // V7
    [22, 2, 38, 2, 39],    // V8
    [22, 3, 36, 2, 37],    // V9
    [26, 4, 43, 1, 44],    // V10
    [30, 1, 50, 4, 51],    // V11
    [22, 6, 36, 2, 37],    // V12
    [22, 8, 37, 1, 38],    // V13
    [24, 4, 40, 5, 41],    // V14
    [24, 5, 41, 5, 42],    // V15
    [28, 7, 45, 3, 46],    // V16
    [28, 10, 46, 1, 47],   // V17
    [26, 9, 43, 4, 44],    // V18
    [26, 3, 44, 11, 45],   // V19
    [26, 3, 41, 13, 42],   // V20
    [26, 17, 42, 0, 0],    // V21
    [28, 17, 46, 0, 0],    // V22
    [28, 4, 47, 14, 48],   // V23
    [28, 6, 45, 14, 46],   // V24
    [28, 8, 47, 13, 48],   // V25
    [28, 19, 46, 4, 47],   // V26
    [28, 22, 45, 3, 46],   // V27
    [28, 3, 45, 23, 46],   // V28
    [28, 21, 45, 7, 46],   // V29
    [28, 19, 47, 10, 48],  // V30
    [28, 2, 46, 29, 47],   // V31
    [28, 10, 46, 23, 47],  // V32
    [28, 14, 46, 21, 47],  // V33
    [28, 14, 46, 23, 47],  // V34
    [28, 12, 47, 26, 48],  // V35
    [28, 6, 47, 34, 48],   // V36
    [28, 29, 46, 14, 47],  // V37
    [28, 13, 46, 32, 47],  // V38
    [28, 40, 47, 7, 48],   // V39
    [28, 18, 47, 31, 48],  // V40
  ];

  const ALIGN_POS = [
    null,
    [],
    [6, 18],
    [6, 22],
    [6, 26],
    [6, 30],
    [6, 34],
    [6, 22, 38],
    [6, 24, 42],
    [6, 26, 46],
    [6, 28, 50],
    [6, 30, 54],
    [6, 32, 58],
    [6, 34, 62],
    [6, 26, 46, 66],
    [6, 26, 48, 70],
    [6, 26, 50, 74],
    [6, 30, 54, 78],
    [6, 30, 56, 82],
    [6, 30, 58, 86],
    [6, 34, 62, 90],
    [6, 28, 50, 72, 94],
    [6, 26, 50, 74, 98],
    [6, 30, 54, 78, 102],
    [6, 28, 54, 80, 106],
    [6, 32, 58, 84, 110],
    [6, 30, 58, 86, 114],
    [6, 34, 62, 90, 118],
    [6, 26, 50, 74, 98, 122],
    [6, 30, 54, 78, 102, 126],
    [6, 26, 52, 78, 104, 130],
    [6, 30, 56, 82, 108, 134],
    [6, 34, 60, 86, 112, 138],
    [6, 30, 58, 86, 114, 142],
    [6, 34, 62, 90, 118, 146],
    [6, 30, 54, 78, 102, 126, 150],
    [6, 24, 50, 76, 102, 128, 154],
    [6, 28, 54, 80, 106, 132, 158],
    [6, 32, 58, 84, 110, 136, 162],
    [6, 26, 54, 82, 110, 138, 166],
    [6, 30, 58, 86, 114, 142, 170],
  ];

  const utf8Encoder = new TextEncoder();

  function selectVersion(byteLen) {
    for (let v = 1; v <= 40; v++) {
      const [, g1B, g1D, g2B, g2D] = QR_M_TABLE[v];
      const totalDataBytes = g1B * g1D + g2B * g2D;
      const countBits = v <= 9 ? 8 : 16;
      if (4 + countBits + byteLen * 8 <= totalDataBytes * 8) {
        return v;
      }
    }
    throw new Error('文本超出二维码最大容量');
  }

  function buildCodewords(bytes, version) {
    const [ecPerBlock, g1B, g1D, g2B, g2D] = QR_M_TABLE[version];
    const totalDataBytes = g1B * g1D + g2B * g2D;
    const totalDataBits = totalDataBytes * 8;

    const bits = [];
    const pushBits = (val, len) => {
      for (let i = len - 1; i >= 0; i--) {
        bits.push((val >> i) & 1);
      }
    };

    pushBits(0b0100, 4);
    pushBits(bytes.length, version <= 9 ? 8 : 16);
    for (let i = 0; i < bytes.length; i++) {
      pushBits(bytes[i], 8);
    }

    const termLen = Math.min(4, totalDataBits - bits.length);
    for (let i = 0; i < termLen; i++) bits.push(0);
    while (bits.length % 8 !== 0) bits.push(0);

    const dataCW = new Uint8Array(totalDataBytes);
    let byteIdx = 0;
    for (let i = 0; i < bits.length; i += 8) {
      let b = 0;
      for (let k = 0; k < 8; k++) b = (b << 1) | bits[i + k];
      dataCW[byteIdx++] = b;
    }
    let padToggle = 0;
    while (byteIdx < totalDataBytes) {
      dataCW[byteIdx++] = padToggle === 0 ? 0xec : 0x11;
      padToggle ^= 1;
    }

    const blocks = [];
    let offset = 0;
    for (let i = 0; i < g1B; i++) {
      const slice = dataCW.slice(offset, offset + g1D);
      offset += g1D;
      blocks.push({ data: slice, ec: rsEncode(slice, ecPerBlock) });
    }
    for (let i = 0; i < g2B; i++) {
      const slice = dataCW.slice(offset, offset + g2D);
      offset += g2D;
      blocks.push({ data: slice, ec: rsEncode(slice, ecPerBlock) });
    }

    const out = [];
    const maxDataLen = Math.max(g1D, g2D);
    for (let i = 0; i < maxDataLen; i++) {
      for (let b = 0; b < blocks.length; b++) {
        if (i < blocks[b].data.length) out.push(blocks[b].data[i]);
      }
    }
    for (let i = 0; i < ecPerBlock; i++) {
      for (let b = 0; b < blocks.length; b++) {
        out.push(blocks[b].ec[i]);
      }
    }
    return out;
  }

  function drawFinder(modules, isFunc, size, top, left) {
    for (let r = -1; r <= 7; r++) {
      for (let c = -1; c <= 7; c++) {
        const rr = top + r;
        const cc = left + c;
        if (rr < 0 || rr >= size || cc < 0 || cc >= size) continue;
        const onBorder = r === 0 || r === 6 || c === 0 || c === 6;
        const inCore = r >= 2 && r <= 4 && c >= 2 && c <= 4;
        const inBox = r >= 0 && r <= 6 && c >= 0 && c <= 6;
        modules[rr * size + cc] = inBox && (onBorder || inCore) ? 1 : 0;
        isFunc[rr * size + cc] = 1;
      }
    }
  }

  function drawAlignment(modules, isFunc, size, cr, cc) {
    for (let r = -2; r <= 2; r++) {
      for (let c = -2; c <= 2; c++) {
        const rr = cr + r;
        const cc2 = cc + c;
        const dist = Math.max(Math.abs(r), Math.abs(c));
        modules[rr * size + cc2] = dist === 2 || dist === 0 ? 1 : 0;
        isFunc[rr * size + cc2] = 1;
      }
    }
  }

  function reserveFormatAndVersion(isFunc, version, size) {
    for (let i = 0; i <= 8; i++) {
      if (i !== 6) {
        isFunc[8 * size + i] = 1;
        isFunc[i * size + 8] = 1;
      }
    }
    for (let i = size - 8; i < size; i++) isFunc[8 * size + i] = 1;
    for (let i = size - 7; i < size; i++) isFunc[i * size + 8] = 1;
    if (version >= 7) {
      for (let i = 0; i < 6; i++) {
        for (let j = 0; j < 3; j++) {
          isFunc[i * size + (size - 11 + j)] = 1;
          isFunc[(size - 11 + j) * size + i] = 1;
        }
      }
    }
  }

  function writeFormatInfo(modules, size, maskId) {
    const data = maskId & 0x07;
    let rem = data << 10;
    for (let i = 4; i >= 0; i--) {
      if (rem & (1 << (i + 10))) rem ^= 0x537 << i;
    }
    const bits = ((data << 10) | rem) ^ 0x5412;

    for (let i = 0; i < 15; i++) {
      const bit = (bits >> i) & 1;
      if (i < 6) modules[i * size + 8] = bit;
      else if (i < 8) modules[(i + 1) * size + 8] = bit;
      else if (i === 8) modules[8 * size + 7] = bit;
      else modules[8 * size + (14 - i)] = bit;

      if (i < 8) modules[8 * size + (size - 1 - i)] = bit;
      else modules[(size - 15 + i) * size + 8] = bit;
    }
  }

  function writeVersionInfo(modules, version, size) {
    if (version < 7) return;
    let rem = version << 12;
    for (let i = 5; i >= 0; i--) {
      if (rem & (1 << (i + 12))) rem ^= 0x1f25 << i;
    }
    const bits = (version << 12) | rem;
    for (let i = 0; i < 18; i++) {
      const bit = (bits >> i) & 1;
      const a = size - 11 + (i % 3);
      const b = Math.floor(i / 3);
      modules[b * size + a] = bit;
      modules[a * size + b] = bit;
    }
  }

  function maskCond(maskId, r, c) {
    switch (maskId) {
      case 0: return (r + c) % 2 === 0;
      case 1: return r % 2 === 0;
      case 2: return c % 3 === 0;
      case 3: return (r + c) % 3 === 0;
      case 4: return (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0;
      case 5: return ((r * c) % 2) + ((r * c) % 3) === 0;
      case 6: return (((r * c) % 2) + ((r * c) % 3)) % 2 === 0;
      case 7: return (((r + c) % 2) + ((r * c) % 3)) % 2 === 0;
      default: return false;
    }
  }

  function penaltyScore(modules, size) {
    let score = 0;
    for (let r = 0; r < size; r++) {
      let runColor = modules[r * size];
      let runLen = 1;
      for (let c = 1; c < size; c++) {
        const v = modules[r * size + c];
        if (v === runColor) {
          runLen++;
        } else {
          if (runLen >= 5) score += 3 + (runLen - 5);
          runColor = v;
          runLen = 1;
        }
      }
      if (runLen >= 5) score += 3 + (runLen - 5);
    }
    for (let c = 0; c < size; c++) {
      let runColor = modules[c];
      let runLen = 1;
      for (let r = 1; r < size; r++) {
        const v = modules[r * size + c];
        if (v === runColor) {
          runLen++;
        } else {
          if (runLen >= 5) score += 3 + (runLen - 5);
          runColor = v;
          runLen = 1;
        }
      }
      if (runLen >= 5) score += 3 + (runLen - 5);
    }
    for (let r = 0; r < size - 1; r++) {
      for (let c = 0; c < size - 1; c++) {
        const v = modules[r * size + c];
        if (
          v === modules[r * size + c + 1] &&
          v === modules[(r + 1) * size + c] &&
          v === modules[(r + 1) * size + c + 1]
        ) {
          score += 3;
        }
      }
    }
    const checkLine = (getVal) => {
      for (let i = 0; i <= size - 11; i++) {
        if (
          getVal(i) === 1 && getVal(i + 1) === 0 &&
          getVal(i + 2) === 1 && getVal(i + 3) === 1 && getVal(i + 4) === 1 &&
          getVal(i + 5) === 0 && getVal(i + 6) === 1 &&
          getVal(i + 7) === 0 && getVal(i + 8) === 0 && getVal(i + 9) === 0 && getVal(i + 10) === 0
        ) score += 40;
        if (
          getVal(i) === 0 && getVal(i + 1) === 0 && getVal(i + 2) === 0 && getVal(i + 3) === 0 &&
          getVal(i + 4) === 1 && getVal(i + 5) === 0 &&
          getVal(i + 6) === 1 && getVal(i + 7) === 1 && getVal(i + 8) === 1 &&
          getVal(i + 9) === 0 && getVal(i + 10) === 1
        ) score += 40;
      }
    };
    for (let r = 0; r < size; r++) checkLine((c) => modules[r * size + c]);
    for (let c = 0; c < size; c++) checkLine((r) => modules[r * size + c]);
    let dark = 0;
    for (let i = 0; i < modules.length; i++) if (modules[i]) dark++;
    const pct = (dark * 100) / modules.length;
    score += Math.floor(Math.abs(pct - 50) / 5) * 10;
    return score;
  }

  function encodeQR(text) {
    const bytes = utf8Encoder.encode(String(text));
    const version = selectVersion(bytes.length);
    const size = 17 + version * 4;
    const base = new Uint8Array(size * size);
    const isFunc = new Uint8Array(size * size);

    drawFinder(base, isFunc, size, 0, 0);
    drawFinder(base, isFunc, size, 0, size - 7);
    drawFinder(base, isFunc, size, size - 7, 0);

    for (let i = 8; i < size - 8; i++) {
      const v = i % 2 === 0 ? 1 : 0;
      base[6 * size + i] = v;
      isFunc[6 * size + i] = 1;
      base[i * size + 6] = v;
      isFunc[i * size + 6] = 1;
    }

    const pos = ALIGN_POS[version];
    for (let i = 0; i < pos.length; i++) {
      for (let j = 0; j < pos.length; j++) {
        const r = pos[i];
        const c = pos[j];
        if ((r <= 8 && c <= 8) || (r <= 8 && c >= size - 9) || (r >= size - 9 && c <= 8)) {
          continue;
        }
        drawAlignment(base, isFunc, size, r, c);
      }
    }

    base[(4 * version + 9) * size + 8] = 1;
    isFunc[(4 * version + 9) * size + 8] = 1;

    reserveFormatAndVersion(isFunc, version, size);
    writeVersionInfo(base, version, size);

    const codewords = buildCodewords(bytes, version);
    const totalBits = codewords.length * 8;
    let bitIdx = 0;
    let dirUp = true;
    for (let col = size - 1; col >= 1; col -= 2) {
      if (col === 6) col--;
      for (let step = 0; step < size; step++) {
        const r = dirUp ? size - 1 - step : step;
        for (let dc = 0; dc < 2; dc++) {
          const c = col - dc;
          const idx = r * size + c;
          if (isFunc[idx]) continue;
          let bit = 0;
          if (bitIdx < totalBits) {
            bit = (codewords[bitIdx >> 3] >> (7 - (bitIdx & 7))) & 1;
            bitIdx++;
          }
          base[idx] = bit;
        }
      }
      dirUp = !dirUp;
    }

    let bestMask = 0;
    let bestScore = Infinity;
    let bestModules = null;

    for (let mask = 0; mask < 8; mask++) {
      const candidate = new Uint8Array(base);
      for (let r = 0; r < size; r++) {
        for (let c = 0; c < size; c++) {
          const idx = r * size + c;
          if (!isFunc[idx] && maskCond(mask, r, c)) {
            candidate[idx] ^= 1;
          }
        }
      }
      writeFormatInfo(candidate, size, mask);
      const s = penaltyScore(candidate, size);
      if (s < bestScore) {
        bestScore = s;
        bestMask = mask;
        bestModules = candidate;
      }
    }

    return { version, size, mask: bestMask, modules: bestModules };
  }

  function renderQrSvg(text, quietZone = 2) {
    const { size, modules } = encodeQR(text);
    const full = size + quietZone * 2;
    const parts = [];
    for (let r = 0; r < size; r++) {
      let c = 0;
      while (c < size) {
        if (modules[r * size + c] === 1) {
          const start = c;
          while (c < size && modules[r * size + c] === 1) c++;
          const w = c - start;
          parts.push(`M${start + quietZone},${r + quietZone}h${w}v1h-${w}z`);
        } else {
          c++;
        }
      }
    }
    return (
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${full} ${full}" ` +
      `shape-rendering="crispEdges" role="img" aria-label="QR Code">` +
      `<rect width="${full}" height="${full}" fill="#ffffff"/>` +
      `<path fill="#000000" d="${parts.join('')}"/>` +
      `</svg>`
    );
  }

  return { encodeQR, renderQrSvg };
}

const { encodeQR, renderQrSvg } = createQrEngine();

function renderQrTerminal(text, quietZone = 2) {
  const { size, modules } = encodeQR(text);
  const full = size + quietZone * 2;
  const get = (r, c) => {
    const rr = r - quietZone;
    const cc = c - quietZone;
    if (rr < 0 || rr >= size || cc < 0 || cc >= size) return 0;
    return modules[rr * size + cc];
  };
  const lines = [];
  for (let r = 0; r < full; r += 2) {
    let row = '';
    for (let c = 0; c < full; c++) {
      const top = get(r, c);
      const bot = r + 1 < full ? get(r + 1, c) : 0;
      if (top && bot) row += '█';
      else if (top && !bot) row += '▀';
      else if (!top && bot) row += '▄';
      else row += ' ';
    }
    lines.push(`\x1b[30;47m${row}\x1b[0m`);
  }
  return lines.join('\n');
}

// ============================================================================
// 2. 域分离密钥派生（前后端一致：authToken 用于接口鉴权，encKey 仅留存在浏览器）
// ============================================================================

function deriveAuthToken(secret) {
  return crypto
    .createHash('sha256')
    .update('liveqr-auth:' + String(secret), 'utf8')
    .digest('base64url');
}

// ============================================================================
// 3. 极简端到端加密单页应用 HTML（无房间码 · 本地加解密 · 本地绘码）
// ============================================================================

function buildHtml(config) {
  const maxTextLen = config.maxTextLen;
  const qrEngineSrc = createQrEngine.toString();

  return `<!doctype html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover" />
  <meta name="color-scheme" content="light dark" />
  <title>Live QR — 端到端加密</title>
  <style>
    :root {
      --bg: #f5f6fa;
      --card: #ffffff;
      --text: #111827;
      --muted: #6b7280;
      --border: #e5e7eb;
      --accent: #2563eb;
      --accent-hover: #1d4ed8;
      --ok: #059669;
      --warn: #d97706;
      --danger: #dc2626;
      --soft: #eff6ff;
      --radius: 16px;
    }
    @media (prefers-color-scheme: dark) {
      :root {
        --bg: #0b0f17;
        --card: #141a24;
        --text: #f3f4f6;
        --muted: #9ca3af;
        --border: #263042;
        --accent: #3b82f6;
        --accent-hover: #2563eb;
        --soft: #172554;
      }
    }
    * { box-sizing: border-box; -webkit-tap-highlight-color: transparent; }
    html, body {
      margin: 0;
      padding: 0;
      min-height: 100dvh;
      background: var(--bg);
      color: var(--text);
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, "PingFang SC", "Microsoft YaHei", sans-serif;
      touch-action: manipulation;
    }
    body {
      display: flex;
      flex-direction: column;
      padding: 12px 12px calc(18px + env(safe-area-inset-bottom));
    }
    .wrap {
      width: 100%;
      max-width: 520px;
      margin: 0 auto;
      display: flex;
      flex-direction: column;
      gap: 12px;
    }
    .topbar {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 8px;
      padding: 4px 2px;
    }
    .brand {
      display: flex;
      align-items: center;
      gap: 8px;
      font-weight: 700;
      font-size: 16px;
    }
    .right-bar {
      display: flex;
      align-items: center;
      gap: 8px;
    }
    .badge {
      display: inline-flex;
      align-items: center;
      gap: 6px;
      font-size: 12px;
      font-weight: 600;
      padding: 4px 10px;
      border-radius: 999px;
      background: var(--card);
      border: 1px solid var(--border);
      color: var(--muted);
    }
    .dot {
      width: 8px;
      height: 8px;
      border-radius: 50%;
      background: var(--muted);
    }
    .dot.live { background: var(--ok); box-shadow: 0 0 0 3px rgba(5,150,105,0.2); }
    .dot.warn { background: var(--warn); }
    .dot.err { background: var(--danger); }

    .card {
      background: var(--card);
      border: 1px solid var(--border);
      border-radius: var(--radius);
      padding: 16px;
      display: flex;
      flex-direction: column;
      gap: 12px;
    }
    /* 二维码始终纯白底 + 足够白边，保证暗色模式下扫码率 */
    .qr-box {
      background: #ffffff;
      border-radius: 14px;
      padding: 16px;
      display: flex;
      align-items: center;
      justify-content: center;
      margin: 0 auto;
      width: 100%;
      max-width: 300px;
      aspect-ratio: 1 / 1;
      border: 1px solid #e5e7eb;
      cursor: pointer;
    }
    .qr-box.small { max-width: 220px; padding: 12px; cursor: default; }
    .qr-box svg { width: 100%; height: 100%; display: block; }

    .sub {
      text-align: center;
      color: var(--muted);
      font-size: 13px;
      line-height: 1.5;
      margin: 0;
    }
    .btn-row {
      display: grid;
      grid-template-columns: repeat(2, minmax(0, 1fr));
      gap: 10px;
    }
    button, .file-btn {
      min-height: 46px;
      border-radius: 12px;
      border: 1px solid var(--border);
      background: var(--card);
      color: var(--text);
      font-size: 14px;
      font-weight: 600;
      padding: 10px 12px;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 6px;
      text-decoration: none;
      transition: transform 0.06s ease, background 0.15s ease;
    }
    button.mini { min-height: 32px; padding: 4px 10px; font-size: 12px; border-radius: 999px; }
    button:active, .file-btn:active { transform: scale(0.98); }
    button.primary, .file-btn.primary {
      background: var(--accent);
      border-color: var(--accent);
      color: #ffffff;
    }
    button.primary:hover, .file-btn.primary:hover { background: var(--accent-hover); }
    button.active {
      background: var(--soft);
      border-color: var(--accent);
      color: var(--accent);
    }
    button.wx-btn {
      background: #07c160;
      border-color: #07c160;
      color: #ffffff;
    }
    button.wx-btn:hover { background: #06ad56; }
    .auto-wx {
      display: flex;
      align-items: center;
      gap: 8px;
      font-size: 13px;
      color: var(--muted);
      cursor: pointer;
      user-select: none;
      padding: 2px 2px 0;
    }
    .auto-wx input {
      width: 18px;
      height: 18px;
      accent-color: #07c160;
      cursor: pointer;
    }
    .file-btn { position: relative; overflow: hidden; }
    .file-btn input[type="file"] {
      position: absolute;
      inset: 0;
      opacity: 0;
      width: 100%;
      height: 100%;
      cursor: pointer;
    }

    input[type="password"], input[type="text"], textarea {
      width: 100%;
      min-height: 46px;
      border-radius: 12px;
      border: 1px solid var(--border);
      background: var(--bg);
      color: var(--text);
      padding: 10px 12px;
      font-size: 15px;
      font-family: inherit;
      outline: none;
    }
    input:focus, textarea:focus { border-color: var(--accent); }
    textarea { min-height: 84px; resize: vertical; line-height: 1.45; }

    .text-row {
      display: flex;
      align-items: center;
      gap: 8px;
      background: var(--bg);
      border: 1px solid var(--border);
      border-radius: 12px;
      padding: 8px 10px;
    }
    .text-val {
      flex: 1;
      font-size: 13px;
      word-break: break-all;
      max-height: 80px;
      overflow-y: auto;
      line-height: 1.45;
    }

    .cam-wrap {
      position: relative;
      width: 100%;
      border-radius: 14px;
      overflow: hidden;
      background: #000000;
      aspect-ratio: 4 / 3;
      display: none;
    }
    .cam-wrap.open { display: block; }
    .cam-wrap video { width: 100%; height: 100%; object-fit: cover; display: block; transform-origin: center center; transition: transform 0.1s ease-out; }
    .scan-box {
      position: absolute;
      inset: 50% auto auto 50%;
      width: 64%;
      aspect-ratio: 1 / 1;
      transform: translate(-50%, -50%);
      border: 2px solid rgba(255,255,255,0.88);
      border-radius: 16px;
      box-shadow: 0 0 0 9999px rgba(0,0,0,0.36);
      pointer-events: none;
    }
    .zoom-bar {
      display: flex;
      flex-direction: column;
      gap: 8px;
      padding: 8px 10px;
      border-radius: 12px;
      background: var(--bg);
      border: 1px solid var(--border);
    }
    .zoom-pills {
      display: grid;
      grid-template-columns: repeat(4, minmax(0, 1fr));
      gap: 6px;
    }
    .zoom-pill {
      min-height: 36px;
      font-size: 13px;
      padding: 4px 8px;
      border-radius: 10px;
    }
    .zoom-pill.active {
      background: var(--accent);
      border-color: var(--accent);
      color: #ffffff;
    }
    .zoom-slider-row {
      display: flex;
      align-items: center;
      gap: 10px;
      font-size: 12px;
      color: var(--muted);
    }
    .zoom-slider-row input[type="range"] {
      flex: 1;
      accent-color: var(--accent);
      min-height: 28px;
    }

    .hint-box {
      padding: 10px 12px;
      border-radius: 12px;
      background: var(--soft);
      border: 1px solid var(--border);
      font-size: 13px;
      line-height: 1.5;
    }

    .fs-overlay {
      position: fixed;
      inset: 0;
      z-index: 9999;
      background: #ffffff;
      color: #111827;
      display: none;
      flex-direction: column;
      align-items: center;
      justify-content: center;
      padding: 20px;
      gap: 16px;
    }
    .fs-overlay.open { display: flex; }
    .fs-overlay .fs-qr { width: min(86vw, 76vh); height: min(86vw, 76vh); }
    .fs-overlay .fs-qr svg { width: 100%; height: 100%; display: block; }
    .fs-overlay button { background: #111827; color: #ffffff; border: none; padding: 10px 22px; }

    .toast {
      position: fixed;
      left: 50%;
      bottom: calc(20px + env(safe-area-inset-bottom));
      transform: translate(-50%, 20px);
      background: #111827;
      color: #ffffff;
      padding: 10px 16px;
      border-radius: 999px;
      font-size: 13px;
      font-weight: 600;
      opacity: 0;
      pointer-events: none;
      transition: opacity 0.18s ease, transform 0.18s ease;
      z-index: 10000;
      max-width: 90vw;
      text-align: center;
    }
    .toast.show { opacity: 1; transform: translate(-50%, 0); }
    .hidden { display: none !important; }
  </style>
  <script defer src="/vendor/jsQR.js"></script>
</head>
<body>
  <div class="wrap">
    <header class="topbar">
      <div class="brand">
        <span id="brandTitle">🔒 Live QR</span>
      </div>
      <div class="right-bar">
        <button type="button" id="switchRoleBtn" class="mini hidden">去上传</button>
        <div class="badge">
          <span class="dot" id="connDot"></span>
          <span id="connText">就绪</span>
        </div>
      </div>
    </header>

    <!-- 未带密钥输入视图 -->
    <main id="authView" class="hidden">
      <section class="card">
        <p class="sub" style="font-size:14px;color:var(--text);font-weight:600;">🔒 请输入共享密钥</p>
        <p class="sub">端到端 AES-256-GCM 加密，密钥只保存在本地浏览器中</p>
        <input id="secretInput" type="password" autocomplete="off" placeholder="粘贴共享密钥或完整链接…" />
        <button type="button" class="primary" id="unlockBtn">进入</button>
      </section>
    </main>

    <!-- 观看端视图 -->
    <main id="watchView" class="hidden" style="display:flex;flex-direction:column;gap:12px;">
      <label class="auto-wx card" style="flex-direction:row;padding:12px 14px;color:var(--text);font-weight:600;">
        <input id="autoOpenCheck" type="checkbox" />
        <span>收到新码后自动打开（微信内直接跳页面）</span>
      </label>

      <section id="waitCard" class="card">
        <p class="sub" style="font-size:15px;font-weight:600;color:var(--text);">等待对方投送…</p>
        <p class="sub">全程端到端加密，服务端与隧道仅转发密文</p>
        <div id="pairWrap" class="hidden" style="display:flex;flex-direction:column;gap:8px;align-items:center;">
          <div id="pairQrBox" class="qr-box small"></div>
          <p class="sub">仅在当前设备本地绘制，不经过网络</p>
        </div>
        <div class="btn-row">
          <button type="button" class="primary" id="togglePairBtn">📲 展开手机扫码入口</button>
          <button type="button" id="copyUploadUrlBtn">📋 复制上传链接</button>
        </div>
      </section>

      <section id="liveCard" class="card hidden">
        <div id="liveQrBox" class="qr-box" title="点击全屏"></div>
        <p class="sub" style="font-size:12px;">点击全屏 · 微信内可长按/右键图片识别 · <span id="seqText">#0</span></p>
        <button type="button" id="openTargetBtn" class="wx-btn">💬 立即打开 / 跳转微信</button>
        <div class="text-row">
          <div id="liveTextVal" class="text-val"></div>
          <button type="button" class="mini" id="copyTextBtn">复制</button>
        </div>
        <div class="btn-row">
          <button type="button" id="wakeBtn">☀️ 防息屏: 关</button>
          <button type="button" id="copyUploadUrlBtn2">📋 复制上传链接</button>
        </div>
      </section>
    </main>

    <!-- 上传端视图 -->
    <main id="uploadView" class="hidden" style="display:flex;flex-direction:column;gap:12px;">
      <section class="card">
        <div id="noSubtleTip" class="hint-box hidden" style="border-color:var(--danger);">
          当前为非安全上下文（HTTP），浏览器限制加密与连续视频流。请改用 HTTPS 链接打开。
        </div>

        <div id="camControls" class="hidden" style="display:flex;flex-direction:column;gap:10px;">
          <div id="camWrap" class="cam-wrap">
            <video id="camVideo" playsinline muted autoplay></video>
            <div class="scan-box"></div>
          </div>
          <div id="zoomBar" class="zoom-bar hidden">
            <div class="zoom-pills">
              <button type="button" class="zoom-pill active" data-z="1">1x</button>
              <button type="button" class="zoom-pill" data-z="2">2x</button>
              <button type="button" class="zoom-pill" data-z="3">3x</button>
              <button type="button" class="zoom-pill" data-z="5">5x</button>
            </div>
            <div class="zoom-slider-row">
              <span>变焦</span>
              <input id="zoomRange" type="range" min="1" max="6" step="0.1" value="1" />
              <span id="zoomVal" style="min-width:34px;text-align:right;font-family:ui-monospace,monospace;">1.0x</span>
            </div>
          </div>
          <div class="btn-row">
            <button type="button" class="primary" id="toggleCamBtn">📷 开启实时连扫</button>
            <button type="button" id="flipCamBtn">🔁 切换镜头</button>
          </div>
          <button type="button" id="torchBtn" class="hidden">🔦 手电筒: 关</button>
        </div>

        <div class="btn-row">
          <label class="file-btn primary">
            <span>📷 拍照识码</span>
            <input id="captureInput" type="file" accept="image/*" capture="environment" />
          </label>
          <label class="file-btn">
            <span>🖼️ 相册 / 截图</span>
            <input id="albumInput" type="file" accept="image/*" />
          </label>
        </div>
        <p class="sub" style="font-size:12px;">远距离扫大屏：连扫可切 2x–5x 变焦，或点「拍照识码」用手机原生 5x 长焦</p>

        <div id="lastSentVal" class="text-val hidden" style="background:var(--bg);border:1px solid var(--border);border-radius:10px;padding:8px 10px;"></div>
      </section>

      <section class="card">
        <textarea id="manualText" maxlength="${maxTextLen}" placeholder="直接输入文本或链接（也支持 Ctrl+V 粘贴截图）…"></textarea>
        <button type="button" class="primary" id="sendTextBtn">🔒 加密发送</button>
      </section>
    </main>
  </div>

  <!-- 全屏层 -->
  <div id="fsOverlay" class="fs-overlay">
    <div id="fsQr" class="fs-qr"></div>
    <button type="button" id="exitFsBtn">退出全屏</button>
  </div>

  <div id="toast" class="toast"></div>

  <script>
  (() => {
    const MAX_LEN = ${maxTextLen};
    const $ = (id) => document.getElementById(id);
    const qrEngine = (${qrEngineSrc})();
    const enc = new TextEncoder();
    const dec = new TextDecoder();

    let toastTimer = null;
    function showToast(msg) {
      const el = $('toast');
      el.textContent = msg;
      el.classList.add('show');
      clearTimeout(toastTimer);
      toastTimer = setTimeout(() => el.classList.remove('show'), 2200);
    }

    function setConn(state, label) {
      const dot = $('connDot');
      dot.className = 'dot' + (state === 'live' ? ' live' : state === 'warn' ? ' warn' : state === 'err' ? ' err' : '');
      $('connText').textContent = label;
    }

    async function copyText(str) {
      if (!str) return false;
      if (navigator.clipboard && window.isSecureContext) {
        try { await navigator.clipboard.writeText(str); return true; } catch {}
      }
      const ta = document.createElement('textarea');
      ta.value = str;
      ta.setAttribute('readonly', '');
      ta.style.cssText = 'position:fixed;left:-9999px;top:0;opacity:0;';
      document.body.appendChild(ta);
      ta.select();
      ta.setSelectionRange(0, str.length);
      let ok = false;
      try { ok = document.execCommand('copy'); } catch {}
      document.body.removeChild(ta);
      return ok;
    }

    function toB64Url(bytes) {
      let bin = '';
      for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
      return btoa(bin).replace(/\\+/g, '-').replace(/\\//g, '_').replace(/=+$/g, '');
    }

    function fromB64Url(str) {
      const pad = str.length % 4 === 0 ? '' : '='.repeat(4 - (str.length % 4));
      const b64 = str.replace(/-/g, '+').replace(/_/g, '/') + pad;
      const bin = atob(b64);
      const out = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
      return out;
    }

    async function deriveCrypto(secret) {
      if (!window.crypto || !window.crypto.subtle) {
        throw new Error('需要 HTTPS 环境以启用端到端加密');
      }
      const authHash = await crypto.subtle.digest('SHA-256', enc.encode('liveqr-auth:' + secret));
      const authToken = toB64Url(new Uint8Array(authHash));
      const encHash = await crypto.subtle.digest('SHA-256', enc.encode('liveqr-enc:' + secret));
      const aesKey = await crypto.subtle.importKey('raw', encHash, { name: 'AES-GCM' }, false, ['encrypt', 'decrypt']);
      return { authToken, aesKey };
    }

    async function encryptPayload(aesKey, text) {
      const iv = crypto.getRandomValues(new Uint8Array(12));
      const buf = await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, aesKey, enc.encode(text));
      return { iv: toB64Url(iv), ct: toB64Url(new Uint8Array(buf)) };
    }

    async function decryptPayload(aesKey, ivStr, ctStr) {
      const iv = fromB64Url(ivStr);
      const ct = fromB64Url(ctStr);
      const buf = await crypto.subtle.decrypt({ name: 'AES-GCM', iv }, aesKey, ct);
      return dec.decode(buf);
    }

    function extractSecret() {
      const hashParam = new URLSearchParams(location.hash.replace(/^#/, '')).get('k') || '';
      if (hashParam) {
        try { sessionStorage.setItem('lqr_secret', hashParam); } catch {}
        return hashParam;
      }
      try { return sessionStorage.getItem('lqr_secret') || ''; } catch { return ''; }
    }

    const isUploadPage = location.pathname === '/u';
    let activeSecret = extractSecret();

    if (!activeSecret) {
      initAuthPrompt();
    } else {
      boot(activeSecret);
    }

    function initAuthPrompt(msg) {
      $('authView').classList.remove('hidden');
      $('watchView').classList.add('hidden');
      $('uploadView').classList.add('hidden');
      $('switchRoleBtn').classList.add('hidden');
      setConn('warn', '未解锁');
      if (msg) showToast(msg);

      const submit = async () => {
        let raw = $('secretInput').value.trim();
        if (!raw) return;
        // 支持直接粘贴整条带 #k= 的链接
        const hashIdx = raw.indexOf('#');
        if (hashIdx !== -1) {
          const k = new URLSearchParams(raw.slice(hashIdx + 1)).get('k');
          if (k) raw = k;
        }
        try {
          const { authToken } = await deriveCrypto(raw);
          const r = await fetch('/api/poll?since=-1&timeout=1000', {
            headers: { 'x-auth': authToken },
            cache: 'no-store',
          });
          if (r.status === 403) {
            showToast('密钥不正确');
            return;
          }
          try { sessionStorage.setItem('lqr_secret', raw); } catch {}
          location.hash = '#k=' + encodeURIComponent(raw);
          $('authView').classList.add('hidden');
          boot(raw);
        } catch (err) {
          showToast(err.message || '验证失败');
        }
      };

      $('unlockBtn').onclick = submit;
      $('secretInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') submit(); });
    }

    async function boot(secret) {
      let cryptoCtx;
      try {
        cryptoCtx = await deriveCrypto(secret);
      } catch (err) {
        setConn('err', '需要 HTTPS');
        showToast(err.message);
        if (isUploadPage) {
          $('uploadView').classList.remove('hidden');
          $('noSubtleTip').classList.remove('hidden');
        }
        return;
      }

      if (isUploadPage) {
        initUpload(secret, cryptoCtx);
      } else {
        initWatch(secret, cryptoCtx);
      }
    }

    // ------------------------------------------------------------------------
    // 观看端
    // ------------------------------------------------------------------------
    function initWatch(secret, { authToken, aesKey }) {
      $('watchView').classList.remove('hidden');
      $('brandTitle').textContent = '🔒 Live QR';
      const switchBtn = $('switchRoleBtn');
      switchBtn.textContent = '去上传';
      switchBtn.classList.remove('hidden');
      switchBtn.onclick = () => { location.href = '/u#k=' + encodeURIComponent(secret); };

      const uploadUrl = location.origin + '/u#k=' + encodeURIComponent(secret);
      let currentPngUrl = '';
      let currentText = '';
      let lastSeq = -1;
      let wakeLock = null;
      let pairOpen = false;
      let pollStopped = false;

      const autoOpenEl = $('autoOpenCheck');
      try { autoOpenEl.checked = localStorage.getItem('lqr_watch_auto_open') === '1'; } catch {}
      autoOpenEl.onchange = () => {
        try { localStorage.setItem('lqr_watch_auto_open', autoOpenEl.checked ? '1' : '0'); } catch {}
      };

      function renderQrPngDataUrl(text, scale = 10, quietZone = 2) {
        const { size, modules } = qrEngine.encodeQR(text);
        const full = size + quietZone * 2;
        const c = document.createElement('canvas');
        c.width = full * scale;
        c.height = full * scale;
        const ctx = c.getContext('2d');
        ctx.fillStyle = '#ffffff';
        ctx.fillRect(0, 0, c.width, c.height);
        ctx.fillStyle = '#000000';
        for (let r = 0; r < size; r++) {
          for (let col = 0; col < size; col++) {
            if (modules[r * size + col] === 1) {
              ctx.fillRect((col + quietZone) * scale, (r + quietZone) * scale, scale, scale);
            }
          }
        }
        return c.toDataURL('image/png');
      }

      function mountPngQr(container, pngUrl) {
        container.innerHTML = '';
        const img = document.createElement('img');
        img.src = pngUrl;
        img.alt = 'QR Code';
        img.style.cssText = 'width:100%;height:100%;display:block;image-rendering:pixelated;';
        container.appendChild(img);
      }

      function openTargetInWechat(rawText, isAuto) {
        const target = String(rawText || '').trim();
        if (!target) {
          if (!isAuto) showToast('暂无可打开的链接');
          return;
        }
        const ua = navigator.userAgent;
        const isWechatBrowser = /MicroMessenger/i.test(ua);
        const isPcWechat = /WindowsWechat|MacWechat/i.test(ua);
        const isHttpUrl = /^https?:\\/\\/\\S+$/i.test(target);
        const isWxScheme = /^weixin:\\/\\//i.test(target);
        const isWxDirectLink = /^https:\\/\\/wxaurl\\.cn\\//i.test(target);

        if (isWechatBrowser) {
          if (isHttpUrl) {
            if (isPcWechat) {
              const win = window.open(target, '_blank', 'noopener');
              if (win) return;
            }
            pollStopped = true;
            location.href = target;
            return;
          }
          if (isWxScheme) {
            location.href = target;
            return;
          }
          copyText(target).then((copied) => {
            showToast(copied ? '已复制内容；若为小程序/特殊码请长按或右键二维码图片识别' : '请长按或右键二维码图片识别');
          });
          return;
        }

        if (isWxScheme || isWxDirectLink) {
          copyText(target);
          location.href = target;
          return;
        }
        copyText(target).then((copied) => {
          if (isHttpUrl) {
            showToast(copied ? '已复制链接，正唤起微信（粘贴即可打开）' : '正唤起微信（请手动复制上方链接）');
          } else {
            showToast(copied ? '已复制内容，正唤起微信' : '正唤起微信');
          }
        });
        setTimeout(() => { location.href = 'weixin://'; }, 120);
      }

      $('openTargetBtn').onclick = () => openTargetInWechat(currentText, false);

      $('togglePairBtn').onclick = () => {
        pairOpen = !pairOpen;
        $('pairWrap').classList.toggle('hidden', !pairOpen);
        $('togglePairBtn').textContent = pairOpen ? '收起扫码入口' : '📲 展开手机扫码入口';
        if (pairOpen && !$('pairQrBox').innerHTML) {
          $('pairQrBox').innerHTML = qrEngine.renderQrSvg(uploadUrl, 2);
        }
      };

      const copyUploadUrl = async () => {
        showToast((await copyText(uploadUrl)) ? '已复制加密上传链接' : '复制失败');
      };
      $('copyUploadUrlBtn').onclick = copyUploadUrl;
      $('copyUploadUrlBtn2').onclick = copyUploadUrl;

      $('copyTextBtn').onclick = async () => {
        showToast((await copyText(currentText)) ? '已复制原文' : '复制失败');
      };

      // 点击二维码全屏
      $('liveQrBox').onclick = async () => {
        if (!currentPngUrl) return;
        mountPngQr($('fsQr'), currentPngUrl);
        $('fsOverlay').classList.add('open');
        try { if ($('fsOverlay').requestFullscreen) await $('fsOverlay').requestFullscreen(); } catch {}
      };
      const exitFs = async () => {
        $('fsOverlay').classList.remove('open');
        try { if (document.fullscreenElement) await document.exitFullscreen(); } catch {}
      };
      $('exitFsBtn').onclick = exitFs;
      document.addEventListener('fullscreenchange', () => {
        if (!document.fullscreenElement) $('fsOverlay').classList.remove('open');
      });

      // 防息屏
      $('wakeBtn').onclick = async () => {
        if (!('wakeLock' in navigator)) {
          showToast('当前浏览器不支持防息屏');
          return;
        }
        if (wakeLock) {
          try { await wakeLock.release(); } catch {}
          wakeLock = null;
          $('wakeBtn').textContent = '☀️ 防息屏: 关';
          $('wakeBtn').classList.remove('active');
        } else {
          try {
            wakeLock = await navigator.wakeLock.request('screen');
            wakeLock.addEventListener('release', () => {
              wakeLock = null;
              $('wakeBtn').textContent = '☀️ 防息屏: 关';
              $('wakeBtn').classList.remove('active');
            });
            $('wakeBtn').textContent = '☀️ 防息屏: 开';
            $('wakeBtn').classList.add('active');
          } catch {
            showToast('开启防息屏失败');
          }
        }
      };

      async function renderEncryptedFrame(d, notify) {
        try {
          const text = await decryptPayload(aesKey, d.iv, d.ct);
          const pngUrl = renderQrPngDataUrl(text, 10, 2);
          currentText = text;
          currentPngUrl = pngUrl;
          $('waitCard').classList.add('hidden');
          $('liveCard').classList.remove('hidden');
          mountPngQr($('liveQrBox'), pngUrl);
          $('liveTextVal').textContent = text;
          $('seqText').textContent = '#' + d.seq;
          if ($('fsOverlay').classList.contains('open')) {
            mountPngQr($('fsQr'), pngUrl);
          }
          if (notify) {
            try { if (navigator.vibrate) navigator.vibrate(40); } catch {}
            if (autoOpenEl.checked) {
              openTargetInWechat(text, true);
            }
          }
        } catch {
          setConn('err', '解密失败');
          showToast('收到密文但解密失败，请核对密钥');
        }
      }

      (async function pollLoop() {
        setConn('warn', '连接中…');
        while (!pollStopped) {
          try {
            const res = await fetch('/api/poll?since=' + encodeURIComponent(String(lastSeq)), {
              headers: { 'x-auth': authToken },
              cache: 'no-store',
            });
            if (res.status === 403) {
              try { sessionStorage.removeItem('lqr_secret'); } catch {}
              initAuthPrompt('密钥无效或已更改，请重新输入');
              return;
            }
            if (!res.ok) {
              setConn('warn', '重连中…');
              await new Promise((r) => setTimeout(r, 1500));
              continue;
            }
            const d = await res.json();
            setConn('live', '加密在线');

            if (!d.unchanged && typeof d.seq === 'number') {
              const isInit = lastSeq === -1;
              lastSeq = d.seq;
              if (d.seq > 0 && d.iv && d.ct) {
                await renderEncryptedFrame(d, !isInit);
              }
            }
          } catch {
            setConn('warn', '重连中…');
            await new Promise((r) => setTimeout(r, 1500));
          }
        }
      })();
    }

    // ------------------------------------------------------------------------
    // 上传端
    // ------------------------------------------------------------------------
    function initUpload(secret, { authToken, aesKey }) {
      $('uploadView').classList.remove('hidden');
      $('brandTitle').textContent = '🔒 Live QR · 上传';
      const switchBtn = $('switchRoleBtn');
      switchBtn.textContent = '看大屏';
      switchBtn.classList.remove('hidden');
      switchBtn.onclick = () => { location.href = '/#k=' + encodeURIComponent(secret); };

      const canStreamCam = Boolean(window.isSecureContext && navigator.mediaDevices && navigator.mediaDevices.getUserMedia);
      if (canStreamCam) {
        $('camControls').classList.remove('hidden');
      }
      setConn('live', '加密就绪');

      let lastSent = '';
      let pendingText = null;
      let retryTimer = null;
      let sending = false;

      async function pushText(rawText, force = false) {
        const text = String(rawText || '').trim();
        if (!text) return;
        if (text.length > MAX_LEN) {
          showToast('内容过长（最多 ' + MAX_LEN + ' 字符）');
          return;
        }
        if (!force && text === lastSent) return;
        if (sending) {
          pendingText = text;
          return;
        }
        sending = true;
        setConn('warn', '加密发送中…');
        try {
          const payload = await encryptPayload(aesKey, text);
          const res = await fetch('/api/push', {
            method: 'POST',
            headers: { 'content-type': 'application/json', 'x-auth': authToken },
            body: JSON.stringify(payload),
          });
          const data = await res.json();
          if (res.ok) {
            lastSent = text;
            setConn('live', '已发送 #' + data.seq);
            $('lastSentVal').classList.remove('hidden');
            $('lastSentVal').textContent = '已加密投送：' + text;
            try { if (navigator.vibrate) navigator.vibrate(40); } catch {}
            showToast('✅ 已加密同步（#' + data.seq + '）');
          } else if (res.status === 429) {
            pendingText = text;
            clearTimeout(retryTimer);
            retryTimer = setTimeout(() => {
              const next = pendingText;
              pendingText = null;
              if (next) pushText(next, true);
            }, 350);
          } else if (res.status === 403) {
            try { sessionStorage.removeItem('lqr_secret'); } catch {}
            initAuthPrompt('密钥无效，请重新输入');
          } else {
            setConn('err', '发送失败');
            showToast(data.message || '发送失败');
          }
        } catch {
          setConn('err', '网络异常');
          showToast('发送失败');
        } finally {
          sending = false;
          if (pendingText && !retryTimer) {
            const next = pendingText;
            pendingText = null;
            pushText(next, true);
          }
        }
      }

      const detector = ('BarcodeDetector' in window)
        ? (() => { try { return new window.BarcodeDetector({ formats: ['qr_code'] }); } catch { return null; } })()
        : null;

      const workCanvas = document.createElement('canvas');
      const workCtx = workCanvas.getContext('2d', { willReadFrequently: true });

      async function decodeCanvas(canvas) {
        if (detector) {
          try {
            const list = await detector.detect(canvas);
            if (list && list.length > 0 && list[0].rawValue) return list[0].rawValue;
          } catch {}
        }
        if (typeof window.jsQR === 'function') {
          const ctx = canvas.getContext('2d', { willReadFrequently: true });
          const img = ctx.getImageData(0, 0, canvas.width, canvas.height);
          const res = window.jsQR(img.data, img.width, img.height, { inversionAttempts: 'attemptBoth' });
          if (res && res.data) return res.data;
        }
        return null;
      }

      // 投影仪/大屏发雾反光时线性拉伸对比度，提升远距离识码率
      function enhanceContrast(canvas) {
        const ctx = canvas.getContext('2d', { willReadFrequently: true });
        const img = ctx.getImageData(0, 0, canvas.width, canvas.height);
        const d = img.data;
        let min = 255;
        let max = 0;
        for (let i = 0; i < d.length; i += 4) {
          const lum = (d[i] * 77 + d[i + 1] * 150 + d[i + 2] * 29) >> 8;
          if (lum < min) min = lum;
          if (lum > max) max = lum;
        }
        const span = max - min;
        if (span < 16 || span > 235) return img;
        const scale = 255 / span;
        for (let i = 0; i < d.length; i += 4) {
          const lum = (d[i] * 77 + d[i + 1] * 150 + d[i + 2] * 29) >> 8;
          const v = Math.min(255, Math.max(0, Math.round((lum - min) * scale)));
          d[i] = v;
          d[i + 1] = v;
          d[i + 2] = v;
        }
        ctx.putImageData(img, 0, 0);
        return img;
      }

      async function decodeCanvasEnhanced(canvas) {
        const direct = await decodeCanvas(canvas);
        if (direct) return direct;
        if (typeof window.jsQR === 'function') {
          const enhanced = enhanceContrast(canvas);
          const res = window.jsQR(enhanced.data, enhanced.width, enhanced.height, { inversionAttempts: 'attemptBoth' });
          if (res && res.data) return res.data;
        }
        return null;
      }

      let stream = null;
      let facing = 'environment';
      let scanTimer = null;
      let torchOn = false;
      let currentZoom = 1;
      let hwZoomMin = 1;
      let hwZoomMax = 1;
      let appliedHwZoom = 1;
      let frameTick = 0;

      function updateZoomUI(z) {
        $('zoomRange').value = String(z);
        $('zoomVal').textContent = Number(z).toFixed(1) + 'x';
        document.querySelectorAll('.zoom-pill').forEach((btn) => {
          btn.classList.toggle('active', Math.abs(Number(btn.dataset.z) - z) < 0.15);
        });
      }

      async function setZoom(z) {
        const maxZ = Number($('zoomRange').max) || 6;
        currentZoom = Math.min(maxZ, Math.max(1, Math.round(Number(z) * 10) / 10));
        updateZoomUI(currentZoom);
        const video = $('camVideo');
        if (!stream) {
          appliedHwZoom = 1;
          video.style.transform = '';
          return;
        }
        const track = stream.getVideoTracks()[0];
        if (hwZoomMax > 1 && track && track.applyConstraints) {
          const targetHw = Math.min(hwZoomMax, Math.max(hwZoomMin, currentZoom));
          try {
            await track.applyConstraints({ advanced: [{ zoom: targetHw }] });
            appliedHwZoom = targetHw;
          } catch {
            appliedHwZoom = 1;
          }
        } else {
          appliedHwZoom = 1;
        }
        const dz = currentZoom / Math.max(1, appliedHwZoom);
        video.style.transform = dz > 1.02 ? ('scale(' + dz.toFixed(2) + ')') : '';
      }

      document.querySelectorAll('.zoom-pill').forEach((btn) => {
        btn.onclick = () => setZoom(Number(btn.dataset.z));
      });
      $('zoomRange').oninput = () => setZoom(Number($('zoomRange').value));

      function stopCam() {
        clearTimeout(scanTimer);
        scanTimer = null;
        if (stream) {
          stream.getTracks().forEach((t) => t.stop());
          stream = null;
        }
        currentZoom = 1;
        hwZoomMin = 1;
        hwZoomMax = 1;
        appliedHwZoom = 1;
        $('camVideo').style.transform = '';
        $('camWrap').classList.remove('open');
        $('zoomBar').classList.add('hidden');
        $('torchBtn').classList.add('hidden');
        $('toggleCamBtn').textContent = '📷 开启实时连扫';
        updateZoomUI(1);
        torchOn = false;
      }

      async function startCam() {
        stopCam();
        try {
          try {
            stream = await navigator.mediaDevices.getUserMedia({
              audio: false,
              video: { facingMode: { ideal: facing }, width: { ideal: 2560 }, height: { ideal: 1440 } },
            });
          } catch {
            stream = await navigator.mediaDevices.getUserMedia({
              audio: false,
              video: { facingMode: { ideal: facing } },
            });
          }
          const video = $('camVideo');
          video.srcObject = stream;
          await video.play();
          $('camWrap').classList.add('open');
          $('zoomBar').classList.remove('hidden');
          $('toggleCamBtn').textContent = '⏹️ 停止连扫';

          const track = stream.getVideoTracks()[0];
          const caps = track && track.getCapabilities ? track.getCapabilities() : {};
          if (caps && caps.torch) $('torchBtn').classList.remove('hidden');
          if (caps && Array.isArray(caps.focusMode) && caps.focusMode.includes('continuous')) {
            try { await track.applyConstraints({ advanced: [{ focusMode: 'continuous' }] }); } catch {}
          }
          if (caps && caps.zoom && typeof caps.zoom.max === 'number' && caps.zoom.max > 1) {
            hwZoomMin = caps.zoom.min || 1;
            hwZoomMax = caps.zoom.max;
            $('zoomRange').max = String(Math.min(10, Math.max(6, hwZoomMax)));
          } else {
            $('zoomRange').max = '6';
          }
          await setZoom(1);

          const tick = async () => {
            if (!stream) return;
            const vw = video.videoWidth;
            const vh = video.videoHeight;
            if (vw > 0 && vh > 0) {
              frameTick += 1;
              const dz = Math.max(1, currentZoom / Math.max(1, appliedHwZoom));

              // 第 1 轮：按当前数码裁剪倍率从高清原始帧裁取景框区域
              const side = (Math.min(vw, vh) * 0.64) / dz;
              const sx = (vw - side) / 2;
              const sy = (vh - side) / 2;
              const target = Math.min(720, Math.max(240, Math.round(side)));
              workCanvas.width = target;
              workCanvas.height = target;
              workCtx.drawImage(video, sx, sy, side, side, 0, 0, target, target);
              let text = await decodeCanvasEnhanced(workCanvas);

              // 第 2 轮：未手动放大时自动裁正中心 30% 核心区抓远距离小码
              if (!text && dz <= 1.2) {
                const cSide = Math.min(vw, vh) * 0.30;
                const csx = (vw - cSide) / 2;
                const csy = (vh - cSide) / 2;
                const cTarget = Math.min(640, Math.max(200, Math.round(cSide)));
                workCanvas.width = cTarget;
                workCanvas.height = cTarget;
                workCtx.drawImage(video, csx, csy, cSide, cSide, 0, 0, cTarget, cTarget);
                text = await decodeCanvasEnhanced(workCanvas);
              }

              // 第 3 轮：隔帧回退整帧
              if (!text && frameTick % 2 === 0) {
                const scale = Math.min(1, 960 / Math.max(vw, vh));
                workCanvas.width = Math.round(vw * scale);
                workCanvas.height = Math.round(vh * scale);
                workCtx.drawImage(video, 0, 0, workCanvas.width, workCanvas.height);
                text = await decodeCanvas(workCanvas);
              }

              if (text) await pushText(text, false);
            }
            if (stream) scanTimer = setTimeout(tick, 130);
          };
          scanTimer = setTimeout(tick, 150);
        } catch {
          stopCam();
          showToast('无法打开摄像头，可使用拍照/选图识码');
        }
      }

      $('toggleCamBtn').onclick = () => (stream ? stopCam() : startCam());
      $('flipCamBtn').onclick = () => {
        facing = facing === 'environment' ? 'user' : 'environment';
        if (stream) startCam();
      };
      $('torchBtn').onclick = async () => {
        if (!stream) return;
        const track = stream.getVideoTracks()[0];
        torchOn = !torchOn;
        try {
          await track.applyConstraints({ advanced: [{ torch: torchOn }] });
          $('torchBtn').textContent = torchOn ? '🔦 手电筒: 开' : '🔦 手电筒: 关';
        } catch {
          showToast('设备不支持控制手电筒');
        }
      };

      async function decodeImageFile(file) {
        if (!file) return;
        showToast('正在识别图片中的二维码…');
        let bitmap = null;
        try {
          if ('createImageBitmap' in window) {
            bitmap = await createImageBitmap(file);
          } else {
            bitmap = await new Promise((resolve, reject) => {
              const img = new Image();
              const url = URL.createObjectURL(file);
              img.onload = () => { URL.revokeObjectURL(url); resolve(img); };
              img.onerror = (e) => { URL.revokeObjectURL(url); reject(e); };
              img.src = url;
            });
          }
          const iw = bitmap.width;
          const ih = bitmap.height;

          // 1. 整图高清解码
          const scale = Math.min(1, 1600 / Math.max(iw, ih));
          workCanvas.width = Math.max(1, Math.round(iw * scale));
          workCanvas.height = Math.max(1, Math.round(ih * scale));
          workCtx.drawImage(bitmap, 0, 0, workCanvas.width, workCanvas.height);
          let text = await decodeCanvas(workCanvas);

          // 2. 中心 50% 裁切 + 对比度增强
          if (!text) {
            const cw = Math.round(iw * 0.5);
            const ch = Math.round(ih * 0.5);
            const sx = Math.round((iw - cw) / 2);
            const sy = Math.round((ih - ch) / 2);
            const s2 = Math.min(1, 1400 / Math.max(cw, ch));
            workCanvas.width = Math.max(1, Math.round(cw * s2));
            workCanvas.height = Math.max(1, Math.round(ch * s2));
            workCtx.drawImage(bitmap, sx, sy, cw, ch, 0, 0, workCanvas.width, workCanvas.height);
            text = await decodeCanvasEnhanced(workCanvas);
          }

          // 3. 中心 28% 核心高像素裁切（专攻远拍大屏小码）+ 对比度增强
          if (!text) {
            const cw = Math.round(iw * 0.28);
            const ch = Math.round(ih * 0.28);
            const sx = Math.round((iw - cw) / 2);
            const sy = Math.round((ih - ch) / 2);
            const s3 = Math.min(1, 1200 / Math.max(cw, ch));
            workCanvas.width = Math.max(1, Math.round(cw * s3));
            workCanvas.height = Math.max(1, Math.round(ch * s3));
            workCtx.drawImage(bitmap, sx, sy, cw, ch, 0, 0, workCanvas.width, workCanvas.height);
            text = await decodeCanvasEnhanced(workCanvas);
          }

          // 4. 整图对比度增强最终兜底
          if (!text) {
            const s4 = Math.min(1, 1200 / Math.max(iw, ih));
            workCanvas.width = Math.max(1, Math.round(iw * s4));
            workCanvas.height = Math.max(1, Math.round(ih * s4));
            workCtx.drawImage(bitmap, 0, 0, workCanvas.width, workCanvas.height);
            text = await decodeCanvasEnhanced(workCanvas);
          }

          if (text) await pushText(text, true);
          else showToast('❌ 未识别到二维码');
        } catch {
          showToast('图片解析失败');
        } finally {
          if (bitmap && bitmap.close) bitmap.close();
        }
      }

      $('captureInput').onchange = (e) => {
        const f = e.target.files && e.target.files[0];
        e.target.value = '';
        decodeImageFile(f);
      };
      $('albumInput').onchange = (e) => {
        const f = e.target.files && e.target.files[0];
        e.target.value = '';
        decodeImageFile(f);
      };
      document.addEventListener('paste', (e) => {
        const items = e.clipboardData && e.clipboardData.items;
        if (!items) return;
        for (const it of items) {
          if (it.type && it.type.startsWith('image/')) {
            e.preventDefault();
            decodeImageFile(it.getAsFile());
            return;
          }
        }
      });

      $('sendTextBtn').onclick = () => pushText($('manualText').value, true);
    }
  })();
  </script>
</body>
</html>`;
}

// ============================================================================
// 4. 极简零知识中转服务端（单全局状态 + 5 个路由）
// ============================================================================

function parseCliArgs(argv) {
  const out = {};
  for (let i = 0; i < argv.length; i++) {
    const k = argv[i];
    if (k.startsWith('--') && i + 1 < argv.length && !argv[i + 1].startsWith('--')) {
      out[k.slice(2)] = argv[++i];
    }
  }
  return out;
}

function clampInt(val, fallback, min, max) {
  const n = Number(val);
  if (!Number.isFinite(n)) return fallback;
  return Math.min(max, Math.max(min, Math.trunc(n)));
}

function buildConfig(overrides = {}) {
  const cli = parseCliArgs(process.argv.slice(2));
  const env = process.env;
  const rawSecret = overrides.secret ?? cli.secret ?? env.SECRET ?? '';
  const secret = String(rawSecret).trim() || crypto.randomBytes(24).toString('base64url');
  return {
    port: clampInt(overrides.port ?? cli.port ?? env.PORT, 3000, 0, 65535),
    host: String(overrides.host ?? cli.host ?? env.HOST ?? '0.0.0.0'),
    cert: overrides.cert ?? cli.cert ?? env.TLS_CERT ?? '',
    key: overrides.key ?? cli.key ?? env.TLS_KEY ?? '',
    secret,
    maxTextLen: clampInt(overrides.maxTextLen ?? env.MAX_TEXT_LENGTH, 2000, 1, 2300),
    maxViewers: clampInt(overrides.maxViewers ?? env.MAX_VIEWERS, 50, 1, 500),
    pushPerSec: clampInt(overrides.pushPerSec ?? env.PUSH_RATE_LIMIT, 5, 1, 100),
    pollPerMin: clampInt(overrides.pollPerMin ?? env.POLL_RATE_LIMIT, 300, 10, 5000),
    authFailPerMin: clampInt(overrides.authFailPerMin ?? env.AUTH_FAIL_LIMIT, 30, 1, 1000),
    trustProxy: String(overrides.trustProxy ?? env.TRUST_PROXY ?? 'true').toLowerCase() !== 'false',
    vendorDir: overrides.vendorDir ?? path.join(__dirname, 'vendor'),
  };
}

function sendJson(res, status, payload) {
  const body = JSON.stringify(payload);
  res.writeHead(status, {
    'content-type': 'application/json; charset=utf-8',
    'content-length': Buffer.byteLength(body),
    'cache-control': 'no-store',
  });
  res.end(body);
}

function readJsonBody(req, limit = 32 * 1024) {
  return new Promise((resolve, reject) => {
    let total = 0;
    const chunks = [];
    req.on('data', (chunk) => {
      total += chunk.length;
      if (total > limit) {
        req.destroy();
        reject(Object.assign(new Error('请求体过大'), { status: 413 }));
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => {
      try {
        const raw = Buffer.concat(chunks).toString('utf8');
        resolve(raw ? JSON.parse(raw) : {});
      } catch {
        reject(Object.assign(new Error('JSON 格式错误'), { status: 400 }));
      }
    });
    req.on('error', reject);
  });
}

function checkToken(expected, actual) {
  if (typeof actual !== 'string' || !actual) return false;
  const a = Buffer.from(expected);
  const b = Buffer.from(actual);
  if (a.length !== b.length) return false;
  return crypto.timingSafeEqual(a, b);
}

const RE_B64URL = /^[A-Za-z0-9_-]+$/;

function createApp(overrides = {}) {
  const cfg = buildConfig(overrides);
  const authToken = deriveAuthToken(cfg.secret);
  const htmlBuf = Buffer.from(buildHtml(cfg), 'utf8');
  const startedAt = Date.now();

  // 全局单槽位加密状态（服务端始终只存 iv + ct 密文）
  const state = { seq: 0, iv: '', ct: '', at: 0 };
  /** @type {Set<{res: http.ServerResponse, timer: NodeJS.Timeout}>} */
  const pollers = new Set();
  const pushTimes = [];
  const ipBuckets = new Map();

  function clientIp(req) {
    if (cfg.trustProxy) {
      const xff = req.headers['x-forwarded-for'];
      if (typeof xff === 'string' && xff.length > 0) return xff.split(',')[0].trim();
    }
    return req.socket.remoteAddress || 'unknown';
  }

  function hitRateLimit(prefix, req, maxPerMin) {
    const key = `${prefix}:${clientIp(req)}`;
    const now = Date.now();
    const b = ipBuckets.get(key);
    if (!b || now > b.resetAt) {
      ipBuckets.set(key, { count: 1, resetAt: now + 60000 });
      return true;
    }
    if (b.count >= maxPerMin) return false;
    b.count += 1;
    return true;
  }

  function allowPush() {
    const now = Date.now();
    while (pushTimes.length > 0 && now - pushTimes[0] >= 1000) pushTimes.shift();
    if (pushTimes.length >= cfg.pushPerSec) return false;
    pushTimes.push(now);
    return true;
  }

  function flushPollers(payload) {
    if (pollers.size === 0) return;
    const list = Array.from(pollers);
    pollers.clear();
    for (const p of list) {
      clearTimeout(p.timer);
      try {
        sendJson(p.res, 200, payload);
      } catch {}
    }
  }

  let jsQrCache = null;

  const handler = async (req, res) => {
    try {
      const url = new URL(req.url, `http://${req.headers.host || 'localhost'}`);
      const p = url.pathname;

      // 1. 极简单页界面：/ 与 /u
      if (req.method === 'GET' && (p === '/' || p === '/u')) {
        res.writeHead(200, {
          'content-type': 'text/html; charset=utf-8',
          'content-length': htmlBuf.length,
          'cache-control': 'no-store',
        });
        return res.end(htmlBuf);
      }

      // 2. 离线 jsQR 解码库
      if (req.method === 'GET' && p === '/vendor/jsQR.js') {
        if (!jsQrCache) {
          const fp = path.join(cfg.vendorDir, 'jsQR.js');
          if (!fs.existsSync(fp)) {
            return sendJson(res, 404, { error: 'NOT_FOUND', message: 'jsQR.js 缺失' });
          }
          jsQrCache = fs.readFileSync(fp);
        }
        res.writeHead(200, {
          'content-type': 'text/javascript; charset=utf-8',
          'content-length': jsQrCache.length,
          'cache-control': 'public, max-age=86400',
        });
        return res.end(jsQrCache);
      }

      // 3. 推送密文
      if (req.method === 'POST' && p === '/api/push') {
        if (!checkToken(authToken, req.headers['x-auth'])) {
          if (!hitRateLimit('fail', req, cfg.authFailPerMin)) {
            return sendJson(res, 429, { error: 'RATE_LIMITED', message: '请求过于频繁' });
          }
          return sendJson(res, 403, { error: 'UNAUTHORIZED', message: '密钥校验失败' });
        }
        const body = await readJsonBody(req);
        const iv = typeof body.iv === 'string' ? body.iv : '';
        const ct = typeof body.ct === 'string' ? body.ct : '';
        if (!iv || iv.length > 32 || !RE_B64URL.test(iv)) {
          return sendJson(res, 400, { error: 'INVALID_IV', message: 'IV 参数无效' });
        }
        if (!ct || ct.length > 8192 || !RE_B64URL.test(ct)) {
          return sendJson(res, 400, { error: 'INVALID_CT', message: '密文参数无效' });
        }
        if (!allowPush()) {
          return sendJson(res, 429, { error: 'RATE_LIMITED', message: '发送过于频繁' });
        }

        state.seq += 1;
        state.iv = iv;
        state.ct = ct;
        state.at = Date.now();

        const snapshot = {
          ok: true,
          seq: state.seq,
          iv: state.iv,
          ct: state.ct,
          at: state.at,
          viewers: pollers.size,
        };
        flushPollers(snapshot);
        return sendJson(res, 200, { ok: true, seq: state.seq, viewers: snapshot.viewers });
      }

      // 4. 长轮询接收密文
      if (req.method === 'GET' && p === '/api/poll') {
        if (!checkToken(authToken, req.headers['x-auth'])) {
          if (!hitRateLimit('fail', req, cfg.authFailPerMin)) {
            return sendJson(res, 429, { error: 'RATE_LIMITED', message: '请求过于频繁' });
          }
          return sendJson(res, 403, { error: 'UNAUTHORIZED', message: '密钥校验失败' });
        }
        if (!hitRateLimit('poll', req, cfg.pollPerMin)) {
          return sendJson(res, 429, { error: 'RATE_LIMITED', message: '轮询过于频繁' });
        }

        const rawSince = Number(url.searchParams.get('since'));
        const since = Number.isFinite(rawSince) ? Math.trunc(rawSince) : -1;
        const timeoutMs = clampInt(url.searchParams.get('timeout'), 15000, 1000, 25000);

        if (state.seq > since) {
          return sendJson(res, 200, {
            ok: true,
            seq: state.seq,
            iv: state.iv,
            ct: state.ct,
            at: state.at,
            viewers: pollers.size,
          });
        }

        if (pollers.size >= cfg.maxViewers) {
          return sendJson(res, 429, { error: 'TOO_MANY_VIEWERS', message: '在线设备已达上限' });
        }

        const poller = { res, timer: null };
        pollers.add(poller);
        poller.timer = setTimeout(() => {
          if (!pollers.delete(poller)) return;
          try {
            sendJson(res, 200, {
              ok: true,
              unchanged: true,
              seq: state.seq,
              viewers: pollers.size,
            });
          } catch {}
        }, timeoutMs);
        poller.timer.unref?.();

        req.on('close', () => {
          clearTimeout(poller.timer);
          pollers.delete(poller);
        });
        return;
      }

      // 5. 健康检查（不暴露任何密钥或密文）
      if (req.method === 'GET' && p === '/healthz') {
        return sendJson(res, 200, {
          ok: true,
          uptimeSec: Math.floor((Date.now() - startedAt) / 1000),
          viewers: pollers.size,
          memoryMB: Math.round(process.memoryUsage().rss / 1024 / 1024),
        });
      }

      return sendJson(res, 404, { error: 'NOT_FOUND', message: '接口不存在' });
    } catch (err) {
      const status = err && err.status ? err.status : 500;
      return sendJson(res, status, { error: 'SERVER_ERROR', message: err.message || '服务异常' });
    }
  };

  const useHttps = Boolean(cfg.cert && cfg.key);
  const server = useHttps
    ? https.createServer({ cert: fs.readFileSync(cfg.cert), key: fs.readFileSync(cfg.key) }, handler)
    : http.createServer(handler);

  const cleaner = setInterval(() => {
    const now = Date.now();
    for (const [k, b] of ipBuckets) {
      if (now > b.resetAt) ipBuckets.delete(k);
    }
  }, 60000);
  cleaner.unref();

  function closeAll() {
    clearInterval(cleaner);
    for (const p of pollers) {
      clearTimeout(p.timer);
      try { p.res.end(); } catch {}
    }
    pollers.clear();
    return new Promise((resolve) => server.close(() => resolve()));
  }

  return { server, cfg, secret: cfg.secret, authToken, closeAll };
}

function getLanIpv4List() {
  const nets = os.networkInterfaces();
  const list = [];
  for (const name of Object.keys(nets)) {
    for (const net of nets[name] || []) {
      if (net.family === 'IPv4' && !net.internal && !net.address.startsWith('198.18.')) {
        list.push(net.address);
      }
    }
  }
  return list;
}

if (require.main === module) {
  const { server, cfg, secret, closeAll } = createApp();
  server.listen(cfg.port, cfg.host, () => {
    const addr = server.address();
    const port = typeof addr === 'object' && addr ? addr.port : cfg.port;
    const proto = cfg.cert && cfg.key ? 'https' : 'http';
    const lanIps = getLanIpv4List();
    const base = lanIps.length > 0 ? `${proto}://${lanIps[0]}:${port}` : `${proto}://localhost:${port}`;
    const hash = `#k=${encodeURIComponent(secret)}`;

    console.log('');
    console.log('🔒 Live QR 已启动（极简端到端加密版）');
    console.log(`  SHARED_SECRET : ${secret}`);
    console.log(`  本机观看端    : ${proto}://localhost:${port}/${hash}`);
    console.log(`  本机上传端    : ${proto}://localhost:${port}/u${hash}`);
    for (const ip of lanIps) {
      console.log(`  局域网观看端  : ${proto}://${ip}:${port}/${hash}`);
    }
    console.log('');
    console.log('📱 局域网扫码直达上传端：');
    console.log(renderQrTerminal(`${base}/u${hash}`));
    console.log('');
  });

  const onSig = () => {
    closeAll().then(() => process.exit(0));
    setTimeout(() => process.exit(0), 2000).unref();
  };
  process.on('SIGINT', onSig);
  process.on('SIGTERM', onSig);
}

module.exports = { createApp, encodeQR, renderQrSvg, renderQrTerminal, deriveAuthToken };
