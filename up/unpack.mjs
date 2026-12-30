import { readFileSync, writeFileSync, readdirSync } from 'node:fs';
import { createHash } from 'node:crypto';
const ST = new Float64Array(4096), SQ = new Float64Array(4098); for (let i = 0; i < 4096; i++) ST[i] = Math.round(Math.log((i + .5) / (4095.5 - i)) * 256) / 256; for (let i = 0; i < 4098; i++) SQ[i] = Math.round(65536 / (1 + Math.exp(12 - i * 24 / 4096)));
const sq = x => { x = (x < -11.99 ? -11.99 : x > 11.99 ? 11.99 : x) + 12; x *= 4096 / 24; const i = Math.floor(x), v = Math.floor(SQ[i] + (SQ[i + 1] - SQ[i]) * (x - i)); return v < 1 ? 1 : v > 65535 ? 65535 : v; };
class Model {
  constructor(max) {
    this.O = [1, 2, 3, 4, 5, 6, 8, 11]; this.n = this.O.length + 3; this.B = 24; this.P = []; this.C = []; for (let i = 0; i < this.O.length + 2; i++) { this.P.push(new Uint16Array(1 << this.B).fill(32768)); this.C.push(new Uint8Array(1 << this.B)); }
    this.buf = new Uint8Array(max); this.len = 0; this.c0 = 1; this.h = new Int32Array(this.O.length + 2); this.x = new Float64Array(this.n * 2 + 1); this.nx = this.x.length; this.at = new Int32Array(this.O.length + 2); this.word = 0; this.prev = 0;
    this.W = [new Float64Array(4096 * this.nx).fill(.22), new Float64Array(65536 * this.nx).fill(.22)]; this.s = [0, 0]; this.q = [0, 0]; this.last = new Int32Array(1 << 22).fill(-1); this.mp = -1; this.ml = 0; this.MP = new Uint16Array(64 * 2).fill(49152); this.A = [new Uint16Array(65536 * 33), new Uint16Array(65536 * 33)]; for (const A of this.A) for (let i = 0; i < A.length; i++) A[i] = SQ[Math.round((i % 33) * 128)] > 65535 ? 65535 : SQ[Math.round((i % 33) * 128)]; this.ai = [0, 0]; this.rate = [new Float64Array(256)]; for (let i = 0; i < 256; i++) this.rate[0][i] = 1 / (i + 1.6);
  }
  predict() {
    const { x, at, h, P, C, c0, B } = this; let k = 0, top = 0; const m = h.length;
    for (let i = 0; i < m; i++) { const j = Math.imul(h[i] ^ Math.imul(c0, 0x2F0B4C47), 0x9E3779B1) >>> (32 - B); at[i] = j; const n = C[i][j], p = P[i][j]; if (n) { const s = ST[p >> 4]; x[k] = s; x[k + 1] = (p - 32768) / 16384 * (n > 30 ? 1.5 : n > 3 ? 1 : .5); if (i < 8) top = i + 1; } else x[k] = x[k + 1] = 0; k += 2; }
    this.eb = -1; if (this.mp >= 0) { const b = this.buf[this.mp] | 256, d = 8 - this.nb(); if (b >> d === c0) { this.eb = b >> (d - 1) & 1; this.mi = (this.ml > 400 ? 31 : this.ml > 31 ? 24 + Math.min(6, Math.floor(Math.log2(this.ml / 32) * 2)) : this.ml * .75 | 0) * 2 + 0; const s = ST[this.MP[this.mi] >> 4]; x[k] = this.eb ? s : -s; x[k + 1] = (this.eb ? 1 : -1) * Math.min(this.ml, 64) / 16; } else { this.mp = -1; this.ml = 0; } } if (this.eb < 0) x[k] = x[k + 1] = 0; x[k + 2] = .3;
    const e = this.eb < 0 ? 0 : this.ml < 16 ? 1 : this.ml < 32 ? 2 : this.ml < 100 ? 3 : this.ml < 400 ? 4 : 5; this.s[0] = (top * 6 + e) * 8 + this.nb(); this.s[1] = (this.buf[this.len - 1] | 0) * 256 + c0; let f = 0;
    for (let w = 0; w < 2; w++) { const W = this.W[w], o = this.s[w] * this.nx; let d = 0; for (let i = 0; i < this.nx; i++) d += W[o + i] * x[i]; if (d > 11.99) d = 11.99; else if (d < -11.99) d = -11.99; this.q[w] = sq(d); f += d; } f /= 2; this.f = f;
    const p0 = sq(f), g = (f + 12) * 32 / 24, gi = Math.floor(g), gf = g - gi; let pa = 0; const cx = [(this.buf[this.len - 1] | 0) * 256 + c0, (Math.imul((this.buf[this.len - 1] | 0) | (this.buf[this.len - 2] | 0) << 8 | (this.buf[this.len - 3] | 0) << 16, 0x3D4D51CB) ^ Math.imul(c0, 0x2F0B4C47)) >>> 16];
    for (let a = 0; a < 2; a++) { const o = cx[a] * 33 + gi; this.ai[a] = gf > .5 ? o + 1 : o; pa += this.A[a][o] * (1 - gf) + this.A[a][o + 1] * gf; }
    let p = Math.floor(p0 * .5 + pa * .25); return p < 1 ? 1 : p > 65535 ? 65535 : p;
  }
  nb() { return 31 - Math.clz32(this.c0); }
  update(b) {
    const { at, P, C, x, nx } = this, R = this.rate[0]; for (let i = 0; i < at.length; i++) { const j = at[i], n = C[i][j], t = b ? 65535 : 0; P[i][j] += Math.trunc((t - P[i][j]) * R[n]); if (n < 24) C[i][j]++; }
    for (let w = 0; w < 2; w++) { const W = this.W[w], o = this.s[w] * nx, e = (b - this.q[w] / 65536) * (w ? .016 : .01); for (let i = 0; i < nx; i++) W[o + i] += e * x[i]; }
    for (let a = 0; a < 2; a++) { const A = this.A[a], j = this.ai[a]; A[j] += Math.trunc(((b ? 65535 : 0) - A[j]) / 50); }
    if (this.eb >= 0) { const hit = this.eb === b; this.MP[this.mi] += Math.trunc(((hit ? 65535 : 0) - this.MP[this.mi]) / 90); if (!hit) { this.ml = 0; this.mp = -1; } }
    this.c0 = this.c0 * 2 + b; if (this.c0 > 255) this.byte(this.c0 & 255);
  }
  byte(c) {
    this.buf[this.len++] = c; this.c0 = 1; const B = this.buf, L = this.len, alnum = c > 47 && c < 58 || c > 64 && c < 91 || c > 96 && c < 123 || c === 95 || c === 36; if (alnum) this.word = Math.imul(this.word + c, 0x2C9277B5) | 0; else if (this.word) { this.prev = this.word; this.word = 0; }
    let q = 0, i = 0; for (let k = 1; k <= 11; k++) { q = Math.imul(q ^ (B[L - k] | 0) + 1, 0x5BD1E995) ^ q >>> 13; if (k === this.O[i]) { this.h[i] = q + i; i++; } } this.h[i] = Math.imul(this.word ^ 0x1234567, 0x6F4F2A35) ^ (alnum ? 0 : c * 7919); this.h[i + 1] = Math.imul(this.word ^ Math.imul(this.prev, 0x31415927), 0x6F4F2A35) ^ (alnum ? 1 : c * 104729);
    if (this.mp >= 0) { this.mp++; this.ml++; } let k = 0; for (let j = 1; j <= 7; j++) k = Math.imul(k + (B[L - j] | 0) + 1, 0x2F0B4C47); k = k >>> 10; if (this.mp < 0 && L > 7) { this.mp = this.last[k]; if (this.mp >= 0) { let l = 0; while (l < 500 && this.mp - l > 0 && B[this.mp - 1 - l] === B[L - 1 - l]) l++; this.ml = l; if (l < 6) { this.mp = -1; this.ml = 0; } } } this.last[k] = L;
  }
  learn(b) { for (const c of b) for (let i = 7; i >= 0; i--) { this.predict(); this.update(c >> i & 1); } }
}
function unpack(old, data, n) { const M = new Model(old.length + n + 1), out = new Uint8Array(n); M.learn(old); let a = 0, b = 0xffffffff, v = 0, k = 0; for (; k < 4; k++) v = (v << 8 | data[k]) >>> 0; for (let j = 0; j < n; j++) { let c = 1; while (c < 256) { const r = b - a, m = a + Math.floor(r / 65536) * M.predict() + Math.floor(r % 65536 * .5), y = v <= m ? 1 : 0; if (y) b = m; else a = m + 1; M.update(y); c = c * 2 + y; while (((a ^ b) >>> 24) === 0) { a = a << 8 >>> 0; b = (b << 8 | 255) >>> 0; v = (v << 8 | (data[k++] | 0)) >>> 0; } } out[j] = c & 255; } return out; }
const [dir, list, old, out, size, sha] = process.argv.slice(2), W = new Map(readFileSync(list, 'utf8').split(/\s+/).filter(Boolean).map((w, i) => [w, i])), rows = [];
const crc = (k, b) => { let c = 0xffff ^ k; for (const x of b) { c ^= x << 8; for (let i = 0; i < 8; i++) c = c & 0x8000 ? c << 1 & 0xffff ^ 0x1021 : c << 1 & 0xffff; } return c; };
for (const f of readdirSync(dir).filter(f => f.endsWith('.txt')).sort()) {
  const w = readFileSync(dir + '/' + f, 'utf8').split(/\s+/).filter(Boolean), all = w.map(x => W.get(x)); let bad = -1;
  for (let i = 0; i < all.length;) {
    const q = all.slice(i, i + 49), b = []; let v = 0, m = 0; if (q.length === 49 && !q.includes(undefined)) for (const x of q.slice(1)) { v = v << 11 | x; m += 11; while (m >= 8) { b.push(v >> m - 8 & 255); m -= 8; } v &= (1 << m) - 1; }
    if (b.length && crc(q[0], b.slice(0, 64)) === (b[64] << 8 | b[65])) { rows[q[0]] = b.slice(0, 64); i += 49; bad = -1; } else { if (bad < 0) { bad = i; console.log('trouble in', f, 'at word', i, 'group that starts with', w[i]); } i++; }
  }
}
const missing = []; for (let i = 0; i < rows.length; i++) if (!rows[i]) missing.push(i); console.log(rows.length, 'lines, missing:', missing.join(' ') || 'none');
if (size) { const now = unpack(readFileSync(old), Uint8Array.from(rows.flat()), +size), h = createHash('sha256').update(now).digest('hex'); if (h !== sha) { console.log('not the tested file', h); process.exit(1); } writeFileSync(out, now); console.log('fine', h); }
