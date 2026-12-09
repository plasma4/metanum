// sgh-veblen.js — the slow-growing hierarchy past Γ₀: Veblen functions of several arguments.
// See README.md in this folder. Builds on sgh-engine.js (which stays the exact engine below Γ₀).
//
// Ordinals: Cantor normal form plus φ(a_k, …, a_1, a_0, η) with any number of arguments, each an
// ordinal of the notation. φ(a, η) is the two-argument function of sgh-engine.js, φ(1, 0, η) = Γ_η,
// φ(1, 0, 0, 0) is the Ackermann ordinal; the notation ends below the small Veblen ordinal.
//
// The idea, in one line: a term is still "a level and a count", but the level is now a list of numbers.
//
//   φ(a_k, …, a_1, a_0, η)   ↔   the count of the operator 10{β},   β = ω^k·g(a_k) + … + ω·g(a_1) + g(a_0)
//
// and MetaNum stores exactly that: a row [count, a0, a1, …, ak] is "apply 10{a0 + a1·ω + …} count times".
// The rules (they follow from the standard fundamental sequences; README has the derivations):
//  1. A successor level β = γ+1 (a0 ≥ 1): one step of η is b−1 more applications of 10{β};
//     base(β) = g(φ(β; 0)) is b applications of 10{β} on base(γ).
//  2. A limit level β (a0 = 0, lowest non-zero digit at position j): one step of η is b more applications
//     of 10{β}; base(β) is b applications on base(β with that digit lowered by one), except at β = ω^j,
//     where the iteration starts from 0 and the first two rounds are small.
//  3. A digit beyond 2^53 (an argument that is itself a large ordinal) cannot be stored as a level. The
//     level rounds up to the next limit level and the digit becomes its argument:
//         g(φ(1, λ, 0)) = 10{ω·2}(g(λ)),   g(φ(λ, 0, 0)) = 10{ω²}(g(λ)),   g(φ(λ, 0)) = 10{ω}(g(λ)).
//  4. A count beyond 2^53 moves up one level: (10{β})^N (E) = 10{β+1}(N).
// Everything is "exact at the precision a MetaNum stores", as in sgh-engine.js.
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory;
  else root.makeSGHVeblen = factory;
})(typeof self !== 'undefined' ? self : this, function makeSGHVeblen(M, engineFactory) {
  'use strict';
  const makeEngine = engineFactory || (typeof makeSGHEngine === 'function' ? makeSGHEngine : require('./sgh-engine.js'));
  const E = makeEngine(M);
  const TWO53 = 9007199254740992;

  // ───────────────────────── ordinal notation ─────────────────────────
  // An ordinal is an array of terms in decreasing order. A term is { lam, hi, arg, c }:
  //   φ(hi[n-1], …, hi[0], lam, arg) · c        (hi is absent or empty for the two-argument function)
  // so a term without `hi` is exactly a term of sgh-engine.js. lam = [] and no hi means ω^arg.
  const ZERO = Object.freeze([]);
  const nat = (n) => (n <= 0 ? ZERO : [{ lam: ZERO, arg: ZERO, c: n }]);
  const isZero = (a) => a.length === 0;
  const hasHi = (t) => !!(t.hi && t.hi.length);
  const isOneTerm = (t) => isZero(t.lam) && !hasHi(t) && isZero(t.arg);
  const asOrd = (t) => [{ lam: t.lam, hi: t.hi, arg: t.arg, c: 1 }];
  const isNat = (a) => a.length === 0 || (a.length === 1 && isOneTerm(a[0]));
  const natVal = (a) => (a.length ? a[0].c : 0);
  const width = (t) => 1 + (t.hi ? t.hi.length : 0);
  const at = (t, i) => (i === 0 ? t.lam : (t.hi && t.hi[i - 1]) || ZERO); // level argument at position i
  const levelArgs = (t) => { const out = []; for (let i = 0; i < width(t); i++) out.push(at(t, i)); return out; };

  function cmp(a, b) {
    const n = Math.min(a.length, b.length);
    for (let i = 0; i < n; i++) {
      const c = cmpTerm(a[i], b[i]);
      if (c) return c;
      if (a[i].c !== b[i].c) return a[i].c < b[i].c ? -1 : 1;
    }
    return a.length === b.length ? 0 : a.length < b.length ? -1 : 1;
  }
  // Veblen comparison. Find the highest position where the level arguments differ. If s is smaller
  // there, s < t exactly when every argument of s below that position is below t (and the mirror image).
  function cmpTerm(s, t) {
    for (let i = Math.max(width(s), width(t)) - 1; i >= 0; i--) {
      const c = cmp(at(s, i), at(t, i));
      if (c === 0) continue;
      return c < 0 ? belowAll(s, i, t) : -belowAll(t, i, s);
    }
    return cmp(s.arg, t.arg);
  }
  // −1 if every argument of s below position i is < t; 0 if s equals t (one of them IS t and the rest
  // are zero, so s is that fixed point); 1 otherwise.
  function belowAll(s, i, t) {
    const T = asOrd(t);
    let equal = false;
    const lower = [s.arg];
    for (let j = 0; j < i; j++) lower.push(at(s, j));
    for (let k = lower.length - 1; k >= 0; k--) { // from the highest lower argument down
      const c = cmp(lower[k], T);
      if (c > 0) return 1;
      if (c === 0) { for (let m = 0; m < k; m++) if (!isZero(lower[m])) return 1; equal = true; break; }
    }
    return equal ? 0 : -1;
  }
  // position where the level of u first exceeds the level of v (reading from the top), or −1
  function levelAbove(u, v) {
    for (let i = Math.max(width(u), width(v)) - 1; i >= 0; i--) {
      const c = cmp(at(u, i), at(v, i));
      if (c > 0) return i;
      if (c < 0) return -1;
    }
    return -1;
  }
  // is the single term z a fixed point of η ↦ φ(level of t; η)?
  function isFixedOf(z, t) {
    const i = levelAbove(z, t);
    if (i < 0) return false;
    const Z = asOrd(z);
    for (let j = 0; j < i; j++) if (cmp(at(t, j), Z) >= 0) return false;
    return true;
  }
  // the term φ(args…, arg), normalised: fixed points collapse (φ(1, ε₀) = ... stays, φ(0, ε₀) = ε₀, φ(Γ₀, 0) = Γ₀)
  function phiTerm(args, arg) { // args[0] = lam, args[i] = position i
    let n = args.length;
    while (n > 1 && isZero(args[n - 1])) n--;
    const t = { lam: args[0] || ZERO, hi: n > 1 ? args.slice(1, n) : undefined, arg: arg || ZERO, c: 1 };
    if (t.arg.length === 1 && t.arg[0].c === 1 && isFixedOf(t.arg[0], t)) return t.arg[0];
    if (isZero(t.arg)) {
      for (let j = 0; j < width(t); j++) {
        const a = at(t, j);
        if (isZero(a)) continue;
        // the lowest non-zero argument: if it is itself a term whose level beats t's above position j, t = that term
        if (a.length === 1 && a[0].c === 1 && !isOneTerm(a[0]) && levelAbove(a[0], t) > j) {
          const z = a[0], i = levelAbove(z, t);
          let ok = true;
          for (let m = j + 1; m < i; m++) if (cmp(at(t, m), asOrd(z)) >= 0) ok = false;
          if (ok) return z;
        }
        break;
      }
    }
    return t;
  }
  const phi = (...xs) => [phiTerm(xs.slice(0, -1).reverse(), xs[xs.length - 1])]; // phi(a_k, …, a_0, η)
  const omegaPow = (e) => [phiTerm([ZERO], e)];
  const W = omegaPow(nat(1));

  function add(a, b) {
    if (!b.length) return a;
    if (!a.length) return b;
    const t0 = b[0], out = [];
    for (const t of a) {
      const c = cmpTerm(t, t0);
      if (c > 0) out.push(t);
      else if (c === 0) { out.push({ lam: t0.lam, hi: t0.hi, arg: t0.arg, c: t.c + t0.c }); return out.concat(b.slice(1)); }
      else break;
    }
    return out.concat(b);
  }
  const isOmegaPower = (t) => isZero(t.lam) && !hasHi(t);
  const lexp = (t) => (isOmegaPower(t) ? t.arg : asOrd(t)); // t = ω^lexp(t)
  function mulNat(a, n) {
    if (n <= 0 || !a.length) return ZERO;
    return [{ lam: a[0].lam, hi: a[0].hi, arg: a[0].arg, c: a[0].c * n }, ...a.slice(1)];
  }
  function mul(a, b) {
    if (!a.length || !b.length) return ZERO;
    let out = ZERO;
    for (const s of b) {
      if (isOneTerm(s)) out = add(out, mulNat(a, s.c));
      else out = add(out, mulNat(omegaPow(add(lexp(a[0]), lexp(s))), s.c));
    }
    return out;
  }
  function pow(a, b) {
    if (!b.length) return nat(1);
    if (!a.length) return ZERO;
    if (isNat(a) && natVal(a) === 1) return nat(1);
    let out = nat(1);
    for (const s of b) {
      let f;
      if (isOneTerm(s)) {
        if (isNat(a)) { const v = Math.pow(natVal(a), s.c); if (!(v < TWO53)) throw new Error('finite power too large'); f = nat(v); }
        else { if (s.c > 64) throw new Error('exponent too large to expand'); f = nat(1); for (let i = 0; i < s.c; i++) f = mul(f, a); }
      } else {
        const e = lexp(s);
        let x;
        if (isNat(a)) x = isNat(e) ? omegaPow(nat(natVal(e) - 1)) : omegaPow(e);
        else x = mul(lexp(a[0]), omegaPow(e));
        f = omegaPow(x);
        if (s.c > 1) f = omegaPow(mul(lexp(f[0]), nat(s.c)));
      }
      out = mul(out, f);
    }
    return out;
  }
  const isSucc = (a) => a.length > 0 && isOneTerm(a[a.length - 1]);
  // does the ordinal use only the two-argument function (so sgh-engine.js can take it as it is)?
  function isBinary(a) {
    for (const t of a) { if (hasHi(t)) return false; if (!isBinary(t.lam) || !isBinary(t.arg)) return false; }
    return true;
  }

  // ── text ──
  const NAMES = ['', 'ε', 'ζ', 'η'];
  const isGamma = (t) => hasHi(t) && t.hi.length === 1 && isNat(t.hi[0]) && natVal(t.hi[0]) === 1 && isZero(t.lam);
  function text(a) {
    if (!a.length) return '0';
    return a.map((t) => {
      if (isOneTerm(t)) return String(t.c);
      let s;
      if (isGamma(t)) s = 'Γ_' + wrap(t.arg);
      else if (hasHi(t)) s = 'φ(' + levelArgs(t).reverse().map(text).join(', ') + ', ' + text(t.arg) + ')';
      else if (isZero(t.lam)) s = isNat(t.arg) && natVal(t.arg) === 1 ? 'ω' : 'ω^' + wrap(t.arg);
      else if (isNat(t.lam) && natVal(t.lam) <= 3) s = NAMES[natVal(t.lam)] + '_' + wrap(t.arg);
      else s = 'φ(' + text(t.lam) + ', ' + text(t.arg) + ')';
      return t.c === 1 ? s : s + '·' + t.c;
    }).join(' + ');
  }
  function wrap(a) {
    if (!a.length) return '0';
    const s = text(a);
    return a.length === 1 && (a[0].c === 1 || isOneTerm(a[0])) && !/[ ,]/.test(s) ? s : '(' + s + ')';
  }
  const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  function html(a, depth = 0) {
    if (depth > 2) { const s = text(a); return '<span class="flat">' + esc(s.length > 60 ? s.slice(0, 58) + '…' : s) + '</span>'; }
    if (!a.length) return '0';
    return a.map((t) => {
      if (isOneTerm(t)) return String(t.c);
      let s;
      if (isGamma(t)) s = 'Γ<sub>' + html(t.arg, depth + 1) + '</sub>';
      else if (hasHi(t)) s = 'φ(' + levelArgs(t).reverse().map((x) => html(x, depth + 1)).join(', ') + ', ' + html(t.arg, depth + 1) + ')';
      else if (isZero(t.lam)) s = isNat(t.arg) && natVal(t.arg) === 1 ? 'ω' : 'ω<sup>' + html(t.arg, depth + 1) + '</sup>';
      else if (isNat(t.lam) && natVal(t.lam) <= 3) s = NAMES[natVal(t.lam)] + '<sub>' + html(t.arg, depth + 1) + '</sub>';
      else s = 'φ(' + html(t.lam, depth + 1) + ', ' + html(t.arg, depth + 1) + ')';
      return t.c === 1 ? s : s + '·' + t.c;
    }).join(' + ');
  }

  // ── parser: w ω · e_x ε_x · z_x ζ_x · eta_x η_x · G_x Γ_x · phi(a, …, b) φ(a, …, b) · + * ^ ( ) · numbers ──
  function parse(src) {
    const sub = { '₀': '0', '₁': '1', '₂': '2', '₃': '3', '₄': '4', '₅': '5', '₆': '6', '₇': '7', '₈': '8', '₉': '9' };
    const s = String(src).replace(/[₀-₉]/g, (c) => '_' + sub[c]).replace(/_(?=_)/g, '').replace(/\s+/g, '').replace(/·/g, '*').replace(/×/g, '*');
    let p = 0;
    const peek = () => s[p];
    const expect = (c) => { if (s[p] !== c) throw new Error('expected "' + c + '" at ' + p + ' in ' + s); p++; };
    function sum() { let a = prod(); while (peek() === '+') { p++; a = add(a, prod()); } return a; }
    function prod() { let a = power(); while (peek() === '*') { p++; a = mul(a, power()); } return a; }
    function power() { const a = atom(); if (peek() === '^') { p++; return pow(a, power()); } return a; }
    function subscript() {
      if (peek() === '_') p++;
      if (peek() === '{') { p++; const a = sum(); expect('}'); return a; }
      if (peek() === '(') { p++; const a = sum(); expect(')'); return a; }
      const m = s.slice(p).match(/^\d+/);
      if (m) { p += m[0].length; return nat(+m[0]); }
      return atom();
    }
    function atom() {
      const rest = s.slice(p);
      let m;
      if ((m = rest.match(/^\d+/))) { p += m[0].length; return nat(+m[0]); }
      if (peek() === '(') { p++; const a = sum(); expect(')'); return a; }
      if (rest[0] === 'ω' || rest[0] === 'w') { p++; return W; }
      if ((m = rest.match(/^(phi|φ)\(/))) {
        p += m[0].length;
        const xs = [sum()];
        while (peek() === ',') { p++; xs.push(sum()); }
        expect(')');
        if (xs.length < 2) throw new Error('phi needs at least two arguments');
        return phi(...xs);
      }
      if ((m = rest.match(/^(eta|η)/))) { p += m[0].length; return phi(nat(3), subscript()); }
      if ((m = rest.match(/^(G|Γ)/))) { p += m[0].length; return phi(nat(1), ZERO, subscript()); }
      if ((m = rest.match(/^(e|ε)/))) { p += m[0].length; return phi(nat(1), subscript()); }
      if ((m = rest.match(/^(z|ζ)/))) { p += m[0].length; return phi(nat(2), subscript()); }
      throw new Error('cannot read "' + rest.slice(0, 12) + '"');
    }
    const r = sum();
    if (p !== s.length) throw new Error('unexpected "' + s.slice(p) + '"');
    return r;
  }

  // ───────────────────────── levels and MetaNum rows ─────────────────────────
  // A level is its digits, lowest first, without trailing zeros: [5] = 5 arrows' operator, [0, 1] = ω,
  // [3, 1] = ω+3, [0, 0, 2] = ω²·2. A MetaNum row [count, a0, a1, …] carries the same digits; a level
  // below maxCols lives in the first row instead, and a single-digit level above it is the row [count, k].
  const COLS = M.maxCols || 20, ROWS = M.maxRows || 20;
  const num = (x) => (x instanceof M ? x : M(x));
  const mk = (array) => M.fromObject({ sign: 1, layer: 0, array });
  const small = (x) => (x instanceof M ? (x.lt(TWO53) ? x.toNumber() : null) : x < TWO53 ? x : null);
  const trim = (lv) => { let n = lv.length; while (n > 0 && !lv[n - 1]) n--; return n === lv.length ? lv : lv.slice(0, n); };
  function cmpLv(a, b) {
    if (a.length !== b.length) return a.length < b.length ? -1 : 1;
    for (let i = a.length - 1; i >= 0; i--) if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
  }
  const succLv = (lv) => { const o = lv.slice(); o[0] = (o[0] || 0) + 1; return o; };
  const lvText = (lv) => {
    if (!lv.length) return '0';
    const parts = [];
    for (let i = lv.length - 1; i >= 0; i--) if (lv[i]) parts.push(i === 0 ? String(lv[i]) : (i === 1 ? 'ω' : 'ω^' + i) + (lv[i] > 1 ? '·' + lv[i] : ''));
    return parts.join('+');
  };
  const rowLevel = (row) => (row.length === 2 ? [row[1]] : trim(row.slice(1)));
  const levelRow = (lv, count) => (lv.length <= 1 ? [count, lv[0] || 0] : [count].concat(lv));
  // What sits on top of v: { kind: 'plain' } | { kind: 'level', lv, count } | { kind: 'layer', layer, lv, count }
  function top(v) {
    const j = v.toJSON(), a = j.array;
    const last = a.length > 1 ? a[a.length - 1] : null;
    if (j.layer > 0) return { kind: 'layer', layer: j.layer, lv: last ? rowLevel(last) : [], count: last ? last[0] : 0, array: a };
    if (last) return { kind: 'level', lv: rowLevel(last), count: last[0], array: a };
    const r0 = a[0];
    for (let i = r0.length - 1; i >= 1; i--) if (r0[i] > 0) return { kind: 'level', lv: [i], count: r0[i], array: a };
    return { kind: 'plain', lv: [], count: 0, array: a };
  }
  // (10{lv})^n (v) for v beyond 2^53: n more applications of that level; absorbed by anything higher
  function applyLevel(v, lv, n) {
    const t = top(v);
    if (t.kind === 'layer') return v;
    if (cmpLv(t.lv, lv) > 0) return v;
    const a = t.array.map((r) => r.slice());
    if (lv.length === 1 && lv[0] < COLS) {
      const r0 = a[0], k = lv[0];
      while (r0.length <= k) r0.push(0);
      r0[k] = Math.min(r0[k] + n, Number.MAX_SAFE_INTEGER);
    } else {
      const row = a.find((r, i) => i > 0 && cmpLv(rowLevel(r), lv) === 0);
      if (row) row[0] = Math.min(row[0] + n, Number.MAX_SAFE_INTEGER);
      else a.push(levelRow(lv, n));
    }
    return mk(a);
  }
  // v with n applications of its top level removed (null if v does not have that level on top)
  function peel(v, lv, n = 1) {
    const t = top(v);
    if (t.kind !== 'level' || cmpLv(t.lv, lv) !== 0) return null;
    const a = t.array.map((r) => r.slice());
    if (a.length === 1) { a[0][lv[0]] -= n; while (a[0].length > 1 && !a[0][a[0].length - 1]) a[0].pop(); }
    else { a[a.length - 1][0] -= n; if (a[a.length - 1][0] <= 0) a.pop(); }
    return mk(a);
  }
  // MetaNum keeps at most maxRows rows; see sgh-engine.js. `floorOf` is the lowest level that is stored.
  function floorOf(v) {
    const a = v.toJSON().array;
    if (a.length < ROWS) return null;
    let lo = null;
    for (let i = 1; i < a.length; i++) { const lv = rowLevel(a[i]); if (!lo || cmpLv(lv, lo) < 0) lo = lv; }
    return lo;
  }
  function clip(x, floor) {
    if (!floor) return x;
    const j = x.toJSON();
    if (j.layer > 0 || j.array.length < 2) return x;
    const keep = j.array.filter((r, i) => i === 0 || cmpLv(rowLevel(r), floor) >= 0);
    return keep.length === j.array.length ? x : mk(keep.map((r) => r.slice()));
  }

  // ───────────────────────── the evaluator for one base b ─────────────────────────
  function forBase(b) {
    const eng = E.forBase(b);
    const gMemo = new Map(), baseMemo = new Map();
    const max = (x, y) => (x.gte(y) ? x : y);

    // the next level down in the chain that base() and the reader walk: β−1, or β with its lowest
    // non-zero digit lowered by one (null when that leaves nothing, i.e. β = ω^j)
    function lower(lv) {
      const o = lv.slice();
      let j = 0;
      while (!o[j]) j++;
      o[j] -= 1;
      return trim(o);
    }
    const isLimit = (lv) => lv.length > 1 && !lv[0];
    const unit = (lv) => (isLimit(lv) ? b : b - 1); // applications of 10{lv} per successor step of η

    // base(β) = g(φ(β; 0))
    function base(lv) {
      if (lv.length <= 1) return eng.base(lv[0] || 0);
      const key = lv.join(',');
      if (baseMemo.has(key)) return baseMemo.get(key);
      const chain = [];
      let cur = lv, bottom = null;
      while (bottom === null) {
        if (cur.length <= 1) { bottom = eng.base(cur[0] || 0); break; }
        if (chain.length >= ROWS + 4) { bottom = eng.base(COLS - 1); break; } // rows this far down are not stored
        const down = lower(cur);
        if (isLimit(cur) && down.length === 0) {
          // β = ω^j: x_0 = 0, x_{k+1} = base(β with digit x_k one position down), b+1 rounds.
          // Round 1 gives base(0) = 1; after that each round is a level with a small digit, until the
          // value is too large to be a digit and the round becomes one application of 10{β}.
          const j = cur.length - 1;
          let x = 1, val = null;
          for (let round = 0; round < b; round++) {
            if (val === null) {
              const digit = []; digit[j - 1] = x; for (let i = 0; i < j - 1; i++) digit[i] = 0;
              const bv = base(trim(digit)), s = small(bv);
              if (s === null) val = bv; else x = s;
            } else val = applyLevel(val, cur, 1);
          }
          bottom = val === null ? M(x) : val;
          break;
        }
        chain.push(cur);
        cur = down;
      }
      let v = bottom;
      for (let i = chain.length - 1; i >= 0; i--) v = applyLevel(v, chain[i], b);
      baseMemo.set(key, v);
      return v;
    }
    // S_β^N(E): N successor steps of η from the value E
    function stepN(lv, Eval, N) {
      if (lv.length <= 1) return eng.stepN(lv[0] || 0, Eval, N);
      N = num(N);
      if (N.lte(0)) return Eval;
      const n = small(N), t = top(Eval);
      const above = t.kind === 'layer' || cmpLv(t.lv, lv) > 0; // E already carries a higher level
      if (n !== null && n * unit(lv) < TWO53) return above ? Eval : applyLevel(Eval, lv, n * unit(lv));
      return max(applyLevel(N, succLv(lv), 1), Eval); // rule 4
    }

    // ── g ──
    function g(a) {
      let s = M(0);
      for (const t of a) s = s.add(gTerm(t).mul(t.c));
      return s;
    }
    // largest fixed point Z ≤ x of η ↦ φ(level of t; η): it is the leading term of x, or lies inside one of its arguments
    function fixedBelow(x, t) {
      if (!x.length) return null;
      const u = x[0];
      if (isFixedOf(u, t)) return u;
      let best = null;
      for (const a of [u.arg].concat(levelArgs(u))) {
        const z = fixedBelow(a, t);
        if (z && (!best || cmpTerm(z, best) > 0)) best = z;
      }
      return best;
    }
    function gTerm(t) {
      if (isOneTerm(t)) return M(1);
      const key = text(asOrd(t));
      if (gMemo.has(key)) return gMemo.get(key);
      let r;
      if (isBinary(asOrd(t))) r = eng.gTerm(t);
      else {
        // the digits of the level: g of each level argument
        const args = levelArgs(t), digits = [];
        let hugeAt = -1;
        for (let i = 0; i < args.length; i++) { const d = g(args[i]), s = small(d); digits.push(s === null ? d : s); if (s === null) hugeAt = i; }
        if (hugeAt >= 0) {
          // rule 3: round the level up past the highest huge digit, and apply it to that digit
          const up = [];
          for (let i = 0; i <= hugeAt; i++) up.push(0);
          for (let i = hugeAt + 1; i < digits.length; i++) up.push(digits[i]);
          up[hugeAt + 1] = (up[hugeAt + 1] || 0) + 1;
          r = applyLevel(digits[hugeAt], trim(up), 1);
          for (const a of args.concat([t.arg])) r = max(r, g(a)); // an argument that is larger absorbs the term
        } else {
          const lv = trim(digits);
          const Z = fixedBelow(t.arg, t);
          r = Z ? stepN(lv, gTerm(Z), g(t.arg).sub(gTerm(Z))) : stepN(lv, base(lv), g(t.arg));
        }
      }
      gMemo.set(key, r);
      return r;
    }
    return { b, eng, g: (a) => ({ value: g(a) }), gTerm, base, stepN, lower, isLimit, unit, fixedBelow };
  }

  return {
    ZERO, nat, W, phi, phiTerm, omegaPow, add, mul, mulNat, pow, cmp, cmpTerm, isSucc, isBinary, asOrd, isOneTerm, isFixedOf, levelArgs,
    text, html, parse, forBase, engine: E,
    top, applyLevel, peel, floorOf, clip, cmpLv, succLv, lvText, rowLevel, trim, small,
  };
});
