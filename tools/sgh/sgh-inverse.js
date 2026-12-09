// sgh-inverse.js — read any MetaNum value as an ordinal: the largest α with g_α(b) ≤ value, up to
// MetaNum's ceiling. See README.md in this folder.
//
//   const inv = makeSGHInverse(MetaNum).forBase(10);
//   inv.read(MetaNum(10).tetr(10))          → { text: 'ε_0', kind: 'exact', … }
//   inv.read(MetaNum.GRAHAMS_NUMBER)        → { text: 'φ(φ(φ(Γ_5 + 1, 0), 0), 0)', kind: 'counts', … }
//   inv.read(MetaNum(10).epsilonate(3))     → { text: 'ψ(Ω^Ω^(Ω^2·ω))', kind: 'level', … }
//
// Three regions, and what "accurate" means in each (`kind`):
//   exact   below Γ₀            sgh-engine.js: every stored digit is read (two-argument Veblen).
//   counts  Γ₀ to level ω^ω     sgh-veblen.js: the top row's level and count are read exactly and the
//                               rows below it as far as they are visible (several-argument Veblen).
//   level   above level ω^ω     MetaNum stores a marker here, not a number with digits. The reader
//                               names the level the marker stands for, in ψ notation.
// `trunc` means lower terms exist but are not stored in the number.
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory;
  else root.makeSGHInverse = factory;
})(typeof self !== 'undefined' ? self : this, function makeSGHInverse(M, veblenFactory) {
  'use strict';
  const makeVeblen = veblenFactory || (typeof makeSGHVeblen === 'function' ? makeSGHVeblen : require('./sgh-veblen.js'));
  const V = typeof makeVeblen.forBase === 'function' ? makeVeblen : makeVeblen(M);
  const TWO53 = 9007199254740992;
  const num = (x) => (x instanceof M ? x : M(x));

  // ───────────── level names above ω^ω ─────────────
  // A layered value is "level ω^ω^…^β (layer many ω's) applied to an argument". Operators and ordinals
  // correspond by writing the level with Ω for ω: the successor-level operator 10{β+1} is the function
  // η ↦ ψ(Ω^β̂·(1+η)), and a limit-level operator 10{λ} applied to X is ψ(Ω^(λ̂ with ξ in its slot)),
  // ξ the ordinal of X. `slot` writes that last form. Expressions: { lv } (digits) or { exp: expression }.
  const lvOmega = (lv, O) => {
    if (!lv.length) return '0';
    const parts = [];
    for (let i = lv.length - 1; i >= 0; i--) if (lv[i]) parts.push(i === 0 ? String(lv[i]) : (i === 1 ? O : O + '^' + i) + (lv[i] > 1 ? '·' + lv[i] : ''));
    return parts.join(' + ');
  };
  const wrapped = (s) => { // is s one parenthesised group already?
    if (s[0] !== '(') return false;
    for (let i = 0, d = 0; i < s.length; i++) { if (s[i] === '(') d++; else if (s[i] === ')' && --d === 0) return i === s.length - 1; }
    return false;
  };
  const paren = (s) => (/^[^ +·^]+$/.test(s) || wrapped(s) ? s : '(' + s + ')');
  function exprText(x, O) { return x.exp ? O + '^' + paren(exprText(x.exp, O)) : lvOmega(x.lv, O); }
  // the Ω-form of a limit level with ξ (a string) in its fundamental-sequence slot
  function slot(x, xi) {
    if (x.exp) {
      const e = x.exp;
      if (!e.exp && e.lv[0] >= 1) { // ω^(γ+1)[ξ] = ω^γ·ξ
        const g = e.lv.slice(); g[0] -= 1;
        const gt = V.trim(g);
        return gt.length ? 'Ω^' + paren(lvOmega(gt, 'Ω')) + '·' + paren(xi) : xi;
      }
      return 'Ω^' + paren(slot(e, xi));
    }
    // a digit level: lower the lowest non-zero digit, put ξ one position down
    const lv = x.lv.slice();
    let j = 0;
    while (!lv[j]) j++;
    lv[j] -= 1;
    const rest = lvOmega(V.trim(lv), 'Ω');
    const s = (j - 1 === 0 ? '' : j - 1 === 1 ? 'Ω·' : 'Ω^' + (j - 1) + '·') + paren(xi);
    return rest === '0' ? s : rest + ' + ' + s;
  }

  function forBase(b) {
    const e = V.forBase(b), eng = e.eng;
    const limit = () => eng.limit();
    let floor = null, budget = 0;

    // the ordinal of a count or an argument: a number, or a MetaNum of any size
    function readOrd(x, depth) {
      if (!(x instanceof M)) return { ord: eng.maxOrdInt(Math.max(0, Math.floor(x))), trunc: false };
      const s = V.small(x);
      if (s !== null && x.lt(eng.base(1))) return { ord: eng.maxOrdInt(Math.floor(s)), trunc: false };
      if (x.lt(limit())) { const r = eng.maxOrd(x, { ms: 400, budget: 200 }); return { ord: r.ord, trunc: r.trunc }; }
      return high(x, depth + 1);
    }
    const digitOrd = (d) => eng.maxOrdInt(d);
    // φ(level digits as ordinals; η)
    const termOf = (lv, eta) => V.phiTerm(lv.map(digitOrd), eta);

    // Γ₀ and above, below level ω^ω: read the top row
    function high(v, depth) {
      const t = V.top(v);
      if (t.kind === 'layer') return null; // handled by readLayer
      budget--;
      const lv = t.lv, cl = (x) => V.clip(x, floor && V.cmpLv(lv, floor) >= 0 ? floor : null);
      if (depth > 12 || budget <= 0) return { ord: [termOf(lv, V.ZERO)], trunc: true };
      const B = e.base(lv);
      if (cl(B).lte(v)) {
        // v is at or past φ(lv; 0): count successor steps of η, then the applications left over
        const u = e.unit(lv);
        const cB = V.top(B).count;
        let N = Math.max(0, Math.floor((t.count - cB) / u));
        while (N > 0 && cl(e.stepN(lv, B, N)).gt(v)) N--;
        while (cl(e.stepN(lv, B, N + 1)).lte(v) && N < TWO53) N++;
        let Z = termOf(lv, readOrd(N, depth).ord);
        let left = t.count - V.top(e.stepN(lv, B, N)).count;
        for (; left > 0 && left < b; left--) {
          const zOrd = V.asOrd(Z);
          let next;
          if (e.isLimit(lv)) next = slotTerm(lv, V.add(zOrd, V.nat(1)));      // one more application: the digit form on Z+1
          else next = termOf(e.lower(lv), V.mulNat(zOrd, 2));                  // one more application: η = Z·2 one level down
          if (cl(e.gTerm(next)).gt(v)) break;
          Z = next;
        }
        const exact = e.gTerm(Z).cmp(v) === 0;
        return { ord: [Z], trunc: !exact };
      }
      // below φ(lv; 0): v = 10{lv}(X) with the argument X carrying the information
      const X = V.peel(v, lv);
      const inner = readOrd(X, depth).ord;
      let term;
      if (e.isLimit(lv)) {
        term = slotTerm(lv, inner);
        if (V.cmp(V.asOrd(term), inner) <= 0) term = slotTerm(lv, V.add(inner, V.nat(1))); // inner was a fixed point of the slot
      } else {
        const down = e.lower(lv);
        term = termOf(down, inner);
        if (e.fixedBelow(inner, term) || V.cmp(V.asOrd(term), inner) <= 0) term = termOf(down, V.mulNat(inner, 2));
      }
      let ord = [term];
      // never above v: if rounding pushed the reading over, fall back to the argument itself
      if (cl(e.gTerm(term)).gt(v)) ord = inner;
      return { ord, trunc: e.g(ord).value.cmp(v) !== 0 };
    }
    // φ(level with its lowest non-zero digit lowered by one and the ordinal ξ one position down; 0)
    function slotTerm(lv, xi) {
      const o = lv.slice();
      let j = 0;
      while (!o[j]) j++;
      o[j] -= 1;
      const args = o.map(digitOrd);
      args[j - 1] = xi;
      return V.phiTerm(args, V.ZERO);
    }

    // above level ω^ω: name the level the marker stands for
    function layerLevel(t) {
      if (t.layer > 4) return null; // a tower too tall to write out
      let x = { lv: t.lv.length ? t.lv : [1] };
      for (let i = 0; i < t.layer; i++) x = { exp: x };
      return x;
    }
    function readLayer(v) {
      const t = V.top(v), x = layerLevel(t);
      if (!x) {
        const h = t.layer + 2; // ω^ω^…^(ω^k) with `layer` ω's is about a tower of layer+2
        const text = 'ψ(Ω↑↑' + h + ')';
        return { ord: null, text, html: text, trunc: true, kind: 'level', level: 'ω↑↑' + h,
          note: 'a tower of ' + h + ' ω\'s; ψ(Ω↑↑n) climbs to the Bachmann–Howard ordinal as n grows' };
      }
      // the argument the level is applied to: the first row, when it is a plain number or an E-form
      const r0 = v.toJSON().array[0];
      let xi = 'ω';
      if (r0.length <= 2 && r0[0] > 0) {
        const arg = M.fromObject({ sign: 1, layer: 0, array: [r0] });
        if (arg.gt(b)) { const r = readOrd(arg, 0); xi = V.text(r.ord) + (r.trunc ? ' + …' : ''); }
      }
      const level = exprText(x, 'ω');
      const text = 'ψ(Ω^' + paren(slot(x, xi)) + (t.count > 1 ? '·' + t.count : '') + ')';
      return { ord: null, text, html: text.replace(/</g, '&lt;'), trunc: true, kind: 'level', level,
        note: 'above level ω^ω MetaNum stores a marker: this names the level ' + level + ' it stands for' };
    }

    function read(v, opts = {}) {
      v = num(v);
      if (v.isNaN()) throw new Error('not a number');
      if (!v.isFinite()) return { ord: null, text: '∞', html: '∞', trunc: true, kind: 'level', note: 'past MetaNum\'s ceiling' };
      if (v.lt(TWO53)) v = v.floor();
      budget = opts.budget || 200;
      let r, kind;
      if (V.top(v).kind === 'layer') return finish(readLayer(v), v);
      if (v.lt(limit())) { const m = eng.maxOrd(v, opts); r = { ord: m.ord, trunc: m.trunc, approx: m.approx }; kind = 'exact'; }
      else { floor = V.floorOf(v); r = high(v, 0); kind = 'counts'; }
      r.kind = kind;
      r.text = V.text(r.ord) + (r.trunc ? ' + …' : '');
      r.html = V.html(r.ord) + (r.trunc ? ' <span class="dim">+ …</span>' : '');
      return finish(r, v);
    }
    function finish(r, v) { r.fgh = fgh(v); return r; }

    // ───────────── fast-growing hierarchy, roughly ─────────────
    // k arrows is about f_{k+1}; a level β ≥ ω is about f_β; the argument is the count on top.
    function fgh(v) {
      v = num(v);
      if (!v.isFinite()) return '—';
      const t = V.top(v);
      const n = (x) => (x >= 1e6 ? x.toExponential(2).replace('+', '') : String(Math.round(x * 100) / 100));
      const lg2 = 3.321928094887362; // log2(10); f_2(n) = n·2^n is about 2^n
      if (t.kind === 'plain') return v.lt(1024) ? '—' : 'f_2(' + n(v.log10().toNumber() * lg2) + ')';
      if (t.kind === 'layer') { const x = layerLevel(t); return 'f_{' + (x ? exprText(x, 'ω') : 'ω↑↑' + (t.layer + 2)) + '}(' + b + ')'; }
      if (t.lv.length === 1) {
        const k = t.lv[0]; // operator level k: the value is about 10{k+1}(count + 2)
        if (k === 1 && t.count <= 2) { // 10^a or 10^10^a: one or two rounds of f_2
          const a0 = t.array[0][0] * lg2;
          return t.count === 1 ? 'f_2(' + n(a0) + ')' : 'f_2(f_2(' + n(a0) + '))';
        }
        return 'f_' + (k + 2) + '(' + n(t.count + 2) + ')';
      }
      return 'f_{' + V.lvText(V.succLv(t.lv)) + '}(' + n(t.count + 2) + ')';
    }

    return { b, read, fgh, limit, veblen: e };
  }

  return { forBase, veblen: V };
});
