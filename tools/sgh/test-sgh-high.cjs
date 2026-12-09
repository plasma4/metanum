// node tools/sgh/test-sgh-high.cjs [path/to/metanum.js] — tests for sgh-veblen.js and sgh-inverse.js
const path = require('path');
const lib = process.argv[2] || path.join(__dirname, '../../metanum.js');
const M = require(path.resolve(lib)); global.MetaNum = M;
const I = require('./sgh-inverse.js')(M), V = I.veblen;
let pass = 0, fail = 0;
const J = (x) => { const s = JSON.stringify(x.array) + (x.layer ? ' L' + x.layer : ''); return s.length > 90 ? s.slice(0, 87) + '…' : s; };
function check(label, ok, detail) { if (ok) pass++; else { fail++; console.log('FAIL | ' + label + (detail ? ' | ' + detail : '')); } }
const P = V.parse, T = (a) => V.text(a);

// ── A. notation: fixed points collapse, order, print and parse ──
check('A φ(0, ε₀) = ε₀', V.cmp(P('w^e_0'), P('e_0')) === 0 && T(P('w^e_0')) === 'ε_0');
check('A φ(Γ₀, 0) = Γ₀', T(P('phi(G_0, 0)')) === 'Γ_0', T(P('phi(G_0, 0)')));
check('A Γ at a fixed point of Γ collapses', T(P('G_{phi(1,1,0)}')) === 'φ(1, 1, 0)', T(P('G_{phi(1,1,0)}')));
check('A φ(1, 0, φ(2,0,0)) = φ(2,0,0)', T(P('phi(1,0,phi(2,0,0))')) === 'φ(2, 0, 0)');
check('A φ(Γ₀, 1) is a term of its own', T(P('phi(G_0, 1)')) === 'φ(Γ_0, 1)');
check('A leading zeros drop: φ(0, 2, x) = ζ_x', T(P('phi(0,2,w)')) === 'ζ_ω');
const ORDER = ['w', 'e_0', 'phi(w,0)', 'phi(e_0,0)', 'G_0', 'G_0+1', 'e_{G_0+1}', 'phi(G_0,1)', 'phi(G_0+1,0)', 'G_1', 'G_w', 'G_{G_0}', 'phi(1,1,0)', 'phi(phi(1,1,0)+1,0)', 'G_{phi(1,1,0)+1}', 'phi(1,1,1)',
  'phi(1,2,0)', 'phi(1,w,0)', 'phi(1,G_0,0)', 'phi(1,phi(1,G_0,0),0)', 'phi(2,0,0)', 'phi(2,0,1)', 'phi(2,1,0)', 'phi(3,0,0)', 'phi(w,0,0)', 'phi(G_0,0,0)', 'phi(1,0,0,0)', 'phi(1,0,0,1)', 'phi(1,0,1,0)',
  'phi(1,0,G_0,0)', 'phi(1,1,0,0)', 'phi(2,0,0,0)', 'phi(1,0,0,0,0)'];
for (let i = 1; i < ORDER.length; i++) check('A ' + ORDER[i - 1] + ' < ' + ORDER[i], V.cmp(P(ORDER[i - 1]), P(ORDER[i])) < 0 && V.cmp(P(ORDER[i]), P(ORDER[i - 1])) > 0);
for (const s of ORDER) check('A print then parse ' + s, V.cmp(P(T(P(s))), P(s)) === 0, T(P(s)));

// ── B. base 10: an increasing ladder across Γ₀, every kind of level, and huge digits ──
const LADDER = ['e_0', 'phi(w,0)', 'phi(e_0,0)', 'phi(phi(e_0,0),0)', 'G_0', 'phi(G_0+1,0)', 'G_1', 'G_2', 'G_w', 'G_{w^2+3}', 'G_{e_0}', 'G_{G_0}', 'phi(1,1,0)', 'phi(1,1,1)', 'phi(1,1,w)', 'phi(1,2,0)', 'phi(1,9,0)',
  'phi(1,w,0)', 'phi(1,w,1)', 'phi(1,w+1,0)', 'phi(1,w^2,0)', 'phi(1,w^w,0)', 'phi(1,e_0,0)', 'phi(1,G_0,0)', 'phi(2,0,0)', 'phi(2,0,1)', 'phi(2,1,0)', 'phi(2,w,3)', 'phi(3,0,0)', 'phi(9,9,0)', 'phi(w,0,0)', 'phi(w,0,1)', 'phi(w,1,0)',
  'phi(w+1,0,0)', 'phi(w^2,0,0)', 'phi(w^w,0,0)', 'phi(e_0,0,0)', 'phi(G_0,0,0)', 'phi(1,0,0,0)', 'phi(1,0,0,1)', 'phi(1,0,1,0)', 'phi(1,0,w,0)', 'phi(1,0,e_0,0)', 'phi(1,1,0,0)', 'phi(1,w,0,0)', 'phi(2,0,0,0)', 'phi(w,0,0,0)',
  'phi(e_0,0,0,0)', 'phi(1,0,0,0,0)', 'phi(1,0,0,0,0,0)', 'phi(3,0,2,0,1,5)', 'phi(1,0,0,0,0,0,0,0,0,0,0)'];
{
  const inv = I.forBase(10), e = inv.veblen;
  check('B g(Γ₀) is the limit of the two-argument engine', e.g(P('G_0')).value.cmp(e.eng.limit()) === 0);
  let prev = null, prevS = '';
  for (const s of LADDER) {
    const a = P(s), v = e.g(a).value;
    if (prev) check('B g(' + prevS + ') ≤ g(' + s + ')', v.cmp(prev) >= 0, J(prev) + ' > ' + J(v));
    const r = inv.read(v), back = e.g(r.ord).value;
    check('B reading g(' + s + ') gives the same value', back.cmp(v) === 0, r.text.slice(0, 70) + ' → ' + J(back) + ' vs ' + J(v));
    check('B reading g(' + s + ') gives the ordinal back', V.cmp(r.ord, a) === 0 || /\d\d|w\^w,|\^2,/.test(s), r.text.slice(0, 70));
    prev = v; prevS = s;
  }
  // where the values sit against MetaNum's own operators
  const X = M(10), g = (s) => e.g(P(s)).value;
  check('B 10{ω+1}10 < g(Γ₀) < 10{ω+1}11', X.expande(10).lt(g('G_0')) && g('G_0').lt(X.expande(11)));
  check('B 10{ω²+1}10 < g(φ(1,0,0,0)) < 10{ω²+1}11', X.megote(10).lt(g('phi(1,0,0,0)')) && g('phi(1,0,0,0)').lt(X.megote(11)));
  check('B 10{ω³+1}10 < g(φ(1,0,0,0,0)) < 10{ω³+1}11', X.powiainate(10).lt(g('phi(1,0,0,0,0)')) && g('phi(1,0,0,0,0)').lt(X.powiainate(11)));
  check('B g(φ(1,ε₀,0)) = 10{ω·2}(10↑↑10)', g('phi(1,e_0,0)').cmp(X.aperioexpande(X.tetr(10))) === 0, J(g('phi(1,e_0,0)')) + ' vs ' + J(X.aperioexpande(X.tetr(10))));
  check('B g(φ(ε₀,0,0)) = 10{ω²}(10↑↑10)', g('phi(e_0,0,0)').cmp(X.aperionate(X.tetr(10))) === 0);
  check('B Graham reads as a few steps past Γ₅', /^φ\(φ\(.*Γ_5 \+ 1/.test(inv.read(M.GRAHAMS_NUMBER).text), inv.read(M.GRAHAMS_NUMBER).text);
}

// ── C. every base: MetaNum's own values in increasing order ──
const OPS = ['aperiote', 'expande', 'multiexpande', 'powerexpande', 'aperioexpande', 'explode', 'multiexplode', 'aperioexplode', 'detonate', 'aperiodetonate', 'aperionate', 'megote', 'multimegote', 'aperimegote',
  'megoexpande', 'aperimegoexpande', 'megoaperionate', 'gigote', 'aperigigote', 'gigoaperionate', 'aperiatote', 'powiainate', 'expandainate', 'megodainate', 'powiairate', 'aperioguate', 'iterate'];
for (const b of [10, 3, 2]) {
  const inv = I.forBase(b), e = inv.veblen, X = M(b), vals = [];
  for (const op of OPS) for (const y of [2, 3, 5, 10, 11, 64, 1e6, 1e20]) { try { const v = X[op](y); if (v.isFinite() && !v.isNaN()) vals.push([b + ' ' + op + ' ' + y, v]); } catch (x) { /* MetaNum throws for some small bases */ } }
  vals.sort((p, q) => p[1].cmp(q[1]));
  let prev = null, prevL = '';
  for (const [label, v] of vals) {
    let r; try { r = inv.read(v, { ms: 300, budget: 150 }); } catch (x) { check('C reads ' + label, false, x.message); continue; }
    if (!r.ord) { check('C ' + label + ' is named', r.kind === 'level' && /ψ/.test(r.text), r.text); continue; }
    const back = e.g(r.ord).value;
    check('C reading of ' + label + ' is not above it', back.lte(v), r.text.slice(0, 60) + ' → ' + J(back) + ' > ' + J(v));
    if (!r.trunc) check('C complete reading of ' + label + ' is exact', back.cmp(v) === 0, r.text.slice(0, 60));
    if (prev) check('C ordinals keep the order ' + prevL + ' ≤ ' + label, V.cmp(prev, r.ord) <= 0, T(prev).slice(0, 50) + ' > ' + r.text.slice(0, 50));
    prev = r.ord; prevL = label;
  }
}

// ── D. above level ω^ω: markers are named, never mis-ordered against the region below ──
{
  const inv = I.forBase(10), X = M(10);
  for (const [n, v, want] of [['iterate(1e20)', X.iterate(1e20), /Ω\^ω|Ω\^\(ω/], ['aperixxate(5)', X.aperixxate(5), /Ω\^4·ω/], ['epsilonate(3)', X.epsilonate(3), /Ω\^2·ω/], ['epsilonate(10)', X.epsilonate(10), /Ω↑↑10/], ['epsilonate(9e15)', X.epsilonate(9e15), /Ω↑↑/]]) {
    const r = inv.read(v);
    check('D ' + n + ' is named by its level', r.kind === 'level' && want.test(r.text), r.text);
  }
  check('D Infinity is reported, not read', inv.read(X.epsilonate(1e16)).text === '∞');
  check('D fgh of 10↑↑↑5', inv.fgh(X.arrow(3)(5)) === 'f_4(5)', inv.fgh(X.arrow(3)(5)));
  check('D fgh of Graham', inv.fgh(M.GRAHAMS_NUMBER) === 'f_{ω+1}(65)', inv.fgh(M.GRAHAMS_NUMBER));
}
console.log('GATE | PASS=' + pass + ' FAIL=' + fail + ' => exit code ' + (fail ? 1 : 0));
process.exitCode = fail ? 1 : 0;
