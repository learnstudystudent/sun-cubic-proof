"""Combine the compact certificate with the full integer theorem into one file.
Only Mathlib imports remain. All local declarations are included verbatim.
"""
from pathlib import Path
from hashlib import sha256
root = Path(__file__).resolve().parent
src = root/'compact_lean'
modules = ["SunCore","SunBinom","SunEndpoint","SunSum","SunEdge","CompactCore",
  "CompactHom","CompactL","CompactM","CompactA","CompactB","CompactC","CompactAlt",
  "SunPositive","Sun","SunInteger"]
text = []
comments = {
 "SunCore":"01. Positive normalization, cubic correction, central and symmetric terms.",
 "SunBinom":"02. Binomial identities, two convolution summands and the telescoping step.",
 "SunEndpoint":"03. Exact change of the convolution endpoints, including the leading coefficient.",
 "SunSum":"04. Actual polynomial coefficients and reflection of an integer interval.",
 "SunEdge":"05. Truncation certificate, a polynomial in two nonnegative variables.",
 "CompactCore":"06. Remove the central square and divide out four times d squared.",
 "CompactHom":"07. Split the residual polynomial into five homogeneous parts.",
 "CompactL":"08. Positive table for the constant contribution in the new basis.",
 "CompactM":"09. Nonnegative table multiplied by twice d minus one.",
 "CompactA":"10. Three bivariate tables encoding the two completed squares.",
 "CompactB":"11. Remaining middle coefficient.",
 "CompactC":"12. Remaining leading coefficient.",
 "CompactAlt":"13. Recombine the seven tables. Any positive half-integer d is allowed.",
 "SunPositive":"14. Apply signs at integer indices and at a truncated endpoint.",
 "Sun":"15. Sum the identities and cover every coefficient of the rational polynomial.",
 "SunInteger":"16. The final statement in the integer polynomial ring."}
for m in modules:
    data=(src/(m+'.lean')).read_text(encoding='utf-8')
    local=[s[7:] for s in data.splitlines() if s.startswith("import ") and not s.startswith("import Mathlib.")]
    if not all(j in modules[:modules.index(m)] for j in local): raise ValueError(m)
    if m=='SunCore':
        text.append('\n'.join(s for s in data.splitlines() if s.startswith('import Mathlib.')))
        text.append('''/-!
# Strict coefficient positivity for cubic rising-binomial polynomials

Zhi-Wei Sun, A family of polynomials and related congruences and series,
Conjecture 1.1(i), second assertion restricted to exponent 3.
https://arxiv.org/html/2505.02767v4

Lean v4.36.0 and Mathlib v4.36.0.
Main statements at the end: SunCubic.sun_cubic, SunCubic.sun_cubic_strict
and SunCubic.sun_cubic_zero, all over Polynomial ℤ.
The certificate tables are polynomial expressions. Each identity is proved by
ring normalization and each sign is proved symbolically, without data files.
-/''')
    text.append('/-! ## '+comments[m]+' -/')
    text.append('\n'.join(s for s in data.splitlines() if not s.startswith("import ")).strip())
text.append('''/-- The same strict statement with the rising-binomial sum written out. -/
theorem sun_cubic_explicit (n j : ℕ) (hn : 0 < n) :
    let P : ℕ → Polynomial ℤ :=
      fun r => ∑ k ∈ Finset.range (r+1),
        Polynomial.C ((Nat.choose (r+k) k : ℤ)^3) * Polynomial.X^k
    0 < (P (n-1)*P (n+1) - P n^2).coeff j ↔ 1 ≤ j ∧ j ≤ 2*n :=
  SunCubic.sun_cubic_strict n j hn

#print axioms sun_cubic_explicit''')
result=root/'SunCubic.lean'
result.write_bytes(('\n\n'.join(text)+'\n').encode('utf-8'))
print(result.name, result.stat().st_size,sha256(result.read_bytes()).hexdigest())
