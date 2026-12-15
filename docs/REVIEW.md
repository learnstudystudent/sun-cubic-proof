# Confidential reviewer guide

**Strict coefficientwise log-convexity for cubic rising-binomial polynomials**

[Manuscript](../manuscript/sun-cubic.pdf) · [LaTeX](../manuscript/sun-cubic.tex) · [Statement](../proof/Statement.lean) · [Final theorem](../proof/Results.lean) · [Sources](SOURCES.md)

## Claims and dependencies

Theorem 1 concerns exactly the polynomials with coefficients $\binom{n+k}{k}^3$ truncated at $k=n$. For $n\ge1$ the coefficients of $R_{n-1}R_{n+1}-R_n^2$ are strictly positive in degrees $1,\ldots,2n$ and zero elsewhere. Proposition 6 proves a uniform negative coefficient in degree two for every integer exponent $m\ge4$ and every $n\ge23$. Together they give an upper endpoint of 3 for the admissible integer exponents. The exponent two and the separate array $\binom{n}{k}^3$ are outside the conclusions.

1. Check the interval endpoints in (2), the shift in (10) and the sign in (14). The telescoping correction is added to the weighted summand. It contributes with the opposite sign when summed in (18).
2. For $n\le j<2n$, put $x=j-n$. The interior begins at $x+1$ and ends at $n-1$. The two residual terms of the square have the same value. Oddness makes $H_{x+1}=-H_n$. For $x=0$ the extra term vanishes. For $x=n-1$ the interior is empty and the boundary must be strictly positive by itself.
3. Proposition 4 verifies (16), (17) and (25). The integer decoder in Appendix B is self-contained. The sign of a coefficient is recoverable because every absolute value is below $2^{79}$ while the signed digit interval extends to $2^{95}$. The direct Lean proof independently normalizes the polynomial identities. Appendix A replaces the first two checks with a bivariate decomposition plus two squares.
4. For Proposition 6, $U_m$ is the coefficient in question multiplied by $2^m$. Check $a+b=2c+2$ before applying the simultaneous induction. The Lean proof expands the initial polynomials at $x=24+t$ with $t\ge0$. The paper divides by the leading powers of $x$ to see the same signs.
5. Section 6 explains the choice of correction. Corollary 5 uses the coefficient theorem, a binomial mode estimate and the arithmetic means of the logarithms of the ratios. These are mathematical arguments outside the formalization.

## Short checks

From the extracted directory, using Python 3.10 or later with assertions enabled, run

```console
python -B scripts/package.py --verify
python -B scripts/check.py
python -B scripts/check.py --regenerate
```

The first command validates the supplied manifest. The second uses integer arithmetic and compares the signed-digit and sparse outputs against all 1,005 nonzero CSV entries, checks the identities in Appendix A and the factorizations in Appendix C, and runs finite regression tests. The third regenerates tables and source expressions in a fresh directory. It leaves the supplied files unchanged. The optional independent symbolic pass requires SymPy.

```console
python -m pip install -r proof/requirements-optional.txt
python -B scripts/check.py --regenerate --sympy
```

The final line is `PASS: all requested Python checks.` A hash comparison of recorded proof sources does not recheck a proof.

## Formal verification from source

The root project under `proof/` pins Lean and Mathlib to v4.36.0. See [dependency revisions](dependencies.json). Configure [Lean and Lake](https://leanprover-community.github.io/install/project.html) first. The initial setup uses the network for public dependencies. In a matching preconfigured environment with `lean`, `leanchecker` and `LEAN_PATH` already set, the last command can be run directly as `python -B recheck.py`.

```console
cd proof
lake update
lake exe cache get Mathlib.Data.Nat.Choose.Basic Mathlib.Algebra.BigOperators.Intervals Mathlib.Algebra.Polynomial.Coeff Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.LinearCombination Mathlib.Data.Rat.Cast.Order Mathlib.Algebra.Order.BigOperators.Group.Finset
lake env python -B recheck.py
```

The source verifier rebuilds five modules in a fresh local directory and replays them. It rejects unexpected axioms, proof placeholders and warnings. Read the printed definitions and types in [the log](../records/lean-replay.txt) in addition to checking exit codes.

| Source | Role |
| --- | --- |
| `Statement.lean` | Defines `Paper.Statement` using an inclusive upper bound and the complementary binomial index. Imports only Mathlib. |
| `SunCubic.lean` | Standalone proof with Appendix A. The final `sun_cubic_explicit` displays the sum in full. |
| `Bridge.lean` | Proves equality of the row definitions and derives `Paper.main`. |
| `Sharpness.lean` | Starts at a variable exponent and proves `Sharpness.above_cubic` at the level of polynomial coefficients. |
| `Results.lean` | Combines these proofs in `Paper.greatest` using the same family for all exponents. |

The three named integer conclusions are `SunCubic.sun_cubic`, `SunCubic.sun_cubic_strict` and `SunCubic.sun_cubic_zero`. The only foundational axioms reported for the seven targets are `propext`, `Classical.choice` and `Quot.sound`. All generated algebraic expressions are embedded directly in the Lean sources. Lean checks their identities without reading the CSVs or calling Python. The direct and compact developments share the convolution, summation and endpoint arguments. Run them serially from `proof/` in separate processes.

```console
lake env python -B compact_lean/rebuild.py --replay
lake env python -B direct_lean/rebuild.py --replay
```

The 16-module version has a smaller memory footprint. The 10-module direct proof normalizes a particularly large identity in `SunFar.lean`. Reference logs are [compact](../records/compact-replay.txt) and [direct](../records/direct-replay.txt).

## Export and additional checkers

The full archive includes `artifacts/Sun_cubic_export.zip`. The lightweight package omits it. From `proof/`, the full version can run

```console
lake env python -B ../scripts/check_terms.py
```

Either package can create a new export in a previously unused location and check it.

```console
lake env python -B recheck.py --export ../fresh.ndjson
lake env python -B ../scripts/check_terms.py --file ../fresh.ndjson
```

The verifier checks seven target names and three axiom declarations. It also checks the exact uncompressed SHA-256 for the packaged copy. A new export supplied via `--file` need not be byte-identical. Use `--audit-only` for a quick inventory without proof checking. The full command requires `leanchecker`, `leanchecker-paranoid`, `con-ron`, `con-leche`, `nanoda_bin` and `lean4lean`. These programs share the same export and some share code. Their handling of generated declarations can produce different declaration totals. See [all six results](../records/export-replay.txt). None of the third-party executables is bundled here.

The English source compiles with Tectonic or a standard LaTeX installation. Bibliographic entries are embedded in the source. The companion in Chinese uses Typst and reads the adjacent `short_check.py`. The anonymous archive omits Git history. Please observe the [confidentiality notice](../NOTICE.md).
