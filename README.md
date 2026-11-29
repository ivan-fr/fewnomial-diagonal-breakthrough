# Breaking the Diagonal Fewnomial World Record: $B(5, 5) \ge 130$ and Strict Dominance Over El Hilany (2017)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24660620.svg)](https://doi.org/10.5281/zenodo.24660620)

**100% Pure Lean 4.36.0 Formalization** (**17 audited headline theorems**, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero tropical geometry) + **260-digit `mpmath` Independent Certification (170 roots across 6 systems, local-scale residual $< 10^{-260}$)** + **AMS LaTeX Paper**.

## Headline Result: Breaking El Hilany's 9-Year-Old Diagonal Record ($\alpha = \frac{1}{2}$)

For $n$ sparse real Laurent polynomials in $n$ variables supported on at most $n + k + 1$ monomials, let $B(n, k)$ denote the maximum number of distinct strictly positive nondegenerate ($\det J \neq 0$) real solutions, and let
$$\xi(\alpha) \;=\; \limsup_{n + k \to \infty,\; \frac{n}{n+k} \to \alpha} B(n, k)^{\frac{1}{n+k}}$$
denote the asymptotic exponential root-growth constant along ray $\alpha \in (0, 1)$.

Since El Hilany's (2017) celebrated tropical construction $B(2, 2) \ge 7$, the best known lower bound along the **diagonal** $n = k$ ($\alpha = \frac{1}{2}$) has been
$$B(2m, 2m) \;\ge\; 7^m \qquad\Longleftrightarrow\qquad B(n, n)^{1/n} \;\ge\; \sqrt{7} \approx 2.6457513, \qquad \xi\!\left(\tfrac{1}{2}\right) \;\ge\; 7^{1/4} \approx 1.6265766.$$

In this repository we break this diagonal bound unconditionally via two **completely elementary, zero-tropical** symmetric bivariate Laurent witnesses, formally verified from first principles in Lean 4:

1. **Witness 1 — Elementary Switchable $B(2, 2) \ge 7$ (`switchable_B22_7_3`):**
   $$F_1(x, y) = -\frac{103}{40} + x + y - \frac{21}{20}\bigl(x^{-6}y^2 + x^2y^{-6}\bigr) = 0, \qquad F_2(x, y) = (x - y) + \bigl(x^{-6}y^2 - x^2y^{-6}\bigr) = 0.$$
   Divided by $x$, this 5-monomial system with single-digit exponents has **7** nondegenerate positive roots ON (3 off-diagonal symmetric pairs + 1 diagonal root) and **3** nondegenerate positive roots OFF when the constant term $-\frac{103}{40}$ (monomial $x^{-1}$) is deleted. Applying the universal $d$-fold monomial-switching operator (`SwitchableSystem.lift`) immediately yields:
   - $d = 1 \implies \mathbf{B(3, 2) \ge 7 + 3 = 10}$ (`bound_B32_ge_10`, improving published SOTA `7` and companion `9`),
   - $d = 2 \implies \mathbf{B(3, 3) \ge 2 \cdot 7 + 3 = 17}$ (`bound_B33_ge_17`, improving published SOTA `14` and companion `15`),
   - Iterated $d = 1 \implies \mathbf{B(n, 2) \ge 3n + 1}$ for all $n \ge 2$ (`bound_Bn2_ge_3n_add_1`).

2. **Witness 2 — Elementary Symmetric $B(2, 3) \ge 13$ (`hasLaurent_B23_13`, `bound_B23_ge_13`):**
   $$F_1(x, y) = -\frac{872683}{400000} + x^{20} + y^{20} - \frac{5016667}{5000000}\bigl(x^{-87}y^{23} + x^{23}y^{-87}\bigr) - \frac{3449251}{2500000} x^{-40}y^{-40} = 0,$$
   $$F_2(x, y) = \bigl(x^{20} - y^{20}\bigr) + \bigl(x^{-87}y^{23} - x^{23}y^{-87}\bigr) = 0.$$
   Supported on 6 monomials ($k = 6 - 2 - 1 = 3$), this system has **13** distinct nondegenerate positive roots (6 off-diagonal symmetric pairs + 1 diagonal root).

3. **Disjoint Product Breakthrough (`bound_B55_ge_130`, `bound_B5r_5r_ge_130_pow`, `diagonal_base_gt_sqrt7`, `diagonal_xi_gt_el_hilany`):**
   Taking the disjoint product of `HasLaurentSystem 2 3 13` and `HasLaurentSystem 3 2 10` (sharing the constant monomial $1$) gives an explicit 5-variable, 11-monomial ($k = 5$) sparse polynomial system with **$13 \times 10 = 130$** distinct nondegenerate positive roots:
   $$\mathbf{B(5, 5) \;\ge\; 130}, \qquad \forall r \ge 1,\;\; \mathbf{B(5r, 5r) \;\ge\; 130^r}.$$
   Because $\mathbf{130^2 = 16\,900 > 16\,807 = 7^5}$ (`diagonal_integer_breakthrough`), this strictly surpasses El Hilany (2017) explicitly at $n = k = 10$ (`bound_B10_10_ge_16900`) and asymptotically on the diagonal:
   $$B(5r, 5r)^{\frac{1}{5r}} \;\ge\; 130^{1/5} \approx 2.6472117 \;>\; 2.6457513 \approx \sqrt{7},$$
   $$\xi\!\left(\tfrac{1}{2}\right) \;\ge\; 130^{1/10} \approx 1.6270254 \;>\; 1.6265766 \approx 7^{1/4}.$$

Combined with the off-diagonal dominance proved in the companion work [`fewnomial-monomial-switching`](https://github.com/ivan-fr/fewnomial-monomial-switching) across $(0, \frac{1}{2}) \cup (\frac{1}{2}, 1)$, this establishes **100% full-spectrum asymptotic dominance over the entire published SOTA envelope (Descartes, Bihan–Rojas–Sottile, El Hilany 2017, Bihan–Santos–Spaenlehauer 2018) for every $\alpha \in (0, 1)$, diagonal $\alpha = \frac{1}{2}$ included**.

## Summary of Machine-Checked Records

| System / Family | Lean 4 Theorem | Bound | Previous Published SOTA | 260-Digit Max Local Residual |
|---|---|---:|---:|---:|
| $B(2, 2)$ (ON/OFF switchable) | `switchable_B22_7_3`, `bound_B22_ge_7` | **7** (OFF: **3**) | 7 (El Hilany 2017, tropical) | $2.68 \times 10^{-262}$ |
| $B(3, 2)$ ($d = 1$ lift) | `bound_B32_ge_10` | **10** | 7 (BRS / EH) | $6.35 \times 10^{-262}$ |
| $B(3, 3)$ ($d = 2$ lift) | `bound_B33_ge_17` | **17** | 14 (El Hilany) | $2.66 \times 10^{-261}$ |
| $B(2, 3)$ (6-monomial symmetric) | `bound_B23_ge_13` | **13** | 11 (product / Gale) | $6.64 \times 10^{-262}$ |
| $B(4, 3)$ ($d = 1$ lift of $B(3,3)$) | `bound_B43_ge_27` | **27** | 21 | — |
| **$B(5, 5)$ (Headline 5D)** | `bound_B55_ge_130` | **130** | 98 ($7 \times 14$) | $5.00 \times 10^{-262}$ |
| $B(7, 7)$ ($130 \times 7$) | `bound_B77_ge_910` | **910** | 686 ($7^3 \times 2$) | — |
| $B(9, 9)$ ($130 \times 7^2$) | `bound_B99_ge_6370` | **6,370** | 4,802 ($7^4 \times 2$) | — |
| **$B(10, 10)$ (Explicit Crossover)** | `bound_B10_10_ge_16900` | **16,900** | 16,807 ($7^5$) | — |
| **Infinite Diagonal Family** | `bound_B5r_5r_ge_130_pow` | **$130^r$** ($\forall r \ge 1$) | $7^{5r/2}$ | — |

## Transparent Scope & Verification Boundary

- **Formal Proof Scope (Lower Bounds Only):** Every Lean 4 theorem (`AttainsFewnomialBound n k R`) formally proves the existence of **$\ge R$ distinct, strictly positive, simple ($\det J \neq 0$) real solutions** to a sparse polynomial system supported on $\le n + k + 1$ monomials; it does **not** prove global 0-dimensionality of the complex solution set or a sharp upper bound ($= R$).
- **Exactness:** Every analytic step (nonsingular 1D reduction $R_{13}(u) = S_{10}(u)/(u + u^{-1})$, exact odd-symmetric derivative factorization, 2D log-Jacobian chain-rule factorization, IVT + strict derivative monotonicity, exact rational power bounds, and uniform monomial shift clearing negative exponents) is proved in pure Lean 4.36.0 with zero `sorry`, zero `admit`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Independent Numerical Check:** [`scripts/verify_diagonal_records.py`](scripts/verify_diagonal_records.py) independently refines and certifies all 170 positive roots across all 6 explicit systems (including the 5D 11-monomial system with 130 roots) in 260-digit `mpmath`, measuring convergence by the strict local-scale residual $\|F(x)\| / (\|J(x)\|_F \|x\|) < 10^{-220}$ and relative Newton step $\|J(x)^{-1} F(x)\| / \|x\| < 10^{-220}$.

## Repository Structure

- `lean/DiagonalFewnomial/PrimalSystem.lean` — Core sparse polynomial & Laurent definitions, negative-exponent clearing (`toSparseSystem`), disjoint products (`HasLaurentSystem.mul`, `HasLaurentSystem.pow`), and `SwitchableSystem`.
- `lean/DiagonalFewnomial/RootPersistence.lean` — Local inverse-function / implicit-function root persistence for small perturbations.
- `lean/DiagonalFewnomial/SwitchLift.lean` — Universal $d$-fold monomial-switching theorem (`SwitchableSystem.lift`).
- `lean/DiagonalFewnomial/SymmetricReduction.lean` — Reusable 2D log-Jacobian curve factorization (`det_ne_zero_of_curve_deriv`), diagonal factorization (`det_ne_zero_of_sym_diag`), 1D IVT + strict derivative certification, and exact rational-power bounds.
- `lean/DiagonalFewnomial/WitnessB22.lean` — Elementary proof of `switchable_B22_7_3`, `bound_B22_ge_7`, `bound_B32_ge_10`, and `bound_B33_ge_17`.
- `lean/DiagonalFewnomial/WitnessB23.lean` — Elementary proof of `hasLaurent_B23_13` and `bound_B23_ge_13`.
- `lean/DiagonalFewnomial/DiagonalRecord.lean` — Headline theorems `bound_B55_ge_130`, `bound_B5r_5r_ge_130_pow`, `bound_B10_10_ge_16900`, `diagonal_base_gt_sqrt7`, `diagonal_xi_gt_el_hilany`, and corollaries.
- `lean/DiagonalFewnomial/Audit.lean` — Axiom audit printing `#print axioms` for all 17 headline declarations.
- `scripts/verify_diagonal_records.py` — Independent 260-digit `mpmath` certification script (170 roots across 6 systems).
- `paper/diagonal_fewnomial_breakthrough.tex` / `.pdf` — Complete AMS LaTeX paper.

## Quick Verification

```bash
# 1. Build pure Lean 4 library & audit all 17 headline theorems
cd lean
lake build DiagonalFewnomial
lake env lean DiagonalFewnomial/Audit.lean

# 2. Run independent 260-digit mpmath verifier (all 170 roots across 6 systems)
cd ..
python3 scripts/verify_diagonal_records.py
```
