# Elementary Symmetric Fewnomial Systems: $B(2, 3) \ge 13$, Maximum Growth $\xi(2/5) \ge 13^{1/5}$, and Diagonal Improvement $B(5, 5) \ge 130$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24660620.svg)](https://doi.org/10.5281/zenodo.24660620)

**Pure Lean 4.36.0 Formalization** (**19 audited declarations**, zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, zero tropical geometry) + **260-digit `mpmath` Independent Certification (170 roots across 6 systems, local-scale residual $< 10^{-260}$)** + **Four-Source Published DP Audit** + **AMS LaTeX Paper**.

## Main Results

For $n$ sparse real Laurent polynomials in $n$ variables supported on at most $n + k + 1$ monomials, let $B(n, k)$ denote the maximum number of distinct strictly positive nondegenerate ($\det J \neq 0$) real solutions, and let
$$\xi(\alpha) \;=\; \limsup_{n + k \to \infty,\; \frac{n}{n+k} \to \alpha} B(n, k)^{\frac{1}{n+k}}$$
denote the asymptotic exponential root-growth constant along ray $\alpha \in (0, 1)$.

Prior to this work, the largest established value of $\xi(\alpha)$ across all aspect ratios $\alpha \in (0, 1)$ was $7^{1/4} \approx 1.6265766$, attained on the diagonal $\alpha = \frac{1}{2}$ via products of El Hilany's (2017) tropical construction $B(2, 2) \ge 7$.

We construct and formally certify two **completely elementary, zero-tropical** symmetric bivariate Laurent witnesses:

### 1. New Global Maximum of $\xi(\alpha)$ Off the Diagonal: $B(2, 3) \ge 13$ (`hasLaurent_B23_13`, `bound_B2r_3r_ge_13_pow`, `global_max_xi_gt_el_hilany`)

The 6-monomial ($k = 3$) bivariate Laurent system
$$F_1(x, y) = -\frac{872683}{400000} + x^{20} + y^{20} - \frac{5016667}{5000000}\bigl(x^{-87}y^{23} + x^{23}y^{-87}\bigr) - \frac{3449251}{2500000} x^{-40}y^{-40} = 0,$$
$$F_2(x, y) = \bigl(x^{20} - y^{20}\bigr) + \bigl(x^{-87}y^{23} - x^{23}y^{-87}\bigr) = 0$$
has **$13$ distinct nondegenerate positive roots** ($6$ symmetric off-diagonal pairs plus $1$ diagonal root), improving the four-source published DP benchmark $C_{\mathrm{DP}}(2, 3) = 7$ by $+85.7\%$.
Taking $r$-fold disjoint products yields $B(2r, 3r) \ge 13^r$ for all $r \ge 1$, establishing a new largest known exponential root-growth constant—**off the diagonal**, at $\alpha = \frac{2}{5}$:
$$\xi\!\left(\tfrac{2}{5}\right) \;\ge\; 13^{1/5} \approx \mathbf{1.6702777} \;>\; 1.6265766 \approx 7^{1/4} \qquad (+2.69\%, \;\; 13^4 = 28\,561 > 16\,807 = 7^5).$$

### 2. Elementary Small-Exponent Switchable Witness for $B(2, 2) \ge 7$ (`switchable_B22_7_3`)

The 5-monomial bivariate Laurent system with single-digit exponents and 2-digit rational coefficients
$$F_1(x, y) = -\frac{103}{40} + x + y - \frac{21}{20}\bigl(x^{-6}y^2 + x^2y^{-6}\bigr) = 0, \qquad F_2(x, y) = (x - y) + \bigl(x^{-6}y^2 - x^2y^{-6}\bigr) = 0$$
(divided by $x$) has **$7$** nondegenerate positive roots ON ($3$ symmetric pairs + $1$ diagonal root) and **$3$** nondegenerate positive roots OFF when the constant term $-\frac{103}{40}$ (monomial $x^{-1}$) is deleted.
This provides an elementary, zero-tropical proof of $B(2, 2) \ge 7$ (`bound_B22_ge_7`), and applying universal $d$-fold monomial switching (`SwitchableSystem.lift`) yields:
- $d = 1 \implies \mathbf{B(3, 2) \ge 10}$ (`bound_B32_ge_10`, vs. $C_{\mathrm{DP}}(3, 2) = 7$ and companion `9`),
- $d = 2 \implies \mathbf{B(3, 3) \ge 17}$ (`bound_B33_ge_17`, vs. $C_{\mathrm{DP}}(3, 3) = 14$ and companion `15`),
- Iterated $d = 1 \implies \mathbf{B(n, 2) \ge 3n + 1}$ for all $n \ge 2$ (`bound_Bn2_ge_3n_add_1`),
- Iterated lifts of $B(3, 3) \ge 17 \implies \mathbf{B(4, 3) \ge 27}$ (`bound_B43_ge_27`) and $\mathbf{B(4, 4) \ge 44}$ (`bound_B44_ge_44`).

### 3. Strict Diagonal Improvement: $B(5, 5) \ge 130$ and $B(10, 10) \ge 16\,900 > 7^5$ (`bound_B55_ge_130`, `bound_B5r_5r_ge_130_pow`, `diagonal_base_gt_sqrt7`, `diagonal_xi_gt_el_hilany`)

Taking the disjoint product of `HasLaurentSystem 2 3 13` and `HasLaurentSystem 3 2 10` (sharing the constant monomial $1$) gives an explicit 5-variable, 11-monomial ($k = 5$) sparse polynomial system with **$13 \times 10 = 130$** distinct nondegenerate positive roots:
$$B(5, 5) \;\ge\; 130, \qquad \forall r \ge 1,\;\; B(5r, 5r) \;\ge\; 130^r.$$
Because $130^2 = 16\,900 > 16\,807 = 7^5$ (`diagonal_integer_breakthrough`), this gives an explicit diagonal crossover at $n = k = 10$ (`bound_B10_10_ge_16900`) and strictly improves the asymptotic diagonal base over $\sqrt{7}$:
$$B(5r, 5r)^{\frac{1}{5r}} \;\ge\; 130^{1/5} \approx 2.6472117 \;>\; 2.6457513 \approx \sqrt{7} \quad (+0.055\%),$$
$$\xi\!\left(\tfrac{1}{2}\right) \;\ge\; 130^{1/10} \approx 1.6270254 \;>\; 1.6265766 \approx 7^{1/4} \quad (+0.028\%).$$
Combined with the off-diagonal bounds of the companion work [`fewnomial-monomial-switching`](https://github.com/ivan-fr/fewnomial-monomial-switching) on $(0, \frac{1}{2}) \cup (\frac{1}{2}, 1)$, this strictly improves the four-source published asymptotic envelope `{Descartes, BRS, El Hilany 2017, BSS 2018}` at every $\alpha \in (0, 1)$.

## Summary of Machine-Checked Bounds

Benchmark column $C_{\mathrm{DP}}(n, k)$ is the exact dynamic-programming maximum over all products of `{Descartes B(1,d)=d+1, BRS B(d,1)=d+1, El Hilany 2017 B(2,2)>=7, BSS 2018 Thm. B}`, computed and asserted inside [`scripts/verify_diagonal_records.py`](scripts/verify_diagonal_records.py).

| System / Family | Lean 4 Theorem | Bound | $C_{\mathrm{DP}}(n, k)$ | 260-Digit Max Local Residual |
|---|---|---:|---:|---:|
| **$B(2, 3)$ (6-monomial symmetric)** | `bound_B23_ge_13` | **13** | 7 | $6.64 \times 10^{-262}$ |
| **$\alpha = 2/5$ family ($B(2r, 3r)$)** | `bound_B2r_3r_ge_13_pow` | **$13^r$** ($\xi \ge 1.6703$) | $7^{5r/4}$ ($\xi \le 1.6266$) | — |
| $B(2, 2)$ (ON/OFF switchable) | `switchable_B22_7_3`, `bound_B22_ge_7` | **7** (OFF: **3**) | 7 | $2.68 \times 10^{-262}$ |
| $B(3, 2)$ ($d = 1$ lift) | `bound_B32_ge_10` | **10** | 7 | $6.35 \times 10^{-262}$ |
| $B(3, 3)$ ($d = 2$ lift) | `bound_B33_ge_17` | **17** | 14 | $2.66 \times 10^{-261}$ |
| $B(4, 3)$ ($d = 1$ lift of $B(3,3)$) | `bound_B43_ge_27` | **27** | 21 | — |
| $B(5, 5)$ (disjoint product $13 \times 10$) | `bound_B55_ge_130` | **130** | 98 | $5.00 \times 10^{-262}$ |
| $B(7, 7)$ ($130 \times 7$) | `bound_B77_ge_910` | **910** | 686 | — |
| $B(9, 9)$ ($130 \times 7^2$) | `bound_B99_ge_6370` | **6,370** | 4,802 | — |
| $B(10, 10)$ (explicit diagonal crossover) | `bound_B10_10_ge_16900` | **16,900** | 16,807 ($7^5$) | — |
| Diagonal family $B(5r, 5r)$ | `bound_B5r_5r_ge_130_pow` | **$130^r$** ($\forall r \ge 1$) | $7^{5r/2}$ | — |

## Transparent Scope & Caveats

- **Formal Proof Scope (Lower Bounds Only):** Every Lean 4 theorem (`AttainsFewnomialBound n k R`) formally proves the existence of **$\ge R$ distinct, strictly positive, simple ($\det J \neq 0$) real solutions** to a sparse polynomial system supported on $\le n + k + 1$ monomials; it does **not** prove global 0-dimensionality of the complex solution set or a sharp upper bound ($= R$).
- **Small Even Diagonals:** On small even diagonal dimensions $n = k \in \{2, 4, 6, 8\}$, products of $B(2, 2) \ge 7$ (`7, 49, 343, 2401`) remain ahead of or tied with $B(5, 5) \ge 130$; the first explicit even-diagonal crossover occurs at $n = k = 10$ (`16,900 > 16,807`). On odd diagonals, $B(3, 3) \ge 17$, $B(5, 5) \ge 130$, $B(7, 7) \ge 910$, and $B(9, 9) \ge 6\,370$ improve on $C_{\mathrm{DP}}$ immediately.
- **Conditioning of Witness 2:** All 13 roots of Witness 2 are formally certified nondegenerate in Lean 4 and refined to local-scale residual $< 10^{-261}$ in 260-digit `mpmath`; the smallest normalized log-Jacobian determinant is on the order of $10^{-6}$ (ordinary normalized Jacobian determinant $\sim 3 \times 10^{-8}$), so high-precision arithmetic is required for numerical root verification.
- **Post-2018 Literature Caveat:** Our automated benchmark covers strictly the four published families `{Descartes, Bihan–Rojas–Sottile, El Hilany 2017, Bihan–Santos–Spaenlehauer (SIAGA 2018, Thms. B & D)}`. Our literature search for 2019–2026 found no published improvement over $7^{1/4}$ or $C_{\mathrm{DP}}(2, 3) = 7$.
- **Companion Paper Note:** The companion preprint [`fewnomial-monomial-switching`](https://github.com/ivan-fr/fewnomial-monomial-switching) tabulated $B(3, 2) \ge 9$ and $B(3, 3) \ge 15$ prior to the elementary witnesses proved here, which raise these to $10$ and $17$ and introduce the stronger off-diagonal atom $B(2, 3) \ge 13$.

## Quick Verification

```bash
# 1. Build pure Lean 4 library & audit all 19 headline theorems
cd lean
lake build DiagonalFewnomial
lake env lean DiagonalFewnomial/Audit.lean

# 2. Run independent 260-digit mpmath verifier (170 roots across 6 systems) + 4-source DP audit
cd ..
python3 scripts/verify_diagonal_records.py
```
