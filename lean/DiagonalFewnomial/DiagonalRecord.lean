import DiagonalFewnomial.WitnessB22
import DiagonalFewnomial.WitnessB23

namespace DiagonalFewnomial

/-! # Elementary Symmetric Fewnomial Records: `ξ(2/5) ≥ 13^(1/5)` and `B(5, 5) ≥ 130`

Combining our two 100% pure Lean 4 elementary witnesses:
1. `hasLaurent_B23_13 : HasLaurentSystem 2 3 13` (a 6-monomial symmetric bivariate system), and
2. `switchable_B32_10_3 : SwitchableSystem 3 2 10 3` (obtained by applying the universal
   `d = 1` monomial-switching lift to the small-exponent switchable witness
   `switchable_B22_7_3 : SwitchableSystem 2 2 7 3`),

yields two main asymptotic consequences:
- **New global maximum of `ξ(α)` off the diagonal (`α = 2/5`):**
  `B(2r, 3r) ≥ 13^r` (`∀ r ≥ 1`), giving `ξ(2/5) ≥ 13^(1/5) ≈ 1.67028 > 1.62658 ≈ 7^(1/4)`
  (`+2.69%`, since `13^4 = 28,561 > 16,807 = 7^5`).
- **Strict diagonal improvement (`α = 1/2`):**
  taking the disjoint product `HasLaurentSystem.mul` gives an explicit 5-variable, 11-monomial
  (`k = 5`) polynomial system with `13 × 10 = 130` distinct nondegenerate positive roots:
  `B(5, 5) ≥ 130`, `B(5r, 5r) ≥ 130^r` (`∀ r ≥ 1`), with explicit crossover
  `B(10, 10) ≥ 16,900 > 16,807 = 7^5` and `130^(1/5) ≈ 2.64721 > 2.64575 ≈ √7`.
-/

/-! ## Section 1: Global Maximum Growth Constant `ξ(2/5) ≥ 13^(1/5)` -/

/-- **Infinite Off-Diagonal Family (`α = 2/5`):** for every `r ≥ 1`, `B(2r, 3r) ≥ 13^r`. -/
theorem bound_B2r_3r_ge_13_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (2 * r) (3 * r) (13 ^ r) := by
  have h := (hasLaurent_B23_13.pow r hr).toSparseSystem
  simpa [Nat.mul_comm] using h

/-- The asymptotic growth constant `ξ(2/5) ≥ 13^(1/5) ≈ 1.67028` strictly exceeds the previous
    global maximum `7^(1/4) ≈ 1.62658` (since `7^5 = 16,807 < 28,561 = 13^4`). -/
theorem global_max_xi_gt_el_hilany :
    (7 : ℝ) ^ ((1 : ℝ) / 4) < (13 : ℝ) ^ ((1 : ℝ) / 5) := by
  have hpos2 : (0 : ℝ) ≤ (13 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg (by norm_num) _
  have hpow : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ (20 : ℕ) < ((13 : ℝ) ^ ((1 : ℝ) / 5)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have hle : ((13 : ℝ) ^ ((1 : ℝ) / 5)) ^ (20 : ℕ) ≤ ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ (20 : ℕ) :=
    pow_le_pow_left₀ hpos2 hge 20
  linarith

/-! ## Section 2: Diagonal Improvement `B(5, 5) ≥ 130` & Infinite Family -/

/-- Disjoint product of `HasLaurentSystem 2 3 13` and `HasLaurentSystem 3 2 10`:
    an explicit 5-variable, 11-monomial (`k = 5`) Laurent system with `130` nondegenerate
    positive roots. -/
theorem hasLaurent_B55_130 : HasLaurentSystem 5 5 130 := by
  simpa using hasLaurent_B23_13.mul switchable_B32_10_3.toHasLaurentSystem

/-- **Headline Finite Diagonal Record:** `B(5, 5) ≥ 130`
    (improving the previous best `7 × 14 = 98` by `32.7%`). -/
theorem bound_B55_ge_130 : AttainsFewnomialBound 5 5 130 :=
  hasLaurent_B55_130.toSparseSystem

/-- **Headline Infinite Diagonal Family:** for every `r ≥ 1`,
    `B(5r, 5r) ≥ 130^r`. -/
theorem bound_B5r_5r_ge_130_pow (r : ℕ) (hr : 1 ≤ r) :
    AttainsFewnomialBound (5 * r) (5 * r) (130 ^ r) := by
  have h := (hasLaurent_B55_130.pow r hr).toSparseSystem
  simpa [Nat.mul_comm] using h

/-- Explicit finite crossover at `n = k = 10`: `B(10, 10) ≥ 16,900 > 16,807 = 7⁵`,
    strictly surpassing the 5-fold disjoint product of El Hilany's `B(2, 2) ≥ 7` system. -/
theorem bound_B10_10_ge_16900 : AttainsFewnomialBound 10 10 16900 := by
  simpa using bound_B5r_5r_ge_130_pow 2 (by omega)

/-! ## Section 2: Strict Asymptotic Dominance Over El Hilany (2017) on the Diagonal -/

/-- Exact integer comparison certifying the diagonal breakthrough: `7⁵ = 16,807 < 16,900 = 130²`. -/
theorem diagonal_integer_breakthrough : (7 : ℕ) ^ 5 < 130 ^ 2 := by
  norm_num

/-- The diagonal root-growth base `130^(1/5)` strictly exceeds El Hilany's `√7`. -/
theorem diagonal_base_gt_sqrt7 : Real.sqrt 7 < (130 : ℝ) ^ ((1 : ℝ) / 5) := by
  rw [Real.sqrt_eq_rpow]
  have hpos1 : (0 : ℝ) ≤ (7 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  have hpos2 : (0 : ℝ) ≤ (130 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg (by norm_num) _
  have hpow : ((7 : ℝ) ^ ((1 : ℝ) / 2)) ^ (10 : ℕ) < ((130 : ℝ) ^ ((1 : ℝ) / 5)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have hle : ((130 : ℝ) ^ ((1 : ℝ) / 5)) ^ (10 : ℕ) ≤ ((7 : ℝ) ^ ((1 : ℝ) / 2)) ^ (10 : ℕ) :=
    pow_le_pow_left₀ hpos2 hge 10
  linarith

/-- The asymptotic per-(n+k) diagonal growth constant `ξ(1/2) ≥ 130^(1/10)` strictly exceeds
    El Hilany's (2017) `7^(1/4)`. -/
theorem diagonal_xi_gt_el_hilany :
    (7 : ℝ) ^ ((1 : ℝ) / 4) < (130 : ℝ) ^ ((1 : ℝ) / 10) := by
  have hpos2 : (0 : ℝ) ≤ (130 : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg (by norm_num) _
  have hpow : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ (20 : ℕ) < ((130 : ℝ) ^ ((1 : ℝ) / 10)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have hle : ((130 : ℝ) ^ ((1 : ℝ) / 10)) ^ (20 : ℕ) ≤ ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ (20 : ℕ) :=
    pow_le_pow_left₀ hpos2 hge 20
  linarith

/-! ## Section 3: Additional Machine-Checked Finite & Infinite Records -/

/-- `B(7, 7) ≥ 130 × 7 = 910` (beating the previous `7³ × 2 = 686`). -/
theorem bound_B77_ge_910 : AttainsFewnomialBound 7 7 910 := by
  have h := hasLaurent_B55_130.mul switchable_B22_7_3.toHasLaurentSystem
  simpa using h.toSparseSystem

/-- `B(9, 9) ≥ 130 × 7² = 6,370` (beating the previous `7⁴ × 2 = 4,802`). -/
theorem bound_B99_ge_6370 : AttainsFewnomialBound 9 9 6370 := by
  have h49 : HasLaurentSystem 4 4 49 := by
    simpa using switchable_B22_7_3.toHasLaurentSystem.pow 2 (by omega)
  have h := hasLaurent_B55_130.mul h49
  simpa using h.toSparseSystem

/-- Iterating the `d = 1` monomial-switching lift on `switchable_B22_7_3` proves
    `SwitchableSystem n 2 (3n + 1) 3` for every `n ≥ 2`. -/
theorem switchable_Bn2_3n_add_1 : ∀ n : ℕ, 2 ≤ n → SwitchableSystem n 2 (3 * n + 1) 3 := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; simpa using switchable_B22_7_3
    · have hm2 : 2 ≤ m := by omega
      have hlift := (ih hm2).lift 1 (by omega)
      have hR : 3 * m + 1 + 3 = 3 * (m + 1) + 1 := by omega
      simpa [hR] using hlift

/-- Improved codimension-2 lower bound for every dimension `n ≥ 2`: `B(n, 2) ≥ 3n + 1`. -/
theorem bound_Bn2_ge_3n_add_1 (n : ℕ) (hn : 2 ≤ n) :
    AttainsFewnomialBound n 2 (3 * n + 1) :=
  (switchable_Bn2_3n_add_1 n hn).toSparseSystem

/-- `B(4, 3) ≥ 27` via `d = 1` lift of `switchable_B33_17_10`. -/
theorem bound_B43_ge_27 : AttainsFewnomialBound 4 3 27 := by
  have h := switchable_B33_17_10.lift 1 (by omega)
  simpa using h.toSparseSystem

/-- `B(4, 4) ≥ 44` via `d = 2` lift of `switchable_B33_17_10`. -/
theorem bound_B44_ge_44 : AttainsFewnomialBound 4 4 44 := by
  have h := switchable_B33_17_10.lift 2 (by omega)
  simpa using h.toSparseSystem

end DiagonalFewnomial
