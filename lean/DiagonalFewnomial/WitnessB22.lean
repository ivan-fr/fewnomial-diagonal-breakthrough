import DiagonalFewnomial.SymmetricReduction
import DiagonalFewnomial.SwitchLift
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped BigOperators

namespace DiagonalFewnomial

/-! # Elementary Switchable Witness for `B(2, 2) ≥ 7`: `SwitchableSystem 2 2 7 3`

We construct an explicit 2-variable, 5-monomial Laurent system with single-digit exponents
and 2-digit rational coefficients:
```
  p₁(x, y) = 1 + x⁻¹ y - (21/20)(x⁻⁷ y² + x y⁻⁶) - (103/40) x⁻¹ = 0
  p₂(x, y) = 1 - x⁻¹ y + (x⁻⁷ y² - x y⁻⁶) = 0
```
After multiplying by `x > 0`, this is the symmetric-antisymmetric system
```
  F₁(x, y) = -(103/40) + x + y - (21/20)(x⁻⁶ y² + x² y⁻⁶) = 0
  F₂(x, y) = (x - y) + (x⁻⁶ y² - x² y⁻⁶) = 0
```
with distinguished non-constant switchable monomial `w_* = (-1, 0)` (corresponding to `x⁻¹` in `p₁`).

- **ON state (`w_*` present):** `7` distinct nondegenerate positive roots
  (3 symmetric off-diagonal pairs `(w(t_k) t_k, w(t_k) / t_k)` and `(w(t_k) / t_k, w(t_k) t_k)`
  for `t₁ ∈ (259/200, 162/125)`, `t₂ ∈ (927/500, 371/200)`, `t₃ ∈ (111/40, 347/125)`,
  plus 1 diagonal root `(w_d, w_d)` with `w_d ∈ (149/100, 3/2)`).
- **OFF state (`w_*` erased, i.e. constant term `c₀ = 0`):** `3` distinct nondegenerate positive roots
  (1 symmetric off-diagonal pair for `t_off ∈ (63/10, 13/2)` plus the exact diagonal root
  `w_off = (21/20)^(1/5)`).

Applying `SwitchableSystem.lift` yields immediately:
- `bound_B22_ge_7 : AttainsFewnomialBound 2 2 7`
- `bound_B32_ge_10 : AttainsFewnomialBound 3 2 10` (`d = 1`)
- `bound_B33_ge_17 : AttainsFewnomialBound 3 3 17` (`d = 2`)
-/

namespace WitnessB22

/-! ## Section 1: Explicit 5-Monomial Laurent System -/

def e0 : Fin 2 → ℤ := ![0, 0]
def e1 : Fin 2 → ℤ := ![-1, 1]
def e2 : Fin 2 → ℤ := ![-7, 2]
def e3 : Fin 2 → ℤ := ![1, -6]
def eStar : Fin 2 → ℤ := ![-1, 0]

lemma e0_eq_zero : e0 = (0 : Fin 2 → ℤ) := by
  funext i; fin_cases i <;> rfl

lemma e_ne_01 : e0 ≠ e1 := fun h => by have := congrFun h 0; norm_num [e0, e1] at this
lemma e_ne_02 : e0 ≠ e2 := fun h => by have := congrFun h 0; norm_num [e0, e2] at this
lemma e_ne_03 : e0 ≠ e3 := fun h => by have := congrFun h 0; norm_num [e0, e3] at this
lemma e_ne_0s : e0 ≠ eStar := fun h => by have := congrFun h 0; norm_num [e0, eStar] at this
lemma e_ne_12 : e1 ≠ e2 := fun h => by have := congrFun h 0; norm_num [e1, e2] at this
lemma e_ne_13 : e1 ≠ e3 := fun h => by have := congrFun h 0; norm_num [e1, e3] at this
lemma e_ne_1s : e1 ≠ eStar := fun h => by have := congrFun h 1; norm_num [e1, eStar] at this
lemma e_ne_23 : e2 ≠ e3 := fun h => by have := congrFun h 0; norm_num [e2, e3] at this
lemma e_ne_2s : e2 ≠ eStar := fun h => by have := congrFun h 0; norm_num [e2, eStar] at this
lemma e_ne_3s : e3 ≠ eStar := fun h => by have := congrFun h 0; norm_num [e3, eStar] at this

def suppON : Finset (Fin 2 → ℤ) := {e0, e1, e2, e3, eStar}
def suppOFF : Finset (Fin 2 → ℤ) := {e0, e1, e2, e3}

lemma suppON_card_le : suppON.card ≤ 2 + 2 + 1 := by
  unfold suppON
  have h1 := Finset.card_insert_le e0 ({e1, e2, e3, eStar} : Finset _)
  have h2 := Finset.card_insert_le e1 ({e2, e3, eStar} : Finset _)
  have h3 := Finset.card_insert_le e2 ({e3, eStar} : Finset _)
  have h4 := Finset.card_insert_le e3 ({eStar} : Finset _)
  simp only [Finset.card_singleton] at h4
  omega

lemma erase_suppON : suppON.erase eStar = suppOFF := by
  ext α
  simp only [suppON, suppOFF, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd rfl hne
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨e_ne_0s, Or.inl rfl⟩
    · exact ⟨e_ne_1s, Or.inr (Or.inl rfl)⟩
    · exact ⟨e_ne_2s, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨e_ne_3s, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

lemma erase_suppOFF : suppOFF.erase eStar = suppOFF := by
  refine Finset.erase_eq_of_notMem ?_
  simp [suppOFF, e_ne_0s.symm, e_ne_1s.symm, e_ne_2s.symm, e_ne_3s.symm]

noncomputable def poly1 : LaurentPoly 2 where
  support := suppON
  coeff := fun α =>
    if α = e0 then 1
    else if α = e1 then 1
    else if α = e2 then -(21 : ℝ) / 20
    else if α = e3 then -(21 : ℝ) / 20
    else -(103 : ℝ) / 40

noncomputable def poly2 : LaurentPoly 2 where
  support := suppOFF
  coeff := fun α =>
    if α = e0 then 1
    else if α = e1 then -1
    else if α = e2 then 1
    else -1

noncomputable def sysB22 : LaurentSystem 2 :=
  fun i => if i = 0 then poly1 else poly2

/-! ## Section 2: Explicit Evaluation & Log-Jacobian Formulas -/

noncomputable def F1 (c0 x y : ℝ) : ℝ :=
  c0 + x + y - (21 : ℝ) / 20 * (x ^ (-6 : ℤ) * y ^ (2 : ℤ) + x ^ (2 : ℤ) * y ^ (-6 : ℤ))

noncomputable def F2 (x y : ℝ) : ℝ :=
  (x - y) + (x ^ (-6 : ℤ) * y ^ (2 : ℤ) - x ^ (2 : ℤ) * y ^ (-6 : ℤ))

noncomputable def L11 (x y : ℝ) : ℝ :=
  x - (21 : ℝ) / 20 * ((-6 : ℝ) * (x ^ (-6 : ℤ) * y ^ (2 : ℤ)) + (2 : ℝ) * (x ^ (2 : ℤ) * y ^ (-6 : ℤ)))

noncomputable def L12 (x y : ℝ) : ℝ :=
  y - (21 : ℝ) / 20 * ((2 : ℝ) * (x ^ (-6 : ℤ) * y ^ (2 : ℤ)) + (-6 : ℝ) * (x ^ (2 : ℤ) * y ^ (-6 : ℤ)))

noncomputable def L21 (x y : ℝ) : ℝ :=
  x + ((-6 : ℝ) * (x ^ (-6 : ℤ) * y ^ (2 : ℤ)) - (2 : ℝ) * (x ^ (2 : ℤ) * y ^ (-6 : ℤ)))

noncomputable def L22 (x y : ℝ) : ℝ :=
  -y + ((2 : ℝ) * (x ^ (-6 : ℤ) * y ^ (2 : ℤ)) - (-6 : ℝ) * (x ^ (2 : ℤ) * y ^ (-6 : ℤ)))

private lemma eval_mono_two (a b : ℤ) (x y : ℝ) :
    evalLaurentMono (![a, b] : Fin 2 → ℤ) ![x, y] = x ^ a * y ^ b := by
  unfold evalLaurentMono
  rw [Fin.prod_univ_two]
  rfl

lemma eval_poly1 {x y : ℝ} (hx : 0 < x) :
    evalLaurent poly1 ![x, y] = x⁻¹ * F1 (-(103 : ℝ) / 40) x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold evalLaurent poly1 suppON
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_0s]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_1s]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_2s]),
      Finset.sum_pair e_ne_3s]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm, e_ne_0s.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_1s.symm, e_ne_23.symm, e_ne_2s.symm, e_ne_3s.symm]
  unfold e0 e1 e2 e3 eStar F1
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [zpow_zero, zpow_one, zpow_neg_one]
  linear_combination -(inv_mul_cancel₀ hxne)

lemma eval_poly1_off {x y : ℝ} (hx : 0 < x) :
    evalLaurent (eraseMonoPoly eStar poly1) ![x, y] = x⁻¹ * F1 0 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold evalLaurent eraseMonoPoly poly1
  dsimp only
  rw [erase_suppON]
  unfold suppOFF
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13]),
      Finset.sum_pair e_ne_23]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_23.symm]
  unfold e0 e1 e2 e3 F1
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [zpow_zero, zpow_one, zpow_neg_one]
  linear_combination -(inv_mul_cancel₀ hxne)

lemma eval_poly2 {x y : ℝ} (hx : 0 < x) :
    evalLaurent poly2 ![x, y] = x⁻¹ * F2 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold evalLaurent poly2 suppOFF
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13]),
      Finset.sum_pair e_ne_23]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_23.symm]
  unfold e0 e1 e2 e3 F2
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [zpow_zero, zpow_one, zpow_neg_one]
  linear_combination -(inv_mul_cancel₀ hxne)

lemma logDeriv_poly1_0 {x y : ℝ} (hx : 0 < x) (hF1 : F1 (-(103 : ℝ) / 40) x y = 0) :
    logDerivLaurent poly1 0 ![x, y] = x⁻¹ * L11 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold logDerivLaurent poly1 suppON
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_0s]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_1s]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_2s]),
      Finset.sum_pair e_ne_3s]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm, e_ne_0s.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_1s.symm, e_ne_23.symm, e_ne_2s.symm, e_ne_3s.symm]
  unfold e0 e1 e2 e3 eStar L11
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    zpow_zero, zpow_one, zpow_neg_one]
  unfold F1 at hF1
  linear_combination -x⁻¹ * hF1

lemma logDeriv_poly1_1 {x y : ℝ} (hx : 0 < x) :
    logDerivLaurent poly1 1 ![x, y] = x⁻¹ * L12 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold logDerivLaurent poly1 suppON
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03, e_ne_0s]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13, e_ne_1s]),
      Finset.sum_insert (by simp [e_ne_23, e_ne_2s]),
      Finset.sum_pair e_ne_3s]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm, e_ne_0s.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_1s.symm, e_ne_23.symm, e_ne_2s.symm, e_ne_3s.symm]
  unfold e0 e1 e2 e3 eStar L12
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, zpow_zero, zpow_one, zpow_neg_one]
  ring

lemma logDeriv_poly1_off_0 {x y : ℝ} (hx : 0 < x) (hF1 : F1 0 x y = 0) :
    logDerivLaurent (eraseMonoPoly eStar poly1) 0 ![x, y] = x⁻¹ * L11 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold logDerivLaurent eraseMonoPoly poly1
  dsimp only
  rw [erase_suppON]
  unfold suppOFF
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13]),
      Finset.sum_pair e_ne_23]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_23.symm]
  unfold e0 e1 e2 e3 L11
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    zpow_zero, zpow_one, zpow_neg_one]
  unfold F1 at hF1
  linear_combination -x⁻¹ * hF1

lemma logDeriv_poly1_off_1 {x y : ℝ} (hx : 0 < x) :
    logDerivLaurent (eraseMonoPoly eStar poly1) 1 ![x, y] = x⁻¹ * L12 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold logDerivLaurent eraseMonoPoly poly1
  dsimp only
  rw [erase_suppON]
  unfold suppOFF
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13]),
      Finset.sum_pair e_ne_23]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_23.symm]
  unfold e0 e1 e2 e3 L12
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, zpow_zero, zpow_one, zpow_neg_one]
  ring

lemma logDeriv_poly2_0 {x y : ℝ} (hx : 0 < x) (hF2 : F2 x y = 0) :
    logDerivLaurent poly2 0 ![x, y] = x⁻¹ * L21 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold logDerivLaurent poly2 suppOFF
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13]),
      Finset.sum_pair e_ne_23]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_23.symm]
  unfold e0 e1 e2 e3 L21
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    zpow_zero, zpow_one, zpow_neg_one]
  unfold F2 at hF2
  linear_combination -x⁻¹ * hF2

lemma logDeriv_poly2_1 {x y : ℝ} (hx : 0 < x) :
    logDerivLaurent poly2 1 ![x, y] = x⁻¹ * L22 x y := by
  have hxne : x ≠ 0 := ne_of_gt hx
  unfold logDerivLaurent poly2 suppOFF
  rw [Finset.sum_insert (by simp [e_ne_01, e_ne_02, e_ne_03]),
      Finset.sum_insert (by simp [e_ne_12, e_ne_13]),
      Finset.sum_pair e_ne_23]
  simp only [↓reduceIte, e_ne_01.symm, e_ne_02.symm, e_ne_03.symm,
    e_ne_12.symm, e_ne_13.symm, e_ne_23.symm]
  unfold e0 e1 e2 e3 L22
  rw [eval_mono_two, eval_mono_two, eval_mono_two, eval_mono_two]
  have h1 : x ^ (-7 : ℤ) = x⁻¹ * x ^ (-6 : ℤ) := by
    rw [show (-7 : ℤ) = -1 + -6 by omega, zpow_add₀ hxne, zpow_neg_one]
  have h2 : x ^ (1 : ℤ) = x⁻¹ * x ^ (2 : ℤ) := by
    rw [show (1 : ℤ) = -1 + 2 by omega, zpow_add₀ hxne, zpow_neg_one]
  rw [h1, h2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, zpow_zero, zpow_one, zpow_neg_one]
  ring

/-- Helper converting `(F1, F2, det L ≠ 0)` directly into `IsNondegenPosLaurentRoot sysB22`. -/
lemma isRoot_ON {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hF1 : F1 (-(103 : ℝ) / 40) x y = 0) (hF2 : F2 x y = 0)
    (hdet : L11 x y * L22 x y - L12 x y * L21 x y ≠ 0) :
    IsNondegenPosLaurentRoot sysB22 ![x, y] := by
  apply isNondegenPosLaurentRoot_two_of_det_ne_zero
  · simpa using hx
  · simpa using hy
  · simp only [sysB22, ↓reduceIte]; rw [eval_poly1 hx, hF1, mul_zero]
  · simp only [sysB22, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rw [eval_poly2 hx, hF2, mul_zero]
  · simp only [sysB22, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [logDeriv_poly1_0 hx hF1, logDeriv_poly1_1 hx, logDeriv_poly2_0 hx hF2, logDeriv_poly2_1 hx]
    have hfactor :
        x⁻¹ * L11 x y * (x⁻¹ * L22 x y) - x⁻¹ * L12 x y * (x⁻¹ * L21 x y) =
        (x⁻¹ * x⁻¹) * (L11 x y * L22 x y - L12 x y * L21 x y) := by ring
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (ne_of_gt hx)) (inv_ne_zero (ne_of_gt hx))) hdet

/-- Symmetry of `(F1, F2, det L)` under swapping `x ↔ y`. -/
lemma F1_swap (c0 x y : ℝ) : F1 c0 y x = F1 c0 x y := by
  unfold F1; ring

lemma F2_swap (x y : ℝ) : F2 y x = -F2 x y := by
  unfold F2; ring

lemma det_swap (x y : ℝ) :
    L11 y x * L22 y x - L12 y x * L21 y x = L11 x y * L22 x y - L12 x y * L21 x y := by
  unfold L11 L12 L21 L22; ring

lemma isRoot_OFF {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hF1 : F1 0 x y = 0) (hF2 : F2 x y = 0)
    (hdet : L11 x y * L22 x y - L12 x y * L21 x y ≠ 0) :
    IsNondegenPosLaurentRoot (eraseMonoSystem eStar sysB22) ![x, y] := by
  apply isNondegenPosLaurentRoot_two_of_det_ne_zero
  · simpa using hx
  · simpa using hy
  · simp only [eraseMonoSystem, sysB22, ↓reduceIte]; rw [eval_poly1_off hx, hF1, mul_zero]
  · simp only [eraseMonoSystem, sysB22, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have hp2 : eraseMonoPoly eStar poly2 = poly2 := by
      unfold eraseMonoPoly poly2; dsimp only; rw [erase_suppOFF]
    rw [hp2, eval_poly2 hx, hF2, mul_zero]
  · simp only [eraseMonoSystem, sysB22, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hp2 : eraseMonoPoly eStar poly2 = poly2 := by
      unfold eraseMonoPoly poly2; dsimp only; rw [erase_suppOFF]
    rw [hp2, logDeriv_poly1_off_0 hx hF1, logDeriv_poly1_off_1 hx,
        logDeriv_poly2_0 hx hF2, logDeriv_poly2_1 hx]
    have hfactor :
        x⁻¹ * L11 x y * (x⁻¹ * L22 x y) - x⁻¹ * L12 x y * (x⁻¹ * L21 x y) =
        (x⁻¹ * x⁻¹) * (L11 x y * L22 x y - L12 x y * L21 x y) := by ring
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (ne_of_gt hx)) (inv_ne_zero (ne_of_gt hx))) hdet

/-! ## Section 3: Exact 1D Closed-Form Reduction on `t > 1` -/

noncomputable def R7 (t : ℝ) : ℝ :=
  (t + t⁻¹) + (t ^ (3 : ℤ) + t ^ (-3 : ℤ)) + (t ^ (5 : ℤ) + t ^ (-5 : ℤ)) + (t ^ (7 : ℤ) + t ^ (-7 : ℤ))

noncomputable def R7' (t : ℝ) : ℝ :=
  (1 - t ^ (-2 : ℤ)) + 3 * (t ^ (2 : ℤ) - t ^ (-4 : ℤ)) +
  5 * (t ^ (4 : ℤ) - t ^ (-6 : ℤ)) + 7 * (t ^ (6 : ℤ) - t ^ (-8 : ℤ))

noncomputable def H7 (t : ℝ) : ℝ :=
  2 + 2 * (t ^ (2 : ℤ) + t ^ (-2 : ℤ)) + 2 * (t ^ (4 : ℤ) + t ^ (-4 : ℤ)) +
  2 * (t ^ (6 : ℤ) + t ^ (-6 : ℤ)) - (1 : ℝ) / 20 * (t ^ (8 : ℤ) + t ^ (-8 : ℤ))

noncomputable def H7' (t : ℝ) : ℝ :=
  4 * (t - t ^ (-3 : ℤ)) + 8 * (t ^ (3 : ℤ) - t ^ (-5 : ℤ)) +
  12 * (t ^ (5 : ℤ) - t ^ (-7 : ℤ)) - (2 : ℝ) / 5 * (t ^ (7 : ℤ) - t ^ (-9 : ℤ))

noncomputable def w7 (t : ℝ) : ℝ := (R7 t) ^ ((1 : ℝ) / 5)

noncomputable def G7 (t : ℝ) : ℝ := H7 t - (103 : ℝ) / 40 * (w7 t) ^ (4 : ℕ)

lemma R7_pos {t : ℝ} (ht : 0 < t) : 0 < R7 t := by
  unfold R7
  have h1 : 0 < t⁻¹ := inv_pos.mpr ht
  have h3 : 0 < t ^ (3 : ℤ) := zpow_pos ht _
  have h3' : 0 < t ^ (-3 : ℤ) := zpow_pos ht _
  have h5 : 0 < t ^ (5 : ℤ) := zpow_pos ht _
  have h5' : 0 < t ^ (-5 : ℤ) := zpow_pos ht _
  have h7 : 0 < t ^ (7 : ℤ) := zpow_pos ht _
  have h7' : 0 < t ^ (-7 : ℤ) := zpow_pos ht _
  linarith

lemma w7_pos {t : ℝ} (ht : 0 < t) : 0 < w7 t :=
  Real.rpow_pos_of_pos (R7_pos ht) _

lemma w7_pow_five {t : ℝ} (ht : 0 < t) : (w7 t) ^ (5 : ℕ) = R7 t :=
  rpow_one_div_pow_self (le_of_lt (R7_pos ht)) (by norm_num)

lemma R7_mul_sub {t : ℝ} (ht : 0 < t) :
    R7 t * (t - t⁻¹) = t ^ (8 : ℤ) - t ^ (-8 : ℤ) := by
  have hne : t ≠ 0 := ne_of_gt ht
  unfold R7
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hne]
  ring

lemma R7_mul_add {t : ℝ} (ht : 0 < t) :
    R7 t * (t + t⁻¹) - (21 : ℝ) / 20 * (t ^ (8 : ℤ) + t ^ (-8 : ℤ)) = H7 t := by
  have hne : t ≠ 0 := ne_of_gt ht
  unfold R7 H7
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hne]
  ring

lemma F2_curve_eq_zero {t : ℝ} (ht : 0 < t) : F2 (w7 t * t) (w7 t / t) = 0 := by
  have hne : t ≠ 0 := ne_of_gt ht
  have hwpos : 0 < w7 t := w7_pos ht
  have hwne : w7 t ≠ 0 := ne_of_gt hwpos
  have hw5 : (w7 t) ^ (5 : ℕ) = R7 t := w7_pow_five ht
  unfold F2
  have hm1 : (w7 t * t) ^ (-6 : ℤ) * (w7 t / t) ^ (2 : ℤ) = (w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) := by
    rw [mul_zpow, div_zpow]
    have h1 : (w7 t) ^ (-6 : ℤ) * (w7 t) ^ (2 : ℤ) = (w7 t) ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hwne]; norm_num
    have h2 : t ^ (-6 : ℤ) / t ^ (2 : ℤ) = t ^ (-8 : ℤ) := by
      rw [← zpow_sub₀ hne]; norm_num
    calc (w7 t) ^ (-6 : ℤ) * t ^ (-6 : ℤ) * ((w7 t) ^ (2 : ℤ) / t ^ (2 : ℤ))
        = ((w7 t) ^ (-6 : ℤ) * (w7 t) ^ (2 : ℤ)) * (t ^ (-6 : ℤ) / t ^ (2 : ℤ)) := by ring
      _ = (w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) := by rw [h1, h2]
  have hm2 : (w7 t * t) ^ (2 : ℤ) * (w7 t / t) ^ (-6 : ℤ) = (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ) := by
    rw [mul_zpow, div_zpow]
    have h1 : (w7 t) ^ (2 : ℤ) * (w7 t) ^ (-6 : ℤ) = (w7 t) ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hwne]; norm_num
    have h2 : t ^ (2 : ℤ) / t ^ (-6 : ℤ) = t ^ (8 : ℤ) := by
      rw [← zpow_sub₀ hne]; norm_num
    calc (w7 t) ^ (2 : ℤ) * t ^ (2 : ℤ) * ((w7 t) ^ (-6 : ℤ) / t ^ (-6 : ℤ))
        = ((w7 t) ^ (2 : ℤ) * (w7 t) ^ (-6 : ℤ)) * (t ^ (2 : ℤ) / t ^ (-6 : ℤ)) := by ring
      _ = (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ) := by rw [h1, h2]
  rw [hm1, hm2]
  have hmul : (w7 t) ^ (4 : ℕ) * ((w7 t * t - w7 t / t) + ((w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) - (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ))) = 0 := by
    have hinv : (w7 t) ^ (4 : ℕ) * (w7 t) ^ (-4 : ℤ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hwne]; simp
    have h5 : (w7 t) ^ (4 : ℕ) * w7 t = R7 t := by
      rw [← pow_succ, hw5]
    have hstep :
        (w7 t) ^ (4 : ℕ) * ((w7 t * t - w7 t / t) + ((w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) - (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ))) =
        ((w7 t) ^ (4 : ℕ) * w7 t) * (t - t⁻¹) - ((w7 t) ^ (4 : ℕ) * (w7 t) ^ (-4 : ℤ)) * (t ^ (8 : ℤ) - t ^ (-8 : ℤ)) := by
      field_simp [hne]; ring
    rw [hstep, h5, hinv, one_mul, R7_mul_sub ht, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hwne)

lemma F1_curve_eq {t : ℝ} (ht : 0 < t) :
    (w7 t) ^ (4 : ℕ) * F1 (-(103 : ℝ) / 40) (w7 t * t) (w7 t / t) = G7 t := by
  have hne : t ≠ 0 := ne_of_gt ht
  have hwne : w7 t ≠ 0 := ne_of_gt (w7_pos ht)
  have hw5 : (w7 t) ^ (5 : ℕ) = R7 t := w7_pow_five ht
  unfold F1 G7
  have hm1 : (w7 t * t) ^ (-6 : ℤ) * (w7 t / t) ^ (2 : ℤ) = (w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) := by
    rw [mul_zpow, div_zpow]
    have h1 : (w7 t) ^ (-6 : ℤ) * (w7 t) ^ (2 : ℤ) = (w7 t) ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hwne]; norm_num
    have h2 : t ^ (-6 : ℤ) / t ^ (2 : ℤ) = t ^ (-8 : ℤ) := by
      rw [← zpow_sub₀ hne]; norm_num
    calc (w7 t) ^ (-6 : ℤ) * t ^ (-6 : ℤ) * ((w7 t) ^ (2 : ℤ) / t ^ (2 : ℤ))
        = ((w7 t) ^ (-6 : ℤ) * (w7 t) ^ (2 : ℤ)) * (t ^ (-6 : ℤ) / t ^ (2 : ℤ)) := by ring
      _ = (w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) := by rw [h1, h2]
  have hm2 : (w7 t * t) ^ (2 : ℤ) * (w7 t / t) ^ (-6 : ℤ) = (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ) := by
    rw [mul_zpow, div_zpow]
    have h1 : (w7 t) ^ (2 : ℤ) * (w7 t) ^ (-6 : ℤ) = (w7 t) ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hwne]; norm_num
    have h2 : t ^ (2 : ℤ) / t ^ (-6 : ℤ) = t ^ (8 : ℤ) := by
      rw [← zpow_sub₀ hne]; norm_num
    calc (w7 t) ^ (2 : ℤ) * t ^ (2 : ℤ) * ((w7 t) ^ (-6 : ℤ) / t ^ (-6 : ℤ))
        = ((w7 t) ^ (2 : ℤ) * (w7 t) ^ (-6 : ℤ)) * (t ^ (2 : ℤ) / t ^ (-6 : ℤ)) := by ring
      _ = (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ) := by rw [h1, h2]
  rw [hm1, hm2]
  have hinv : (w7 t) ^ (4 : ℕ) * (w7 t) ^ (-4 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hwne]; simp
  have h5 : (w7 t) ^ (4 : ℕ) * w7 t = R7 t := by
    rw [← pow_succ, hw5]
  have hstep :
      (w7 t) ^ (4 : ℕ) * (-(103 : ℝ) / 40 + w7 t * t + w7 t / t -
        (21 : ℝ) / 20 * ((w7 t) ^ (-4 : ℤ) * t ^ (-8 : ℤ) + (w7 t) ^ (-4 : ℤ) * t ^ (8 : ℤ))) =
      ((w7 t) ^ (4 : ℕ) * w7 t) * (t + t⁻¹) -
      (21 : ℝ) / 20 * ((w7 t) ^ (4 : ℕ) * (w7 t) ^ (-4 : ℤ)) * (t ^ (8 : ℤ) + t ^ (-8 : ℤ)) -
      (103 : ℝ) / 40 * (w7 t) ^ (4 : ℕ) := by
    field_simp [hne]; ring
  rw [hstep, h5, hinv, mul_one, R7_mul_add ht]

lemma F1_off_curve_eq {t : ℝ} (ht : 0 < t) :
    (w7 t) ^ (4 : ℕ) * F1 0 (w7 t * t) (w7 t / t) = H7 t := by
  have h := F1_curve_eq ht
  unfold G7 at h
  unfold F1 at h ⊢
  linarith

/-! ## Section 4: Derivatives & Monotone Interval Bounds -/

lemma hasDerivAt_R7 {t : ℝ} (ht : 0 < t) : HasDerivAt R7 (R7' t) t := by
  have hne : t ≠ 0 := ne_of_gt ht
  unfold R7 R7'
  have hd (n : ℤ) : HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
    hasDerivAt_zpow n t (Or.inl hne)
  have h1 : HasDerivAt (fun x : ℝ => x + x⁻¹) (1 - t ^ (-2 : ℤ)) t := by
    refine ((hasDerivAt_id t).add (hasDerivAt_inv hne)).congr_deriv ?_
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    ring
  have h3 := (hd 3).add (hd (-3))
  have h5 := (hd 5).add (hd (-5))
  have h7 := (hd 7).add (hd (-7))
  refine (((h1.add h3).add h5).add h7).congr_deriv ?_
  norm_num; ring

lemma hasDerivAt_H7 {t : ℝ} (ht : 0 < t) : HasDerivAt H7 (H7' t) t := by
  have hne : t ≠ 0 := ne_of_gt ht
  unfold H7 H7'
  have hd (n : ℤ) : HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
    hasDerivAt_zpow n t (Or.inl hne)
  have h2 := ((hd 2).add (hd (-2))).const_mul (2 : ℝ)
  have h4 := ((hd 4).add (hd (-4))).const_mul (2 : ℝ)
  have h6 := ((hd 6).add (hd (-6))).const_mul (2 : ℝ)
  have h8 := ((hd 8).add (hd (-8))).const_mul ((1 : ℝ) / 20)
  have htot := (((hasDerivAt_const t (2 : ℝ)).add h2).add h4).add h6 |>.sub h8
  refine htot.congr_deriv ?_
  simp only [show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
  norm_num; ring

lemma hasDerivAt_w7 {t : ℝ} (ht : 0 < t) :
    HasDerivAt w7 (R7' t / (5 * R7 t) * w7 t) t := by
  have hR : 0 < R7 t := R7_pos ht
  have hRne : R7 t ≠ 0 := ne_of_gt hR
  have hrp : HasDerivAt (fun r : ℝ => r ^ ((1 : ℝ) / 5))
      (((1 : ℝ) / 5) * (R7 t) ^ ((1 : ℝ) / 5 - 1)) (R7 t) :=
    Real.hasDerivAt_rpow_const (Or.inl hRne)
  have hcomp : HasDerivAt w7 (((1 : ℝ) / 5) * (R7 t) ^ ((1 : ℝ) / 5 - 1) * R7' t) t :=
    hrp.comp t (hasDerivAt_R7 ht)
  refine hcomp.congr_deriv ?_
  have hpow : (R7 t) ^ ((1 : ℝ) / 5 - 1) = w7 t / R7 t := by
    unfold w7
    rw [Real.rpow_sub hR, Real.rpow_one]
  rw [hpow]
  field_simp [hRne]

lemma hasDerivAt_w7_pow4 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => (w7 x) ^ (4 : ℕ))
      ((4 : ℝ) * (w7 t) ^ (3 : ℕ) * (R7' t / (5 * R7 t) * w7 t)) t := by
  have h2 := (hasDerivAt_w7 ht).mul (hasDerivAt_w7 ht)
  have h4 := h2.mul h2
  have heq : (fun x => (w7 x) ^ (4 : ℕ)) = fun x => w7 x * w7 x * (w7 x * w7 x) := by
    funext x; ring
  rw [heq]
  exact h4.congr_deriv (by simp only [Pi.mul_apply]; ring)

lemma hasDerivAt_G7 {t : ℝ} (ht : 0 < t) :
    HasDerivAt G7 (H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ)) t := by
  have hRne : R7 t ≠ 0 := ne_of_gt (R7_pos ht)
  have hsub : HasDerivAt G7
      (H7' t - (103 : ℝ) / 40 * ((4 : ℝ) * (w7 t) ^ (3 : ℕ) * (R7' t / (5 * R7 t) * w7 t))) t :=
    (hasDerivAt_H7 ht).sub ((hasDerivAt_w7_pow4 ht).const_mul ((103 : ℝ) / 40))
  refine hsub.congr_deriv ?_
  field_simp [hRne]; ring

lemma continuousOn_G7 {a b : ℝ} (ha : 0 < a) : ContinuousOn G7 (Set.Icc a b) := by
  intro t ht
  exact (hasDerivAt_G7 (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt

lemma continuousOn_H7 {a b : ℝ} (ha : 0 < a) : ContinuousOn H7 (Set.Icc a b) := by
  intro t ht
  exact (hasDerivAt_H7 (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt

/-- Exact log-Jacobian nondegeneracy along the 1D curve `(w7 t * t, w7 t / t)` for `t > 1`. -/
lemma det_curve_ne_zero {c0 t : ℝ} (ht : 1 < t)
    (hF1 : F1 c0 (w7 t * t) (w7 t / t) = 0)
    (hderiv_ne :
      ∀ (g : ℝ → ℝ) (g' : ℝ),
        (∀ s, 0 < s → g s = F1 c0 (w7 s * s) (w7 s / s)) →
        HasDerivAt g g' t → g' ≠ 0) :
    L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
    L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hw0 : 0 < w7 t := w7_pos ht0
  have hx0 : 0 < w7 t * t := mul_pos hw0 ht0
  have hy0 : 0 < w7 t / t := div_pos hw0 ht0
  have hxne : w7 t * t ≠ 0 := ne_of_gt hx0
  have hyne : w7 t / t ≠ 0 := ne_of_gt hy0
  have hx_d : HasDerivAt (fun s => w7 s * s)
      ((R7' t / (5 * R7 t) * w7 t) * t + w7 t * 1) t :=
    (hasDerivAt_w7 ht0).mul (hasDerivAt_id t)
  have hy_d : HasDerivAt (fun s => w7 s / s)
      (((R7' t / (5 * R7 t) * w7 t) * t - w7 t * 1) / t ^ 2) t :=
    (hasDerivAt_w7 ht0).div (hasDerivAt_id t) (ne_of_gt ht0)
  set α := ((R7' t / (5 * R7 t) * w7 t) * t + w7 t * 1) / (w7 t * t)
  set β := (((R7' t / (5 * R7 t) * w7 t) * t - w7 t * 1) / t ^ 2) / (w7 t / t)
  have h1 := hasDerivAt_zpow_mul_zpow (x := fun s => w7 s * s) (y := fun s => w7 s / s)
    (-6) 2 hx0 hy0 hx_d hy_d
  have h2 := hasDerivAt_zpow_mul_zpow (x := fun s => w7 s * s) (y := fun s => w7 s / s)
    2 (-6) hx0 hy0 hx_d hy_d
  -- Derivative of F1 along curve equals L11 * α + L12 * β
  have hF1_d : HasDerivAt (fun s => F1 c0 (w7 s * s) (w7 s / s))
      (L11 (w7 t * t) (w7 t / t) * α + L12 (w7 t * t) (w7 t / t) * β) t := by
    unfold F1
    have hcomb := (((hasDerivAt_const t c0).add hx_d).add hy_d).sub ((h1.add h2).const_mul ((21 : ℝ) / 20))
    refine hcomb.congr_deriv ?_
    unfold L11 L12
    have hαx : (w7 t * t) * α = (R7' t / (5 * R7 t) * w7 t) * t + w7 t * 1 :=
      mul_div_cancel₀ _ hxne
    have hβy : (w7 t / t) * β = ((R7' t / (5 * R7 t) * w7 t) * t - w7 t * 1) / t ^ 2 :=
      mul_div_cancel₀ _ hyne
    change _ = _
    rw [show ((R7' t / (5 * R7 t) * w7 t) * t + w7 t * 1) / (w7 t * t) = α from rfl,
        show (((R7' t / (5 * R7 t) * w7 t) * t - w7 t * 1) / t ^ 2) / (w7 t / t) = β from rfl,
        ← hαx, ← hβy]
    push_cast; ring
  -- Derivative of F2 along curve equals L21 * α + L22 * β AND equals 0 (since F2 = 0 identically for s > 0)
  have hF2_d : HasDerivAt (fun s => F2 (w7 s * s) (w7 s / s))
      (L21 (w7 t * t) (w7 t / t) * α + L22 (w7 t * t) (w7 t / t) * β) t := by
    unfold F2
    have hcomb := (hx_d.sub hy_d).add (h1.sub h2)
    refine hcomb.congr_deriv ?_
    unfold L21 L22
    have hαx : (w7 t * t) * α = (R7' t / (5 * R7 t) * w7 t) * t + w7 t * 1 :=
      mul_div_cancel₀ _ hxne
    have hβy : (w7 t / t) * β = ((R7' t / (5 * R7 t) * w7 t) * t - w7 t * 1) / t ^ 2 :=
      mul_div_cancel₀ _ hyne
    rw [show ((R7' t / (5 * R7 t) * w7 t) * t + w7 t * 1) / (w7 t * t) = α from rfl,
        show (((R7' t / (5 * R7 t) * w7 t) * t - w7 t * 1) / t ^ 2) / (w7 t / t) = β from rfl,
        ← hαx, ← hβy]
    push_cast; ring
  have hF2_const : HasDerivAt (fun s => F2 (w7 s * s) (w7 s / s)) 0 t := by
    have hev : (fun s => F2 (w7 s * s) (w7 s / s)) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds ht0] with s hs
      exact F2_curve_eq_zero hs
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have h0 : L21 (w7 t * t) (w7 t / t) * α + L22 (w7 t * t) (w7 t / t) * β = 0 :=
    hF2_d.unique hF2_const
  -- Sum L21 + L22 = 5 * (x - y) > 0 since F2(x, y) = 0 and x > y!
  have hsum : L21 (w7 t * t) (w7 t / t) + L22 (w7 t * t) (w7 t / t) ≠ 0 := by
    have hF20 := F2_curve_eq_zero ht0
    have hid : L21 (w7 t * t) (w7 t / t) + L22 (w7 t * t) (w7 t / t) =
        5 * (w7 t * t - w7 t / t) - 4 * F2 (w7 t * t) (w7 t / t) := by
      unfold L21 L22 F2; ring
    rw [hid, hF20, mul_zero, sub_zero]
    have hxy : w7 t / t < w7 t * t := by
      rw [div_lt_iff₀ ht0]
      have : 1 < t * t := by nlinarith
      nlinarith
    linarith
  have hgnz := hderiv_ne (fun s => F1 c0 (w7 s * s) (w7 s / s))
    (L11 (w7 t * t) (w7 t / t) * α + L12 (w7 t * t) (w7 t / t) * β) (fun _ _ => rfl) hF1_d
  exact det_ne_zero_of_curve_deriv rfl h0 hsum hgnz

lemma det_curve_ON_ne_zero {t : ℝ} (ht : 1 < t)
    (hG : G7 t = 0)
    (hG' : H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ) ≠ 0) :
    L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
    L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hw0 : 0 < w7 t := w7_pos ht0
  have hF1 : F1 (-(103 : ℝ) / 40) (w7 t * t) (w7 t / t) = 0 := by
    have h := F1_curve_eq ht0
    rw [hG] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 (ne_of_gt hw0))
  refine det_curve_ne_zero ht hF1 ?_
  intro g g' hgeq hgd
  -- Differentiate (w7 s)^4 * g s = G7 s at t: since g t = 0, derivative is (w7 t)^4 * g'!
  have hprod : HasDerivAt (fun s => (w7 s) ^ (4 : ℕ) * g s)
      (((4 : ℝ) * (w7 t) ^ (3 : ℕ) * (R7' t / (5 * R7 t) * w7 t)) * g t + (w7 t) ^ (4 : ℕ) * g') t :=
    (hasDerivAt_w7_pow4 ht0).mul hgd
  have hev : (fun s => (w7 s) ^ (4 : ℕ) * g s) =ᶠ[nhds t] G7 := by
    filter_upwards [eventually_gt_nhds ht0] with s hs
    rw [hgeq s hs, F1_curve_eq hs]
  have huniq := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_G7 ht0)
  rw [hgeq t ht0, hF1, mul_zero, zero_add] at huniq
  intro hg0
  rw [hg0, mul_zero] at huniq
  exact hG' huniq.symm

lemma det_curve_OFF_ne_zero {t : ℝ} (ht : 1 < t)
    (hH : H7 t = 0) (hH' : H7' t ≠ 0) :
    L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
    L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hw0 : 0 < w7 t := w7_pos ht0
  have hF1 : F1 0 (w7 t * t) (w7 t / t) = 0 := by
    have h := F1_off_curve_eq ht0
    rw [hH] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 (ne_of_gt hw0))
  refine det_curve_ne_zero ht hF1 ?_
  intro g g' hgeq hgd
  have hprod : HasDerivAt (fun s => (w7 s) ^ (4 : ℕ) * g s)
      (((4 : ℝ) * (w7 t) ^ (3 : ℕ) * (R7' t / (5 * R7 t) * w7 t)) * g t + (w7 t) ^ (4 : ℕ) * g') t :=
    (hasDerivAt_w7_pow4 ht0).mul hgd
  have hev : (fun s => (w7 s) ^ (4 : ℕ) * g s) =ᶠ[nhds t] H7 := by
    filter_upwards [eventually_gt_nhds ht0] with s hs
    rw [hgeq s hs, F1_off_curve_eq hs]
  have huniq := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_H7 ht0)
  rw [hgeq t ht0, hF1, mul_zero, zero_add] at huniq
  intro hg0
  rw [hg0, mul_zero] at huniq
  exact hH' huniq.symm

/-! ## Section 5: Monotonicity Helpers for Interval Certification -/

private lemma zpow_add_inv_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ (n : ℤ) + a ^ (-(n : ℤ)) ≤ b ^ (n : ℤ) + b ^ (-(n : ℤ)) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have h1 : a ^ n ≤ b ^ n := pow_le_pow_left₀ (le_of_lt ha0) hab n
  have han : 1 ≤ a ^ n := one_le_pow₀ ha
  have hbn : 1 ≤ b ^ n := one_le_pow₀ (le_trans ha hab)
  have hprod : 1 ≤ a ^ n * b ^ n := one_le_mul_of_one_le_of_one_le han hbn
  simp only [zpow_neg, zpow_natCast]
  have hdiff : (b ^ n + (b ^ n)⁻¹) - (a ^ n + (a ^ n)⁻¹) =
      (b ^ n - a ^ n) * (1 - (a ^ n * b ^ n)⁻¹) := by
    field_simp [ne_of_gt (pow_pos ha0 n), ne_of_gt (pow_pos hb0 n)]; ring
  have hinv : (a ^ n * b ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
  nlinarith

private lemma zpow_sub_neg_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m n : ℕ) :
    a ^ (m : ℤ) - a ^ (-(n : ℤ)) ≤ b ^ (m : ℤ) - b ^ (-(n : ℤ)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  simp only [zpow_neg, zpow_natCast]
  have h1 : a ^ m ≤ b ^ m := pow_le_pow_left₀ (le_of_lt ha) hab m
  have h2 : (b ^ n)⁻¹ ≤ (a ^ n)⁻¹ :=
    inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ (le_of_lt ha) hab n)
  linarith

lemma R7_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : R7 a ≤ R7 b := by
  unfold R7
  have h1 := zpow_add_inv_mono ha hab 1
  have h3 := zpow_add_inv_mono ha hab 3
  have h5 := zpow_add_inv_mono ha hab 5
  have h7 := zpow_add_inv_mono ha hab 7
  simp only [Nat.cast_one, Nat.cast_ofNat, zpow_one, zpow_neg_one] at h1 h3 h5 h7
  linarith

lemma R7'_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : R7' a ≤ R7' b := by
  unfold R7'
  have h0 := zpow_sub_neg_mono ha hab 0 2
  have h2 := zpow_sub_neg_mono ha hab 2 4
  have h4 := zpow_sub_neg_mono ha hab 4 6
  have h6 := zpow_sub_neg_mono ha hab 6 8
  simp only [Nat.cast_zero, Nat.cast_ofNat, zpow_zero] at h0 h2 h4 h6
  linarith

lemma R7'_pos {t : ℝ} (ht : 1 < t) : 0 < R7' t := by
  have h1 : 1 - t ^ (-2 : ℤ) > 0 := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    have : 1 < t ^ 2 := by nlinarith
    have : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  have h2 : 0 ≤ t ^ (2 : ℤ) - t ^ (-4 : ℤ) := by
    have h := zpow_sub_neg_mono zero_lt_one (le_of_lt ht) 2 4
    simp only [Nat.cast_ofNat, one_zpow, sub_self] at h; exact h
  have h4 : 0 ≤ t ^ (4 : ℤ) - t ^ (-6 : ℤ) := by
    have h := zpow_sub_neg_mono zero_lt_one (le_of_lt ht) 4 6
    simp only [Nat.cast_ofNat, one_zpow, sub_self] at h; exact h
  have h6 : 0 ≤ t ^ (6 : ℤ) - t ^ (-8 : ℤ) := by
    have h := zpow_sub_neg_mono zero_lt_one (le_of_lt ht) 6 8
    simp only [Nat.cast_ofNat, one_zpow, sub_self] at h; exact h
  unfold R7'; linarith

noncomputable def H7'_pos (t : ℝ) : ℝ :=
  4 * (t - t ^ (-3 : ℤ)) + 8 * (t ^ (3 : ℤ) - t ^ (-5 : ℤ)) + 12 * (t ^ (5 : ℤ) - t ^ (-7 : ℤ))

noncomputable def H7'_neg (t : ℝ) : ℝ :=
  (2 : ℝ) / 5 * (t ^ (7 : ℤ) - t ^ (-9 : ℤ))

lemma H7'_eq_sub (t : ℝ) : H7' t = H7'_pos t - H7'_neg t := by
  unfold H7' H7'_pos H7'_neg; ring

lemma H7'_pos_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : H7'_pos a ≤ H7'_pos b := by
  unfold H7'_pos
  have h1 := zpow_sub_neg_mono ha hab 1 3
  have h3 := zpow_sub_neg_mono ha hab 3 5
  have h5 := zpow_sub_neg_mono ha hab 5 7
  simp only [Nat.cast_one, Nat.cast_ofNat, zpow_one] at h1 h3 h5
  linarith

lemma H7'_neg_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : H7'_neg a ≤ H7'_neg b := by
  unfold H7'_neg
  have h7 := zpow_sub_neg_mono ha hab 7 9
  simp only [Nat.cast_ofNat] at h7
  linarith

lemma w7_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : w7 a ≤ w7 b := by
  unfold w7
  exact Real.rpow_le_rpow (le_of_lt (R7_pos (lt_of_lt_of_le zero_lt_one ha))) (R7_mono ha hab) (by norm_num)

/-- Certify an ON off-diagonal root in `(a, b)` where `G7(a) > 0 > G7(b)` and `G7' < 0` on `(a, b)`. -/
lemma certify_ON_root_neg {a b wa_lo wa_hi wb_lo : ℝ}
    (ha1 : 1 < a) (hab : a < b)
    (hwa_pos : 0 < wa_lo) (hwa_hi_pos : 0 < wa_hi) (hwb_lo_pos : 0 < wb_lo)
    (hwa_l : wa_lo ^ (5 : ℕ) ≤ R7 a) (hwa_u : R7 a ≤ wa_hi ^ (5 : ℕ))
    (hwb_l : wb_lo ^ (5 : ℕ) ≤ R7 b)
    (hGa : (103 : ℝ) / 40 * wa_hi ^ (4 : ℕ) < H7 a)
    (hGb : H7 b < (103 : ℝ) / 40 * wb_lo ^ (4 : ℕ))
    (hHp_pos : 0 ≤ H7'_pos b - H7'_neg a)
    (hd : 5 * R7 b * (H7'_pos b - H7'_neg a) < (103 : ℝ) / 10 * R7' a * wa_lo ^ (4 : ℕ)) :
    ∃ t ∈ Set.Ioo a b, G7 t = 0 ∧
      L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
      L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have hb0 : 0 < b := lt_trans ha0 hab
  have hwa_le : wa_lo ≤ w7 a := rpow_ge_of_pow_le (le_of_lt (R7_pos ha0)) (le_of_lt hwa_pos) (by norm_num) hwa_l
  have hwa_ub : w7 a ≤ wa_hi := rpow_le_of_pow_ge (le_of_lt (R7_pos ha0)) (le_of_lt hwa_hi_pos) (by norm_num) hwa_u
  have hwb_lb : wb_lo ≤ w7 b := rpow_ge_of_pow_le (le_of_lt (R7_pos hb0)) (le_of_lt hwb_lo_pos) (by norm_num) hwb_l
  have hGa' : 0 < G7 a := by
    unfold G7
    have h4 : (w7 a) ^ (4 : ℕ) ≤ wa_hi ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (w7_pos ha0)) hwa_ub 4
    linarith
  have hGb' : G7 b < 0 := by
    unfold G7
    have h4 : wb_lo ^ (4 : ℕ) ≤ (w7 b) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hwb_lo_pos) hwb_lb 4
    linarith
  obtain ⟨t, ht, hGt, hG'ne⟩ := exists_root_of_sign_change_and_deriv_neg hab
    (continuousOn_G7 ha0) hGa' hGb' (f' := fun t => H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ))
    (fun t ht => by
      have ht0 : 0 < t := lt_trans ha0 ht.1
      have hRt : 0 < R7 t := R7_pos ht0
      have hR_le : R7 t ≤ R7 b := R7_mono (le_of_lt (lt_trans ha1 ht.1)) (le_of_lt ht.2)
      have hR'_ge : R7' a ≤ R7' t := R7'_mono ha0 (le_of_lt ht.1)
      have hR'_pos_a : 0 < R7' a := R7'_pos ha1
      have hw_ge : wa_lo ≤ w7 t := le_trans hwa_le (w7_mono (le_of_lt ha1) (le_of_lt ht.1))
      have hw4_ge : wa_lo ^ (4 : ℕ) ≤ (w7 t) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hwa_pos) hw_ge 4
      have hH'_le : H7' t ≤ H7'_pos b - H7'_neg a := by
        rw [H7'_eq_sub]
        linarith [H7'_pos_mono ht0 (le_of_lt ht.2), H7'_neg_mono ha0 (le_of_lt ht.1)]
      have hmul : 5 * R7 t * H7' t < (103 : ℝ) / 10 * R7' t * (w7 t) ^ (4 : ℕ) := by
        have h1 : 5 * R7 t * H7' t ≤ 5 * R7 b * (H7'_pos b - H7'_neg a) := by
          have hstep1 : 5 * R7 t * H7' t ≤ 5 * R7 t * (H7'_pos b - H7'_neg a) :=
            mul_le_mul_of_nonneg_left hH'_le (by linarith)
          have hstep2 : 5 * R7 t * (H7'_pos b - H7'_neg a) ≤ 5 * R7 b * (H7'_pos b - H7'_neg a) :=
            mul_le_mul_of_nonneg_right (by linarith) hHp_pos
          exact le_trans hstep1 hstep2
        have h2 : (103 : ℝ) / 10 * R7' a * wa_lo ^ (4 : ℕ) ≤ (103 : ℝ) / 10 * R7' t * (w7 t) ^ (4 : ℕ) :=
          mul_le_mul (by linarith) hw4_ge (pow_nonneg (le_of_lt hwa_pos) 4) (by linarith)
        linarith
      have hdiv : 5 * R7 t * (H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ)) < 0 := by
        have hid : 5 * R7 t * (H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ)) =
            5 * R7 t * H7' t - (103 : ℝ) / 10 * R7' t * (w7 t) ^ (4 : ℕ) := by
          field_simp [ne_of_gt hRt]; ring
        linarith
      nlinarith)
  exact ⟨t, ht, hGt, det_curve_ON_ne_zero (lt_trans ha1 ht.1) hGt hG'ne⟩

/-- Certify an ON off-diagonal root in `(a, b)` where `G7(a) < 0 < G7(b)` and `G7' > 0` on `(a, b)`. -/
lemma certify_ON_root_pos {a b wa_lo wb_hi : ℝ}
    (ha1 : 1 < a) (hab : a < b)
    (hwa_pos : 0 < wa_lo) (hwb_pos : 0 < wb_hi)
    (hwa : wa_lo ^ (5 : ℕ) ≤ R7 a) (hwb : R7 b ≤ wb_hi ^ (5 : ℕ))
    (hGa : H7 a < (103 : ℝ) / 40 * wa_lo ^ (4 : ℕ))
    (hGb : (103 : ℝ) / 40 * wb_hi ^ (4 : ℕ) < H7 b)
    (hHp_pos : 0 ≤ H7'_pos a - H7'_neg b)
    (hd : (103 : ℝ) / 10 * R7' b * wb_hi ^ (4 : ℕ) < 5 * R7 a * (H7'_pos a - H7'_neg b)) :
    ∃ t ∈ Set.Ioo a b, G7 t = 0 ∧
      L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
      L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have hb0 : 0 < b := lt_trans ha0 hab
  have hwa_le : wa_lo ≤ w7 a := rpow_ge_of_pow_le (le_of_lt (R7_pos ha0)) (le_of_lt hwa_pos) (by norm_num) hwa
  have hwb_le : w7 b ≤ wb_hi := rpow_le_of_pow_ge (le_of_lt (R7_pos hb0)) (le_of_lt hwb_pos) (by norm_num) hwb
  have hGa' : G7 a < 0 := by
    unfold G7
    have h4 : wa_lo ^ (4 : ℕ) ≤ (w7 a) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hwa_pos) hwa_le 4
    linarith
  have hGb' : 0 < G7 b := by
    unfold G7
    have h4 : (w7 b) ^ (4 : ℕ) ≤ wb_hi ^ (4 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt (w7_pos hb0)) hwb_le 4
    linarith
  obtain ⟨t, ht, hGt, hG'ne⟩ := exists_root_of_sign_change_and_deriv_pos hab
    (continuousOn_G7 ha0) hGa' hGb' (f' := fun t => H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ))
    (fun t ht => by
      have ht0 : 0 < t := lt_trans ha0 ht.1
      have hRt : 0 < R7 t := R7_pos ht0
      have hR_ge : R7 a ≤ R7 t := R7_mono (le_of_lt ha1) (le_of_lt ht.1)
      have hR'_le : R7' t ≤ R7' b := R7'_mono ht0 (le_of_lt ht.2)
      have hR'_pos_t : 0 < R7' t := R7'_pos (lt_trans ha1 ht.1)
      have hw_le : w7 t ≤ wb_hi := le_trans (w7_mono (le_of_lt (lt_trans ha1 ht.1)) (le_of_lt ht.2)) hwb_le
      have hw4_le : (w7 t) ^ (4 : ℕ) ≤ wb_hi ^ (4 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt (w7_pos ht0)) hw_le 4
      have hH'_ge : H7'_pos a - H7'_neg b ≤ H7' t := by
        rw [H7'_eq_sub]
        linarith [H7'_pos_mono ha0 (le_of_lt ht.1), H7'_neg_mono ht0 (le_of_lt ht.2)]
      have hmul : (103 : ℝ) / 10 * R7' t * (w7 t) ^ (4 : ℕ) < 5 * R7 t * H7' t := by
        have h1 : 5 * R7 a * (H7'_pos a - H7'_neg b) ≤ 5 * R7 t * H7' t := by
          have hstep1 : 5 * R7 a * (H7'_pos a - H7'_neg b) ≤ 5 * R7 t * (H7'_pos a - H7'_neg b) :=
            mul_le_mul_of_nonneg_right (by linarith) hHp_pos
          have hstep2 : 5 * R7 t * (H7'_pos a - H7'_neg b) ≤ 5 * R7 t * H7' t :=
            mul_le_mul_of_nonneg_left hH'_ge (by linarith)
          exact le_trans hstep1 hstep2
        have h2 : (103 : ℝ) / 10 * R7' t * (w7 t) ^ (4 : ℕ) ≤ (103 : ℝ) / 10 * R7' b * wb_hi ^ (4 : ℕ) :=
          mul_le_mul (by linarith) hw4_le (pow_nonneg (le_of_lt (w7_pos ht0)) 4) (by linarith)
        linarith
      have hdiv : 0 < 5 * R7 t * (H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ)) := by
        have hid : 5 * R7 t * (H7' t - (103 : ℝ) / 50 * (R7' t / R7 t) * (w7 t) ^ (4 : ℕ)) =
            5 * R7 t * H7' t - (103 : ℝ) / 10 * R7' t * (w7 t) ^ (4 : ℕ) := by
          field_simp [ne_of_gt hRt]; ring
        linarith
      nlinarith)
  exact ⟨t, ht, hGt, det_curve_ON_ne_zero (lt_trans ha1 ht.1) hGt hG'ne⟩

/-! ## Section 6: Exact Certification of All 7 ON Roots & All 3 OFF Roots -/

lemma on_offdiag_root1 :
    ∃ t ∈ Set.Ioo ((259 : ℝ) / 200) ((162 : ℝ) / 125), G7 t = 0 ∧
      L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
      L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  refine certify_ON_root_neg (wa_lo := (429047 : ℝ) / 250000)
    (wa_hi := (1716189 : ℝ) / 1000000) (wb_lo := (1717331 : ℝ) / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R7; norm_num
  · unfold R7; norm_num
  · unfold R7; norm_num
  · unfold H7; norm_num
  · unfold H7; norm_num
  · unfold H7'_pos H7'_neg; norm_num
  · unfold R7 R7' H7'_pos H7'_neg; norm_num

lemma on_offdiag_root2 :
    ∃ t ∈ Set.Ioo ((927 : ℝ) / 500) ((371 : ℝ) / 200), G7 t = 0 ∧
      L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
      L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  refine certify_ON_root_pos (wa_lo := (508441 : ℝ) / 200000) (wb_hi := (2543901 : ℝ) / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R7; norm_num
  · unfold R7; norm_num
  · unfold H7; norm_num
  · unfold H7; norm_num
  · unfold H7'_pos H7'_neg; norm_num
  · unfold R7 R7' H7'_pos H7'_neg; norm_num

lemma on_offdiag_root3 :
    ∃ t ∈ Set.Ioo ((111 : ℝ) / 40) ((347 : ℝ) / 125), G7 t = 0 ∧
      L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
      L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  refine certify_ON_root_neg (wa_lo := (4291907 : ℝ) / 1000000)
    (wa_hi := (1072977 : ℝ) / 250000) (wb_lo := (214699 : ℝ) / 50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold R7; norm_num
  · unfold R7; norm_num
  · unfold R7; norm_num
  · unfold H7; norm_num
  · unfold H7; norm_num
  · unfold H7'_pos H7'_neg; norm_num
  · unfold R7 R7' H7'_pos H7'_neg; norm_num

lemma on_diag_root :
    ∃ w ∈ Set.Ioo ((149 : ℝ) / 100) ((3 : ℝ) / 2),
      F1 (-(103 : ℝ) / 40) w w = 0 ∧ F2 w w = 0 ∧
      L11 w w * L22 w w - L12 w w * L21 w w ≠ 0 := by
  let P : ℝ → ℝ := fun w => 2 * w ^ (5 : ℕ) - (103 : ℝ) / 40 * w ^ (4 : ℕ) - (21 : ℝ) / 10
  have hcont : ContinuousOn P (Set.Icc ((149 : ℝ) / 100) ((3 : ℝ) / 2)) :=
    (by fun_prop : Continuous P).continuousOn
  have ha : P ((149 : ℝ) / 100) < 0 := by simp only [P]; norm_num
  have hb : 0 < P ((3 : ℝ) / 2) := by simp only [P]; norm_num
  obtain ⟨w, hw, hPw⟩ := intermediate_value_Ioo (by norm_num) hcont ⟨ha, hb⟩
  have hw0 : 0 < w := by linarith [hw.1]
  have hwne : w ≠ 0 := ne_of_gt hw0
  have hm : w ^ (-6 : ℤ) * w ^ (2 : ℤ) = w ^ (-4 : ℤ) := by rw [← zpow_add₀ hwne]; norm_num
  have hm' : w ^ (2 : ℤ) * w ^ (-6 : ℤ) = w ^ (-4 : ℤ) := by rw [← zpow_add₀ hwne]; norm_num
  have hinv : w ^ (4 : ℕ) * w ^ (-4 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hwne]; simp
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · have hmul : w ^ (4 : ℕ) * F1 (-(103 : ℝ) / 40) w w = P w := by
      unfold F1; simp only [P]
      rw [hm, hm']
      calc w ^ (4 : ℕ) * (-(103 : ℝ) / 40 + w + w - (21 : ℝ) / 20 * (w ^ (-4 : ℤ) + w ^ (-4 : ℤ)))
          = 2 * w ^ (5 : ℕ) - (103 : ℝ) / 40 * w ^ (4 : ℕ) - (21 : ℝ) / 10 * (w ^ (4 : ℕ) * w ^ (-4 : ℤ)) := by ring
        _ = 2 * w ^ (5 : ℕ) - (103 : ℝ) / 40 * w ^ (4 : ℕ) - (21 : ℝ) / 10 := by rw [hinv, mul_one]
    rw [hPw] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hwne)
  · unfold F2; rw [hm, hm']; ring
  · refine det_ne_zero_of_sym_diag (by unfold L11 L12; rw [hm, hm']; ring)
      (by unfold L21 L22; rw [hm, hm']; ring) ?_ ?_
    · -- w^4 * L11(w, w) = w^5 + (21/5) > 0!
      have hmul : w ^ (4 : ℕ) * L11 w w = w ^ (5 : ℕ) + (21 : ℝ) / 5 := by
        unfold L11; rw [hm, hm']
        calc w ^ (4 : ℕ) * (w - (21 : ℝ) / 20 * ((-6 : ℝ) * w ^ (-4 : ℤ) + 2 * w ^ (-4 : ℤ)))
            = w ^ (5 : ℕ) + (21 : ℝ) / 5 * (w ^ (4 : ℕ) * w ^ (-4 : ℤ)) := by ring
          _ = w ^ (5 : ℕ) + (21 : ℝ) / 5 := by rw [hinv, mul_one]
      intro h0
      rw [h0, mul_zero] at hmul
      have : 0 < w ^ (5 : ℕ) := pow_pos hw0 5
      linarith
    · -- w^4 * L21(w, w) = w^5 - 8 < 0 since w < 3/2 => w^5 < 7.6 < 8!
      have hmul : w ^ (4 : ℕ) * L21 w w = w ^ (5 : ℕ) - 8 := by
        unfold L21; rw [hm, hm']
        calc w ^ (4 : ℕ) * (w + ((-6 : ℝ) * w ^ (-4 : ℤ) - 2 * w ^ (-4 : ℤ)))
            = w ^ (5 : ℕ) - 8 * (w ^ (4 : ℕ) * w ^ (-4 : ℤ)) := by ring
          _ = w ^ (5 : ℕ) - 8 := by rw [hinv, mul_one]
      intro h0
      rw [h0, mul_zero] at hmul
      have h5 : w ^ (5 : ℕ) < ((3 : ℝ) / 2) ^ (5 : ℕ) := pow_lt_pow_left₀ hw.2 (le_of_lt hw0) (by norm_num)
      norm_num at h5
      linarith

lemma off_offdiag_root :
    ∃ t ∈ Set.Ioo ((63 : ℝ) / 10) ((13 : ℝ) / 2), H7 t = 0 ∧
      L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
      L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0 := by
  have ha : 0 < H7 ((63 : ℝ) / 10) := by unfold H7; norm_num
  have hb : H7 ((13 : ℝ) / 2) < 0 := by unfold H7; norm_num
  have hd_bnd : H7'_pos ((13 : ℝ) / 2) - H7'_neg ((63 : ℝ) / 10) < 0 := by
    unfold H7'_pos H7'_neg; norm_num
  obtain ⟨t, ht, hHt, hH'ne⟩ := exists_root_of_sign_change_and_deriv_neg (by norm_num)
    (continuousOn_H7 (by norm_num)) ha hb (f' := H7')
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [H7'_eq_sub]
      linarith [H7'_pos_mono ht0 (le_of_lt ht.2), H7'_neg_mono (by norm_num) (le_of_lt ht.1)])
  exact ⟨t, ht, hHt, det_curve_OFF_ne_zero (by linarith [ht.1]) hHt hH'ne⟩

lemma off_diag_root :
    ∃ w : ℝ, 0 < w ∧ F1 0 w w = 0 ∧ F2 w w = 0 ∧
      L11 w w * L22 w w - L12 w w * L21 w w ≠ 0 := by
  let w : ℝ := ((21 : ℝ) / 20) ^ ((1 : ℝ) / 5)
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  have hwne : w ≠ 0 := ne_of_gt hw0
  have hw5 : w ^ (5 : ℕ) = (21 : ℝ) / 20 := rpow_one_div_pow_self (by norm_num) (by norm_num)
  have hm : w ^ (-6 : ℤ) * w ^ (2 : ℤ) = w ^ (-4 : ℤ) := by rw [← zpow_add₀ hwne]; norm_num
  have hm' : w ^ (2 : ℤ) * w ^ (-6 : ℤ) = w ^ (-4 : ℤ) := by rw [← zpow_add₀ hwne]; norm_num
  have hinv : w ^ (4 : ℕ) * w ^ (-4 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hwne]; simp
  refine ⟨w, hw0, ?_, ?_, ?_⟩
  · have hmul : w ^ (4 : ℕ) * F1 0 w w = 0 := by
      unfold F1; rw [hm, hm']
      calc w ^ (4 : ℕ) * (0 + w + w - (21 : ℝ) / 20 * (w ^ (-4 : ℤ) + w ^ (-4 : ℤ)))
          = 2 * w ^ (5 : ℕ) - (21 : ℝ) / 10 * (w ^ (4 : ℕ) * w ^ (-4 : ℤ)) := by ring
        _ = 2 * ((21 : ℝ) / 20) - (21 : ℝ) / 10 * 1 := by rw [hw5, hinv]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hwne)
  · unfold F2; rw [hm, hm']; ring
  · refine det_ne_zero_of_sym_diag (by unfold L11 L12; rw [hm, hm']; ring)
      (by unfold L21 L22; rw [hm, hm']; ring) ?_ ?_
    · have hmul : w ^ (4 : ℕ) * L11 w w = (21 : ℝ) / 20 + (21 : ℝ) / 5 := by
        unfold L11; rw [hm, hm']
        calc w ^ (4 : ℕ) * (w - (21 : ℝ) / 20 * ((-6 : ℝ) * w ^ (-4 : ℤ) + 2 * w ^ (-4 : ℤ)))
            = w ^ (5 : ℕ) + (21 : ℝ) / 5 * (w ^ (4 : ℕ) * w ^ (-4 : ℤ)) := by ring
          _ = (21 : ℝ) / 20 + (21 : ℝ) / 5 := by rw [hw5, hinv, mul_one]
      intro h0; rw [h0, mul_zero] at hmul; linarith
    · have hmul : w ^ (4 : ℕ) * L21 w w = (21 : ℝ) / 20 - 8 := by
        unfold L21; rw [hm, hm']
        calc w ^ (4 : ℕ) * (w + ((-6 : ℝ) * w ^ (-4 : ℤ) - 2 * w ^ (-4 : ℤ)))
            = w ^ (5 : ℕ) - 8 * (w ^ (4 : ℕ) * w ^ (-4 : ℤ)) := by ring
          _ = (21 : ℝ) / 20 - 8 := by rw [hw5, hinv, mul_one]
      intro h0; rw [h0, mul_zero] at hmul; linarith

/-! ## Section 7: Assembly of `SwitchableSystem 2 2 7 3` & Immediate Corollaries -/

private lemma ratio_of_curve {t : ℝ} (ht : 0 < t) :
    (w7 t * t) / (w7 t / t) = t ^ (2 : ℕ) := by
  have hwne : w7 t ≠ 0 := ne_of_gt (w7_pos ht)
  have htne : t ≠ 0 := ne_of_gt ht
  field_simp [hwne, htne]

private lemma ratio_of_curve_swap {t : ℝ} (ht : 0 < t) :
    (w7 t / t) / (w7 t * t) = (t ^ (2 : ℕ))⁻¹ := by
  have hwne : w7 t ≠ 0 := ne_of_gt (w7_pos ht)
  have htne : t ≠ 0 := ne_of_gt ht
  field_simp [hwne, htne]

end WitnessB22

/-- **Main Theorem (Witness 1):** Elementary, zero-tropical, 100% pure Lean 4 proof of
    `SwitchableSystem 2 2 7 3` (7 nondegenerate positive roots ON, 3 OFF). -/
theorem switchable_B22_7_3 : SwitchableSystem 2 2 7 3 := by
  open WitnessB22 in
  refine ⟨sysB22, suppON, eStar, ?_, ?_, ?_, ?_, suppON_card_le, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Finset.Subset.rfl
    · intro α hα
      simp only [sysB22] at hα
      rw [if_neg (by decide)] at hα
      simp only [poly2, suppOFF, suppON, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
      tauto
  · rw [← e0_eq_zero]; simp [suppON]
  · simp [suppON]
  · rw [← e0_eq_zero]; exact e_ne_0s.symm
  · -- ON state: 7 distinct nondegenerate positive roots, strictly ordered by x / y!
    obtain ⟨t1, ht1, hG1, hD1⟩ := on_offdiag_root1
    obtain ⟨t2, ht2, hG2, hD2⟩ := on_offdiag_root2
    obtain ⟨t3, ht3, hG3, hD3⟩ := on_offdiag_root3
    obtain ⟨wd, hwd, hFd1, hFd2, hDd⟩ := on_diag_root
    have ht1_1 : 1 < t1 := by linarith [ht1.1]
    have ht2_1 : 1 < t2 := by linarith [ht2.1]
    have ht3_1 : 1 < t3 := by linarith [ht3.1]
    have h12 : t1 < t2 := by linarith [ht1.2, ht2.1]
    have h23 : t2 < t3 := by linarith [ht2.2, ht3.1]
    have hwd0 : 0 < wd := by linarith [hwd.1]
    let roots : Fin 7 → (Fin 2 → ℝ) := fun i =>
      match i.1 with
      | 0 => ![w7 t3 / t3, w7 t3 * t3]
      | 1 => ![w7 t2 / t2, w7 t2 * t2]
      | 2 => ![w7 t1 / t1, w7 t1 * t1]
      | 3 => ![wd, wd]
      | 4 => ![w7 t1 * t1, w7 t1 / t1]
      | 5 => ![w7 t2 * t2, w7 t2 / t2]
      | _ => ![w7 t3 * t3, w7 t3 / t3]
    refine ⟨roots, ?_, ?_⟩
    · -- Prove injectivity via strict monotonicity of the ratio `p 0 / p 1`!
      have hmono : StrictMono (fun i : Fin 7 => roots i 0 / roots i 1) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        · change (w7 t3 / t3) / (w7 t3 * t3) < (w7 t2 / t2) / (w7 t2 * t2)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one ht3_1),
              ratio_of_curve_swap (lt_trans zero_lt_one ht2_1)]
          exact inv_strictAnti₀ (by nlinarith) (by nlinarith)
        · change (w7 t2 / t2) / (w7 t2 * t2) < (w7 t1 / t1) / (w7 t1 * t1)
          rw [ratio_of_curve_swap (lt_trans zero_lt_one ht2_1),
              ratio_of_curve_swap (lt_trans zero_lt_one ht1_1)]
          exact inv_strictAnti₀ (by nlinarith) (by nlinarith)
        · change (w7 t1 / t1) / (w7 t1 * t1) < wd / wd
          rw [ratio_of_curve_swap (lt_trans zero_lt_one ht1_1), div_self (ne_of_gt hwd0)]
          exact inv_lt_one_of_one_lt₀ (by nlinarith)
        · change wd / wd < (w7 t1 * t1) / (w7 t1 / t1)
          rw [div_self (ne_of_gt hwd0), ratio_of_curve (lt_trans zero_lt_one ht1_1)]
          nlinarith
        · change (w7 t1 * t1) / (w7 t1 / t1) < (w7 t2 * t2) / (w7 t2 / t2)
          rw [ratio_of_curve (lt_trans zero_lt_one ht1_1),
              ratio_of_curve (lt_trans zero_lt_one ht2_1)]
          nlinarith
        · change (w7 t2 * t2) / (w7 t2 / t2) < (w7 t3 * t3) / (w7 t3 / t3)
          rw [ratio_of_curve (lt_trans zero_lt_one ht2_1),
              ratio_of_curve (lt_trans zero_lt_one ht3_1)]
          nlinarith
      intro i j hij
      exact hmono.injective (by simp only [hij])
    · have mk_pair : ∀ {t : ℝ}, 1 < t → G7 t = 0 →
          (L11 (w7 t * t) (w7 t / t) * L22 (w7 t * t) (w7 t / t) -
           L12 (w7 t * t) (w7 t / t) * L21 (w7 t * t) (w7 t / t) ≠ 0) →
          IsNondegenPosLaurentRoot sysB22 ![w7 t * t, w7 t / t] ∧
          IsNondegenPosLaurentRoot sysB22 ![w7 t / t, w7 t * t] := by
        intro t ht hG hD
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        have hw0 : 0 < w7 t := w7_pos ht0
        have hF1 : F1 (-(103 : ℝ) / 40) (w7 t * t) (w7 t / t) = 0 := by
          have h := F1_curve_eq ht0; rw [hG] at h
          exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 (ne_of_gt hw0))
        have hF2 := F2_curve_eq_zero ht0
        refine ⟨isRoot_ON (mul_pos hw0 ht0) (div_pos hw0 ht0) hF1 hF2 hD,
          isRoot_ON (div_pos hw0 ht0) (mul_pos hw0 ht0) ?_ ?_ ?_⟩
        · rw [F1_swap]; exact hF1
        · rw [F2_swap, hF2, neg_zero]
        · rw [det_swap]; exact hD
      have hp1 := mk_pair ht1_1 hG1 hD1
      have hp2 := mk_pair ht2_1 hG2 hD2
      have hp3 := mk_pair ht3_1 hG3 hD3
      have hpd : IsNondegenPosLaurentRoot sysB22 ![wd, wd] :=
        isRoot_ON hwd0 hwd0 hFd1 hFd2 hDd
      intro r
      fin_cases r
      · exact hp3.2
      · exact hp2.2
      · exact hp1.2
      · exact hpd
      · exact hp1.1
      · exact hp2.1
      · exact hp3.1
  · -- OFF state: 3 distinct nondegenerate positive roots, strictly ordered by x / y!
    obtain ⟨t_off, ht_off, hHo, hDo⟩ := off_offdiag_root
    obtain ⟨wo, hwo0, hFo1, hFo2, hDwo⟩ := off_diag_root
    have hto_1 : 1 < t_off := by linarith [ht_off.1]
    have hto_0 : 0 < t_off := lt_trans zero_lt_one hto_1
    have hwo_c : 0 < w7 t_off := w7_pos hto_0
    have hF1_o : F1 0 (w7 t_off * t_off) (w7 t_off / t_off) = 0 := by
      have h := F1_off_curve_eq hto_0; rw [hHo] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 (ne_of_gt hwo_c))
    have hF2_o := F2_curve_eq_zero hto_0
    let rootsOff : Fin 3 → (Fin 2 → ℝ) := fun i =>
      match i.1 with
      | 0 => ![w7 t_off / t_off, w7 t_off * t_off]
      | 1 => ![wo, wo]
      | _ => ![w7 t_off * t_off, w7 t_off / t_off]
    refine ⟨rootsOff, ?_, ?_⟩
    · have hmono : StrictMono (fun i : Fin 3 => rootsOff i 0 / rootsOff i 1) := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        · change (w7 t_off / t_off) / (w7 t_off * t_off) < wo / wo
          rw [ratio_of_curve_swap hto_0, div_self (ne_of_gt hwo0)]
          exact inv_lt_one_of_one_lt₀ (by nlinarith)
        · change wo / wo < (w7 t_off * t_off) / (w7 t_off / t_off)
          rw [div_self (ne_of_gt hwo0), ratio_of_curve hto_0]
          nlinarith
      intro i j hij
      exact hmono.injective (by simp only [hij])
    · intro r
      fin_cases r
      · refine isRoot_OFF (div_pos hwo_c hto_0) (mul_pos hwo_c hto_0) ?_ ?_ ?_
        · rw [F1_swap]; exact hF1_o
        · rw [F2_swap, hF2_o, neg_zero]
        · rw [det_swap]; exact hDo
      · exact isRoot_OFF hwo0 hwo0 hFo1 hFo2 hDwo
      · exact isRoot_OFF (mul_pos hwo_c hto_0) (div_pos hwo_c hto_0) hF1_o hF2_o hDo

/-- Pure Lean 4.36.0 elementary proof of El Hilany's bound `B(2, 2) ≥ 7` (zero tropical geometry). -/
theorem bound_B22_ge_7 : AttainsFewnomialBound 2 2 7 :=
  switchable_B22_7_3.toSparseSystem

/-- `d = 1` Monomial-Switching lift of `switchable_B22_7_3`: `B(3, 2) ≥ 7 + 3 = 10`. -/
theorem switchable_B32_10_3 : SwitchableSystem 3 2 10 3 := by
  simpa using switchable_B22_7_3.lift 1 (by norm_num)

theorem bound_B32_ge_10 : AttainsFewnomialBound 3 2 10 :=
  switchable_B32_10_3.toSparseSystem

/-- `d = 2` Monomial-Switching lift of `switchable_B22_7_3`: `B(3, 3) ≥ 2 * 7 + 3 = 17`
    (strictly beating previous records `14` and `15`). -/
theorem switchable_B33_17_10 : SwitchableSystem 3 3 17 10 := by
  simpa using switchable_B22_7_3.lift 2 (by norm_num)

theorem bound_B33_ge_17 : AttainsFewnomialBound 3 3 17 :=
  switchable_B33_17_10.toSparseSystem

end DiagonalFewnomial
