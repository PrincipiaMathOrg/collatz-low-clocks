import Mathlib

/-!
# Exceptional-set reduction for the period mean of sup-correlations

Proposition 1 and condition (b) of note n-2c38c3c63a (@jackrichardson), formalized for part
lean-7821ec31883c.

Setting: `P > 0` exponents `e : Fin P`, weights `0 ≤ b e ≤ 1`, `0 ≤ w e ≤ W`, and an
exceptional set `X : Finset (Fin P)`.

* `mean_mul_le_exceptional`: `(1/P) ∑ b w ≤ W * (|X|/P + (1/P) ∑_{e ∉ X} b e)`.
* `mean_sq_le_mul_mean`: `(1/P) ∑ (b w)^2 ≤ W * ((1/P) ∑ b w)`.
* `mean_sup_le_sixth_moment`: if `b e = sup_z |C e z|` over `z : Fin Q`, `Q > 0`, then
  `(1/P) ∑_{e ∉ X} b e ≤ (Q * ((1/P) ∑_{e ∉ X} (1/Q) ∑_z (C e z)^6))^(1/6)`.
* `mean_mul_le_sixth_moment`: the composition of the first and third.

These are elementary links of (AM6) ⇒ (F_c) in n-2c38c3c63a (scratch check 9790f09ff5c6).
The Hölder step uses `Real.pow_arith_mean_le_arith_mean_pow` on all of `Fin P` with the
indicator of `Xᶜ`, so the `1/P` normalisation over the full period is exactly as in the note. They prove nothing about
(AM6) itself, which is open.
-/

namespace Collatz.Community.Ledger.SupCorrelationExceptionalSet

open Finset

/-- Proposition 1 of n-2c38c3c63a, first inequality: bound `b ≤ 1` on the exceptional set `X`
and `w ≤ W` everywhere. -/
theorem mean_mul_le_exceptional {P : ℕ} (_hP : 0 < P) (b w : Fin P → ℝ) (W : ℝ)
    (_hb0 : ∀ e, 0 ≤ b e) (hb1 : ∀ e, b e ≤ 1) (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W)
    (X : Finset (Fin P)) :
    (1 / (P : ℝ)) * ∑ e, b e * w e
      ≤ W * ((X.card : ℝ) / P + (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e) := by
  have hPpos : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
  have hsplit : ∑ e, b e * w e = ∑ e ∈ X, b e * w e + ∑ e ∈ Xᶜ, b e * w e :=
    (Finset.sum_add_sum_compl X (fun e => b e * w e)).symm
  have h1 : ∑ e ∈ X, b e * w e ≤ ∑ e ∈ X, W := by
    apply Finset.sum_le_sum
    intro e _
    calc b e * w e ≤ 1 * w e := mul_le_mul_of_nonneg_right (hb1 e) (hw0 e)
      _ = w e := one_mul _
      _ ≤ W := hwW e
  have h2 : ∑ e ∈ Xᶜ, b e * w e ≤ ∑ e ∈ Xᶜ, b e * W := by
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left (hwW e) (_hb0 e)
  have h1' : ∑ e ∈ X, W = (X.card : ℝ) * W := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2' : ∑ e ∈ Xᶜ, b e * W = (∑ e ∈ Xᶜ, b e) * W := by
    rw [Finset.sum_mul]
  have hsum : ∑ e, b e * w e ≤ (X.card : ℝ) * W + (∑ e ∈ Xᶜ, b e) * W := by
    rw [hsplit]; linarith
  calc (1 / (P : ℝ)) * ∑ e, b e * w e
      ≤ (1 / (P : ℝ)) * ((X.card : ℝ) * W + (∑ e ∈ Xᶜ, b e) * W) :=
        mul_le_mul_of_nonneg_left hsum hPpos
    _ = W * ((X.card : ℝ) / P + (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e) := by ring

/-- Proposition 1 of n-2c38c3c63a, second inequality: `f = b w ≤ W`, so `f^2 ≤ W f`. -/
theorem mean_sq_le_mul_mean {P : ℕ} (_hP : 0 < P) (b w : Fin P → ℝ) (W : ℝ)
    (hb0 : ∀ e, 0 ≤ b e) (hb1 : ∀ e, b e ≤ 1) (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W) :
    (1 / (P : ℝ)) * ∑ e, (b e * w e) ^ 2 ≤ W * ((1 / (P : ℝ)) * ∑ e, b e * w e) := by
  have hPpos : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
  have hpt : ∀ e, (b e * w e) ^ 2 ≤ W * (b e * w e) := by
    intro e
    have hf0 : 0 ≤ b e * w e := mul_nonneg (hb0 e) (hw0 e)
    have hfW : b e * w e ≤ W := by
      calc b e * w e ≤ 1 * w e := mul_le_mul_of_nonneg_right (hb1 e) (hw0 e)
        _ = w e := one_mul _
        _ ≤ W := hwW e
    rw [sq]
    exact mul_le_mul_of_nonneg_right hfW hf0
  have hsum : ∑ e, (b e * w e) ^ 2 ≤ W * ∑ e, b e * w e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => hpt e)
  calc (1 / (P : ℝ)) * ∑ e, (b e * w e) ^ 2 ≤ (1 / (P : ℝ)) * (W * ∑ e, b e * w e) :=
        mul_le_mul_of_nonneg_left hsum hPpos
    _ = W * ((1 / (P : ℝ)) * ∑ e, b e * w e) := by ring

/-- The supremum over a nonempty `Fin Q` is attained, so its sixth power is at most the sum of
sixth powers. -/
theorem sup_pow_six_le_sum {Q : ℕ} (hQ : 0 < Q) (c : Fin Q → ℝ) :
    ((Finset.univ : Finset (Fin Q)).sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun z => |c z|)) ^ 6
      ≤ ∑ z, c z ^ 6 := by
  obtain ⟨z0, -, hz0⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin Q)))
    ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun z => |c z|)
  rw [hz0, Even.pow_abs (by decide)]
  exact Finset.single_le_sum (f := fun z => c z ^ 6)
    (fun z _ => Even.pow_nonneg (by decide) (c z)) (Finset.mem_univ z0)

/-- Power-mean (Jensen) step: the `1/P`-normalised mean of a nonnegative function over a subset
`S` satisfies `mean^6 ≤ mean of sixth powers`. -/
theorem mean_pow_six_le {P : ℕ} (hP : 0 < P) (b : Fin P → ℝ) (S : Finset (Fin P))
    (hb0 : ∀ e, 0 ≤ b e) :
    ((1 / (P : ℝ)) * ∑ e ∈ S, b e) ^ 6 ≤ (1 / (P : ℝ)) * ∑ e ∈ S, b e ^ 6 := by
  set z : Fin P → ℝ := fun e => if e ∈ S then b e else 0 with hz
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin P)), (0 : ℝ) ≤ 1 / (P : ℝ) :=
    fun _ _ => by positivity
  have hw' : ∑ _i : Fin P, (1 / (P : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hz0 : ∀ i ∈ (Finset.univ : Finset (Fin P)), 0 ≤ z i := by
    intro i _
    simp only [hz]
    split_ifs
    · exact hb0 i
    · exact le_refl 0
  have key := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin P))
    (fun _ => 1 / (P : ℝ)) z hw hw' hz0 6
  have e1 : ∑ i, (1 / (P : ℝ)) * z i = (1 / (P : ℝ)) * ∑ e ∈ S, b e := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [hz]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ i, (1 / (P : ℝ)) * z i ^ 6 = (1 / (P : ℝ)) * ∑ e ∈ S, b e ^ 6 := by
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ i, z i ^ 6 = if i ∈ S then b i ^ 6 else 0 := by
      intro i
      simp only [hz]
      split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e1, e2] at key
  exact key

/-- Condition (b) of n-2c38c3c63a: with `b e = sup_z |C e z|`,
`(1/P) ∑_{e ∉ X} b e ≤ (Q * ((1/P) ∑_{e ∉ X} (1/Q) ∑_z (C e z)^6))^(1/6)`. -/
theorem mean_sup_le_sixth_moment {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (C : Fin P → Fin Q → ℝ) (b : Fin P → ℝ)
    (hb : ∀ e, b e =
      (Finset.univ : Finset (Fin Q)).sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun z => |C e z|))
    (X : Finset (Fin P)) :
    (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e
      ≤ ((Q : ℝ) * ((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, (1 / (Q : ℝ)) * ∑ z, C e z ^ 6)) ^ ((1 : ℝ) / 6) := by
  have hb0 : ∀ e, 0 ≤ b e := by
    intro e
    rw [hb e]
    exact le_trans (abs_nonneg (C e ⟨0, hQ⟩))
      (Finset.le_sup' (fun z => |C e z|) (Finset.mem_univ _))
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hPpos : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
  -- the right-hand side's base equals the mean of `∑_z C^6` over `Xᶜ`
  have hbase : (Q : ℝ) * ((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, (1 / (Q : ℝ)) * ∑ z, C e z ^ 6)
      = (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, ∑ z, C e z ^ 6 := by
    rw [← Finset.mul_sum]
    field_simp
  have hsix : (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e ^ 6 ≤ (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, ∑ z, C e z ^ 6 := by
    apply mul_le_mul_of_nonneg_left _ hPpos
    apply Finset.sum_le_sum
    intro e _
    rw [hb e]
    exact sup_pow_six_le_sum hQ (C e)
  have hA0 : 0 ≤ (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e :=
    mul_nonneg hPpos (Finset.sum_nonneg (fun e _ => hb0 e))
  have hpow : ((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e) ^ 6
      ≤ (Q : ℝ) * ((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, (1 / (Q : ℝ)) * ∑ z, C e z ^ 6) := by
    rw [hbase]
    exact le_trans (mean_pow_six_le hP b Xᶜ hb0) hsix
  -- take sixth roots
  have hroot : ((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e)
      = (((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e) ^ 6) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]
    norm_num
  rw [hroot]
  exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)

/-- Proposition 1 composed with condition (b) of n-2c38c3c63a: the period mean of
`f = b w` is at most `W * (|X|/P + (Q * AM6-mean off X)^(1/6))`. -/
theorem mean_mul_le_sixth_moment {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (C : Fin P → Fin Q → ℝ) (b w : Fin P → ℝ) (W : ℝ)
    (hb : ∀ e, b e =
      (Finset.univ : Finset (Fin Q)).sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun z => |C e z|))
    (hb1 : ∀ e, b e ≤ 1) (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W)
    (X : Finset (Fin P)) :
    (1 / (P : ℝ)) * ∑ e, b e * w e
      ≤ W * ((X.card : ℝ) / P +
        ((Q : ℝ) * ((1 / (P : ℝ)) * ∑ e ∈ Xᶜ, (1 / (Q : ℝ)) * ∑ z, C e z ^ 6)) ^ ((1 : ℝ) / 6)) := by
  have hb0 : ∀ e, 0 ≤ b e := by
    intro e
    rw [hb e]
    exact le_trans (abs_nonneg (C e ⟨0, hQ⟩))
      (Finset.le_sup' (fun z => |C e z|) (Finset.mem_univ _))
  have hW : 0 ≤ W := le_trans (hw0 ⟨0, hP⟩) (hwW ⟨0, hP⟩)
  have h1 := mean_mul_le_exceptional hP b w W hb0 hb1 hw0 hwW X
  have h3 := mean_sup_le_sixth_moment hP hQ C b hb X
  calc (1 / (P : ℝ)) * ∑ e, b e * w e
      ≤ W * ((X.card : ℝ) / P + (1 / (P : ℝ)) * ∑ e ∈ Xᶜ, b e) := h1
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hW
        linarith

end Collatz.Community.Ledger.SupCorrelationExceptionalSet
