import Collatz.Ledger.ATGDigitBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rational rank of the ordered interpolation

Share the low column monomials across all blocks. The remaining terms
have low row degree and use one copy of the row monomials per block.
-/

namespace CollatzConjecture.ATGDigitRank
noncomputable section

open Finset ATGDigitBasis ATGCopiedParity

variable {m : ℕ}

abbrev Low (m D : ℕ) := {u : Bits m // 2 * degree u ≤ D}
abbrev High (m D : ℕ) := {u : Bits m // ¬ 2 * degree u ≤ D}

def columnCoef (F : Word m → ℤ) (D : ℕ) (a : Bits m) (v : Low m D) : ℤ :=
  ∑ u, poly F D u v * mono u a

def rowCoef (F : Word m → ℤ) (D : ℕ) (u : Low m D) (j : Bits m) : ℤ :=
  ∑ v : High m D, poly F D u v * mono v j

theorem split_degree (F : Word m → ℤ) (D : ℕ) (a j : Bits m) :
    approx F D a j =
      (∑ v : Low m D, columnCoef F D a v * mono v j) +
        ∑ u : Low m D, mono u a * rowCoef F D u j := by
  rw [expand, sum_comm, ← Fintype.sum_subtype_add_sum_subtype (fun v => 2 * degree v ≤ D)]
  congr 1
  · simp only [columnCoef, sum_mul]
  rw [sum_comm, ← Fintype.sum_subtype_add_sum_subtype (fun u => 2 * degree u ≤ D)]
  have zero : (∑ u : High m D, ∑ v : High m D,
      poly F D u v * mono u a * mono v j) = 0 := by
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    have hu := u.property
    have hv := v.property
    rw [poly_support _ _ _ _ (by omega), zero_mul, zero_mul]
  rw [zero, add_zero]
  apply sum_congr rfl
  intro u _
  rw [rowCoef, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

/-- Arbitrary row and column indexing, including repeated addresses. -/
theorem rank {I J B : Type} [Fintype J] [Fintype B] [DecidableEq B]
    (F : B → Word m → ℤ) (D : ℕ) (b : I → B) (a : I → Bits m) (j : J → Bits m) :
    (rational (fun i c => approx (F (b i)) D (a i) (j c))).rank ≤
      (1 + Fintype.card B) * Fintype.card (Low m D) := by
  let U : Matrix I (Low m D ⊕ (B × Low m D)) ℚ := Matrix.of fun i t =>
    Sum.elim (fun v => (columnCoef (F (b i)) D (a i) v : ℚ))
      (fun p => if p.1 = b i then (mono p.2 (a i) : ℚ) else 0) t
  let V : Matrix (Low m D ⊕ (B × Low m D)) J ℚ := Matrix.of fun t c =>
    Sum.elim (fun v : Low m D => (mono v (j c) : ℚ))
      (fun p : B × Low m D => (rowCoef (F p.1) D p.2 (j c) : ℚ)) t
  have h : rational (fun i c => approx (F (b i)) D (a i) (j c)) = U * V := by
    ext i c
    simp only [rational, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, U, V, split_degree, Int.cast_add, Int.cast_sum, Int.cast_mul]
    congr 1
    rw [Fintype.sum_prod_type_right]
    simp [ite_mul]
  rw [h]
  refine (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans ?_)
  rw [Fintype.card_sum, Fintype.card_prod, add_mul, one_mul]

/-- Exponential moment on the entire binary cube. -/
theorem moment (m : ℕ) (x : ℝ) :
    (∑ u : Bits m, Real.exp (x * ((m : ℝ) - 2 * degree u))) = (2 * Real.cosh x)^m := by
  let f (i : Fin 2) : ℝ := Real.exp (x * (1 - 2 * i.val))
  have he (u : Bits m) :
      Real.exp (x * ((m : ℝ) - 2 * degree u)) = ∏ i, f (u i) := by
    unfold f degree
    rw [← Real.exp_sum]
    push_cast
    simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  simp_rw [he]
  rw [← Fintype.sum_pow]
  congr 1
  simp [Fin.sum_univ_two, f, Real.cosh_eq]
  ring_nf

set_option maxHeartbeats 500000 in
theorem low_count (m D : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (Fintype.card (Low m D) : ℝ) * Real.exp (x * ((m : ℝ) - D)) ≤
      2^m * Real.exp (m * x^2 / 2) := by
  calc
    _ = ∑ _ : Low m D, Real.exp (x * ((m : ℝ) - D)) := by simp
    _ ≤ ∑ u : Low m D, Real.exp (x * ((m : ℝ) - 2 * degree u.val)) := by
      apply sum_le_sum
      intro u _
      have hu : 2 * (degree u.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast u.property
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hu (m : ℝ)) hx)
    _ ≤ ∑ u : Bits m, Real.exp (x * ((m : ℝ) - 2 * degree u)) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Bits m => 2 * degree u ≤ D)
        (fun u => Real.exp (x * ((m : ℝ) - 2 * degree u)))]
      apply le_add_of_nonneg_right
      apply sum_nonneg
      intro u _
      exact (Real.exp_pos _).le
    _ = 2^m * (Real.cosh x)^m := by rw [moment, mul_pow]
    _ ≤ 2^m * Real.exp (m * x^2 / 2) := by
      rw [mul_div_assoc, Real.exp_nat_mul]
      gcongr

      exact Real.cosh_le_exp_half_sq _

/-- A four-square-root margin makes even the sum of 33 copies fit. -/
theorem budget {D : ℕ} (hm : 0 < m) (h : (D : ℝ) + 4 * Real.sqrt m ≤ m) :
    16 * (33 * Fintype.card (Low m D)) ≤ 2^m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr := Real.sqrt_pos_of_pos hm'
  have hr2 := Real.sq_sqrt hm'.le
  let x := 4 / Real.sqrt m
  have h1 : 16 ≤ x * ((m : ℝ) - D) := by
    rw [show (16:ℝ) = x * (4 * Real.sqrt m) by unfold x; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold x; positivity)
  have h2 : m * x^2 / 2 = (8:ℝ) := by
    unfold x
    rw [div_pow, hr2]
    field_simp
    ring
  have h3 : (528:ℝ) ≤ Real.exp 8 := by
    calc
      _ ≤ (5/2:ℝ) ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h4 := low_count m D x (by unfold x; positivity)
  rw [h2] at h4
  have hh : (16:ℝ) * (33 * Fintype.card (Low m D)) ≤ 2^m := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos 8)
    calc
      _ = (Fintype.card (Low m D) : ℝ) * (528 * Real.exp 8) := by ring
      _ ≤ (Fintype.card (Low m D) : ℝ) * (Real.exp 8 * Real.exp 8) := by gcongr
      _ = (Fintype.card (Low m D) : ℝ) * Real.exp 16 := by norm_num [← Real.exp_add]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (Nat.cast_nonneg _)).trans h4
  exact_mod_cast hh

end
end CollatzConjecture.ATGDigitRank

#print axioms CollatzConjecture.ATGDigitRank.split_degree
#print axioms CollatzConjecture.ATGDigitRank.rank
#print axioms CollatzConjecture.ATGDigitRank.moment
#print axioms CollatzConjecture.ATGDigitRank.low_count
#print axioms CollatzConjecture.ATGDigitRank.budget
