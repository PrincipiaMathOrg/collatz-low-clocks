import Collatz.Ledger.RankGap

/-!
# A finite maximum bound for weighted rank phases

The state vectors are real, so rational phases are included. The recurrence,
forcing bound and positive eigenvalue gap are explicit hypotheses.
-/

namespace CollatzConjecture.RankMaximum

open RankLift

theorem finite_maximum_bound {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (g f : ι → ℝ) (lam C : ℝ)
    (hlam : 3 < lam) (hrec : ∀ i, lam * g (σ i) = 3 * g i + f i)
    (hf : ∀ i, f i ≤ C) :
    ∀ i, g i ≤ C / (lam - 3) := by
  classical
  intro i
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) g
    ⟨i, Finset.mem_univ i⟩
  have hprev : g (σ.symm j) ≤ g j := hmax _ (Finset.mem_univ _)
  have he := hrec (σ.symm j)
  simp only [Equiv.apply_symm_apply] at he
  have hfprev := hf (σ.symm j)
  have hbound : g j ≤ C / (lam - 3) := by
    apply (le_div_iff₀ (by linarith : 0 < lam - 3)).mpr
    nlinarith
  exact (hmax i (Finset.mem_univ i)).trans hbound

theorem dyadic_weight_bounds {k : ℕ} {ω : ℝ} (hw : 1 < ω)
    (hω : ω ^ (k + 1) = 2) (r : Fin (k + 1)) :
    1 ≤ ω ^ r.val ∧ ω ^ r.val ≤ 2 := by
  constructor
  · exact one_le_pow₀ hw.le
  · calc
      ω ^ r.val ≤ ω ^ (k + 1) := pow_le_pow_right₀ hw.le (Nat.le_of_lt r.isLt)
      _ = 2 := hω

/-- The real rank recurrence calibrated by the verified geometric weights. -/
theorem weighted_rank_bound {k s : ℕ} (G F : Fin (k + 1) → ℝ)
    (A : ℝ) (hA : 0 ≤ A) {ω : ℝ} (hw : 1 < ω)
    (hω : ω ^ (k + 1) = 2) (hgap : 3 < ω ^ s)
    (hrec : ∀ r, (2 : ℝ) ^ wrap k s r * G (predecessor k s r) = 3 * G r + F r)
    (hF : ∀ r, F r ≤ A) :
    ∀ r, ω ^ r.val * G r ≤ 2 * A / (ω ^ s - 3) := by
  let g : Fin (k + 1) → ℝ := fun r => ω ^ r.val * G r
  let f : Fin (k + 1) → ℝ := fun r => ω ^ r.val * F r
  have hcalrec : ∀ r, ω ^ s * g (predecessor k s r) = 3 * g r + f r := by
    intro r
    dsimp [g, f]
    have hcal := RankGap.transport_calibration k s hω r
    push_cast at hcal
    calc
      ω ^ s * (ω ^ (predecessor k s r).val * G (predecessor k s r)) =
          (ω ^ r.val * (2 : ℝ) ^ wrap k s r) * G (predecessor k s r) := by
            rw [hcal]
            ring
      _ = ω ^ r.val * (3 * G r + F r) := by rw [mul_assoc, hrec r]
      _ = 3 * (ω ^ r.val * G r) + ω ^ r.val * F r := by ring
  have hforce : ∀ r, f r ≤ 2 * A := by
    intro r
    dsimp [f]
    have hwpos : 0 < ω := by linarith
    calc
      ω ^ r.val * F r ≤ ω ^ r.val * A :=
        mul_le_mul_of_nonneg_left (hF r) (pow_nonneg hwpos.le _)
      _ ≤ 2 * A := mul_le_mul_of_nonneg_right (dyadic_weight_bounds hw hω r).2 hA
  exact finite_maximum_bound (predecessor k s) g f (ω ^ s) (2 * A) hgap hcalrec hforce

/-- Binary normalized forcing bounds every nonnegative real phase, including
the rational phases used by the periodic-rank counting comparison. -/
theorem binary_rank_phase_bound {k s : ℕ} (F x : Fin (k + 1) → ℝ)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) (hgap : 3 < ω ^ s)
    (hF : ∀ r, 1 ≤ F r ∧ F r ≤ 2) (hx : ∀ r, 0 ≤ x r)
    (hrec : ∀ r, (2 : ℝ) ^ wrap k s r *
      (F (predecessor k s r) * x (predecessor k s r)) =
        3 * (F r * x r) + F r) :
    ∀ r, x r ≤ 4 / (ω ^ s - 3) := by
  have hb := weighted_rank_bound (fun r => F r * x r) F 2 (by norm_num)
    hw hω hgap hrec (fun r => (hF r).2)
  intro r
  have hweight : 1 ≤ ω ^ r.val * F r := by
    have hpow := (dyadic_weight_bounds hw hω r).1
    have hnonneg : 0 ≤ ω ^ r.val := by linarith
    simpa using mul_le_mul hpow (hF r).1 (by norm_num : (0 : ℝ) ≤ 1) hnonneg
  have hdom : x r ≤ ω ^ r.val * (F r * x r) := by
    calc
      x r = 1 * x r := by ring
      _ ≤ (ω ^ r.val * F r) * x r := mul_le_mul_of_nonneg_right hweight (hx r)
      _ = ω ^ r.val * (F r * x r) := by ring
  have hbound : ω ^ r.val * (F r * x r) ≤ 4 / (ω ^ s - 3) := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using hb r
  exact hdom.trans hbound

#print axioms finite_maximum_bound
#print axioms dyadic_weight_bounds
#print axioms weighted_rank_bound
#print axioms binary_rank_phase_bound

end CollatzConjecture.RankMaximum
