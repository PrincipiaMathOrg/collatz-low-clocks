import Collatz.Community.Ledger.PeriodicRankStencil
import Collatz.Community.Ledger.RankDifferenceLogBounds

namespace CollatzConjecture.PeriodicRank

open RankLift RankSign

/-- A certified disjoint stencil on a periodic binary profile bounds the eigenvalue gap.
The integer-state hypothesis is the reason no reduced-denominator-order input is needed here. -/
theorem certified_periodic_stencil_gap {k d q s : ℕ}
    (hdpos : 0 < d) (hd : d < k + 1) (hcop : Nat.Coprime s (k + 1))
    (lo hi : Fin q → ℕ) (R G : Fin (k + 1) → ℤ)
    (hbinary : ∀ r, R r = 0 ∨ R r = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r)
      G (fun r => 1 + R r))
    (hG : ∀ r, 0 < G r)
    (us : List ℕ) (hus : ∀ u ∈ us, 0 < u)
    (hdisjoint : DisjointStages k us (shiftDifference k d (fun z => 1 + R z)))
    (hsum : us.sum < k + 1)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤
      2 * (stencilFactor ω us * (ω ^ d - 1)) := by
  let T := (stencil k us).comp (shiftDifference k d)
  let factor := stencilFactor ω us * (ω ^ d - 1)
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hfactor : 0 < factor :=
    mul_pos (stencilFactor_pos hw us hus) (sub_pos.mpr (one_lt_pow₀ hw hdpos.ne'))
  have hsumw : 0 < ∑ r : Fin (k + 1), ω ^ r.val :=
    Finset.sum_pos (fun r _ => pow_pos hwpos _) Finset.univ_nonempty
  have hF (r : Fin (k + 1)) : 1 ≤ 1 + R r ∧ 1 + R r ≤ 2 := by
    rcases hbinary r with h | h <;> omega
  have heG : 0 < eval (fun r => ω ^ r.val) G := by
    refine Finset.sum_pos (fun r _ => mul_pos (pow_pos hwpos _) ?_) Finset.univ_nonempty
    exact_mod_cast hG r
  have heF : 0 < eval (fun r => ω ^ r.val) (fun r => 1 + R r) := by
    refine Finset.sum_pos (fun r _ => mul_pos (pow_pos hwpos _) ?_) Finset.univ_nonempty
    exact_mod_cast (show (0 : ℤ) < 1 + R r by have := (hF r).1; omega)
  have hgap : 0 < ω ^ s - 3 := by
    rw [hrec.eval_balance (RankGap.transport_calibration k s hω)] at heF
    exact (mul_pos_iff_of_pos_right heG).mp heF
  have hcomm (V : Fin (k + 1) → ℤ) : T (transport k s V) = transport k s (T V) := by
    change stencil k us (shiftDifference k d (transport k s V)) =
      transport k s (stencil k us (shiftDifference k d V))
    rw [shiftDifference_transport, stencil_transport]
  have hTeval (V : Fin (k + 1) → ℤ) :
      eval (fun r => ω ^ r.val) (T V) = factor * eval (fun r => ω ^ r.val) V := by
    change eval (fun r => ω ^ r.val) (stencil k us (shiftDifference k d V)) = _
    rw [eval_stencil k us _ hω, eval_shiftDifference k d V hω]
    dsimp [factor]
    ring
  have hforce : ∀ r, |T (fun z => 1 + R z) r| ≤ 2 :=
    periodic_forcing_abs_le_two hd lo hi R hbinary hupper hsupport us hdisjoint hsum
  have he := hrec.stencil_eval_gap (fun _ => pow_pos (by norm_num) _)
    (predecessor_transitive k s hcop) T hcomm hforce
    (fun _ => pow_nonneg hwpos.le _) (by linarith) (RankGap.transport_calibration k s hω)
    hfactor.ne' heG.ne' hTeval
  rw [abs_of_pos hfactor, abs_of_pos heF] at he
  have hFeval : eval (fun r => ω ^ r.val) (fun r => 1 + R r) ≤
      2 * ∑ r : Fin (k + 1), ω ^ r.val := by
    rw [eval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hF r).2) (pow_nonneg hwpos.le _)
  refine ⟨hgap, (mul_le_mul_iff_left₀ hsumw).mp (he.trans ?_)⟩
  calc
    _ ≤ factor * (2 * ∑ r : Fin (k + 1), ω ^ r.val) :=
      mul_le_mul_of_nonneg_left hFeval hfactor.le
    _ = _ := by dsimp [factor]; ring

/-- The outside logarithmic estimate supplies a finite numerical obstruction. -/
theorem stencil_log_budget {n s : ℕ} (hn : 0 < n) {ω factor c τ : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2)
    (hgap : 0 < ω ^ s - 3) (hupper : ω ^ s - 3 ≤ 2 * factor)
    (hlower : c / (n : ℝ) ^ τ ≤
      (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3) :
    3 * c < 2 * (n : ℝ) * (n : ℝ) ^ τ * factor := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := RankDifferenceSupport.log_form_lt_scaled_gap hn hw hω hgap
  have hscaled := mul_le_mul_of_nonneg_left hupper hnreal.le
  have hb : 3 * (c / (n : ℝ) ^ τ) < 2 * (n : ℝ) * factor := by linarith
  have hb' : (3 * c) / (n : ℝ) ^ τ < 2 * (n : ℝ) * factor := by
    convert hb using 1 <;> ring
  have ht := (div_lt_iff₀ (Real.rpow_pos_of_pos hnreal τ)).mp hb'
  calc
    3 * c < (2 * (n : ℝ) * factor) * (n : ℝ) ^ τ := ht
    _ = _ := by ring

/-- The gap theorem starts from the ledger's actual centered integral cycle data. -/
theorem centered_cycle_periodic_stencil_gap {k d q s : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hdpos : 0 < d) (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hforcing : forcing C hcop 0 = fun r => 1 + R r)
    (hbinary : ∀ r, R r = 0 ∨ R r = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (us : List ℕ) (hus : ∀ u ∈ us, 0 < u)
    (hdisjoint : DisjointStages k us (shiftDifference k d (fun z => 1 + R z)))
    (hsum : us.sum < k + 1)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ 2 * (stencilFactor ω us * (ω ^ d - 1)) := by
  have hr := recurrence_centered C hcop hcenter
  rw [hforcing] at hr
  exact certified_periodic_stencil_gap hdpos hd hcop lo hi R (liftedState C hcop 0)
    hbinary hupper hsupport hr (liftedState_positive C hcop 0) us hus hdisjoint hsum hw hω

#print axioms certified_periodic_stencil_gap
#print axioms stencil_log_budget
#print axioms centered_cycle_periodic_stencil_gap

end CollatzConjecture.PeriodicRank
