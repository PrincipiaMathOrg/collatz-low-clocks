import Collatz.Ledger.RankIntervals

namespace CollatzConjecture.RankDifferenceSupport

open RankLift RankSign RankIntervals

theorem difference_power_transport (k s m : ℕ) (V : Fin (k + 1) → ℤ) :
    (dyadicDifference ^ m) (transport k s V) = transport k s ((dyadicDifference ^ m) V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change dyadicDifference ((dyadicDifference ^ m) (transport k s V)) =
      transport k s (dyadicDifference ((dyadicDifference ^ m) V))
    rw [ih, dyadicDifference_transport]

theorem eval_difference_power {k : ℕ} (m : ℕ) (V : Fin (k + 1) → ℤ) {ω : ℝ}
    (hω : ω ^ (k + 1) = 2) :
    eval (fun r => ω ^ r.val) ((dyadicDifference ^ m) V) = (ω - 1) ^ m * eval (fun r => ω ^ r.val) V := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change eval (fun r => ω ^ r.val) (dyadicDifference ((dyadicDifference ^ m) V)) = _
    rw [eval_dyadicDifference _ hω, ih, pow_succ']
    ring


/-- A support condition on the first difference grows by only m additional ranks. -/
theorem difference_power_support_of_first {k s width L m : ℕ} {F : Fin (k + 1) → ℤ}
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L) :
    ∀ r, ((dyadicDifference (k := k) ^ (m + 1)) F) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k (width + m)) L := by
  intro r hr
  rw [pow_succ] at hr
  exact difference_power_support (m := m) hsupport r hr

/-- The gap estimate needs support of the first difference, rather than support of F-1. -/
theorem first_difference_gap_of_interval {k s width q L m : ℕ} {G F : Fin (k + 1) → ℤ} {A : ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hL : 0 < L) (hsep : ModularSeparation k s (width + m) (L + q))
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 → r ∈ translates (predecessor k s) (initialInterval k width) L)
    (hF : ∀ r, 1 ≤ F r ∧ F r ≤ A) (hFzero : F 0 = 1) (hG : ∀ r, 0 < G r)
    (hstrict : ((3 : ℚ) ^ (m + 1) * (A : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) * (ω - 1) ^ (m + 1) := by
  let T := dyadicDifference (k := k) ^ (m + 1)
  have hrec' := hrec.map T (difference_power_transport k s (m + 1))
  have hseed := nonzero_at_zero_of_difference_forcing hrec' hslo hFzero
  have hsup := difference_power_support_of_first (m := m) hsupport
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hspos : 0 < ∑ r : Fin (k + 1), ω ^ r.val :=
    Finset.sum_pos (fun _ _ => pow_pos hwpos _) Finset.univ_nonempty
  have hEpos (V : Fin (k + 1) → ℤ) (hV : ∀ r, 0 < V r) : 0 < eval (fun r => ω ^ r.val) V := by
    refine Finset.sum_pos (fun r _ => mul_pos (pow_pos hwpos _) ?_) Finset.univ_nonempty
    exact_mod_cast hV r
  have heG := hEpos G hG
  have heF := hEpos F (fun r => lt_of_lt_of_le (by decide) (hF r).1)
  have hgap : 0 < ω ^ s - 3 := by
    rw [hrec.eval_balance (RankGap.transport_calibration k s hω)] at heF
    exact (mul_pos_iff_of_pos_right heG).mp heF
  have hA : 0 ≤ A := by have := (hF (0 : Fin (k + 1))).1.trans (hF 0).2; omega
  have hHB (r : Fin (k + 1)) : |((T F) r : ℚ)| ≤ (3 : ℚ) ^ (m + 1) * (A : ℚ) := by
    exact_mod_cast difference_power_abs_le (m := m + 1) hA
      (fun i => by rw [abs_of_nonneg (by have := (hF i).1; omega)]; exact (hF i).2) r
  have hJpos : 0 < eval (fun r => ω ^ r.val) (T G) := by
    rw [eval_difference_power (m + 1) G hω]
    exact mul_pos (pow_pos (sub_pos.mpr hw) _) heG
  have he := eval_gap_of_interval hrec' hcop hshi hL hsep hsup
    (show (0 : ℚ) ≤ (3 : ℚ) ^ (m + 1) * (A : ℚ) by positivity) hHB hstrict hseed hwpos hω (by linarith) hJpos
  have hFeval : eval (fun r => ω ^ r.val) F ≤ (A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val := by
    rw [eval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm (A : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hF r).2) (pow_nonneg hwpos.le _)
  change _ ≤ eval (fun r => ω ^ r.val) ((dyadicDifference ^ (m + 1)) F) at he
  rw [eval_difference_power (m + 1) F hω] at he
  refine ⟨hgap, (mul_le_mul_iff_left₀ hspos).mp (he.trans ?_)⟩
  calc
    _ ≤ (ω - 1) ^ (m + 1) * ((A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val) :=
      mul_le_mul_of_nonneg_left hFeval (pow_nonneg (sub_nonneg.mpr hw.le) _)
    _ = _ := by ring


/-- The same estimate for the actual centered integral cycle lift. -/
theorem centered_cycle_first_difference_gap {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hsep : ModularSeparation k s (width + m) (L + q))
    (hsupport : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : ((3 : ℚ) ^ (m + 1) * (A : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (m + 1) := by
  have hF (r : Fin (k + 1)) : 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ A :=
    ⟨one_le_pow₀ (by norm_num), hA r⟩
  have he : (phaseRank k s hcop).symm 0 = 0 := by
    apply (phaseRank k s hcop).injective
    simp [phaseRank_apply, rankAt]
  have hF0 : forcing C hcop 0 0 = 1 := by
    simp [forcing, he, height, C.cumulative_zero, clock_zero]
  obtain ⟨hpos, hgap⟩ := first_difference_gap_of_interval (recurrence_centered C hcop hcenter) hcop hslo hshi
    hL hsep hsupport hF hF0 (liftedState_positive C hcop 0) hstrict hw hω
  have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hωsmall : ω - 1 ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have h := Nat.cast_le_pow_sub_div_sub hw (k + 1)
    rw [hω, show (2 : ℝ) - 1 = 1 by norm_num] at h
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hw)).mp h
  have hA₀ : (0 : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast (zero_le_one.trans ((hF 0).1.trans (hF 0).2))
  refine ⟨hpos, hgap.trans ?_⟩
  simpa only [div_pow, one_pow, mul_one_div] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hw.le) hωsmall (m + 1)) hA₀



#print axioms difference_power_support_of_first
#print axioms first_difference_gap_of_interval
#print axioms centered_cycle_first_difference_gap

end CollatzConjecture.RankDifferenceSupport
