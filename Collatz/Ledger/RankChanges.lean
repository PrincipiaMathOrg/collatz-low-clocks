import Collatz.Ledger.RankIntervals

/-!
# Spectral exclusion from separated rank changes

The first dyadic difference of the forcing can have short interval support
even when the forcing itself is large throughout a long interval. Applying
`m - 1` more differences enlarges the given width by only `m - 1` and
produces the `m`th-order spectral gap estimate.
-/

namespace CollatzConjecture.RankChanges

open RankLift RankSign RankIntervals

/-- A stencil of order `m` enlarges the support intervals of the first difference by `m-1`. -/
theorem support_of_first_difference {k s width L m : ℕ} {F : Fin (k + 1) → ℤ}
    (hm : 0 < m)
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L) :
    ∀ r, ((dyadicDifference ^ m) F) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k (width + (m - 1))) L := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  intro r hr
  rw [pow_succ] at hr
  change ((dyadicDifference ^ n) (dyadicDifference F)) r ≠ 0 at hr
  simpa using difference_power_support (m := n) hsupport r hr

/-- The bound on a first difference is amplified by at most `3^(m-1)` in an order `m` stencil. -/
theorem abs_le_of_first_difference {k m : ℕ} {F : Fin (k + 1) → ℤ} {B₁ : ℤ}
    (hm : 0 < m) (hB : 0 ≤ B₁) (hF : ∀ r, |dyadicDifference F r| ≤ B₁) :
    ∀ r, |((dyadicDifference ^ m) F) r| ≤ 3 ^ (m - 1) * B₁ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  intro r
  rw [pow_succ]
  change |((dyadicDifference ^ n) (dyadicDifference F)) r| ≤ 3 ^ n * B₁
  exact difference_power_abs_le (m := n) hB hF r

/-- A nonnegative forcing bounded by `A` has first difference of magnitude at most `2A`. -/
theorem first_difference_abs_le_two {k : ℕ} {F : Fin (k + 1) → ℤ} {A : ℤ}
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ A) (r : Fin (k + 1)) : |dyadicDifference F r| ≤ 2 * A := by
  refine Fin.cases ?_ (fun i => ?_) r
  · rw [dyadicDifference_zero]
    have hzero := hF 0
    have hlast := hF (Fin.last k)
    exact abs_le.mpr (by omega)
  · rw [dyadicDifference_succ]
    have hprev := hF i.castSucc
    have hcur := hF i.succ
    exact abs_le.mpr (by omega)

private theorem recurrence_difference_power {k s : ℕ} {G F : Fin (k + 1) → ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F) (m : ℕ) :
    Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r)
      ((dyadicDifference ^ m) G) ((dyadicDifference ^ m) F) := by
  induction m with
  | zero => simpa using hrec
  | succ m ih =>
    rw [pow_succ']
    exact ih.map dyadicDifference (dyadicDifference_transport k s)

private theorem eval_difference_power {k : ℕ} (m : ℕ) (V : Fin (k + 1) → ℤ) {ω : ℝ}
    (hω : ω ^ (k + 1) = 2) :
    eval (fun r => ω ^ r.val) ((dyadicDifference ^ m) V) = (ω - 1) ^ m * eval (fun r => ω ^ r.val) V := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change eval (fun r => ω ^ r.val) (dyadicDifference ((dyadicDifference ^ m) V)) = _
    rw [eval_dyadicDifference _ hω, ih, pow_succ']
    ring

private theorem eval_pos {k : ℕ} {ω : ℝ} (hω : 0 < ω) {V : Fin (k + 1) → ℤ}
    (hV : ∀ r, 0 < V r) : 0 < eval (fun r => ω ^ r.val) V := by
  refine Finset.sum_pos (fun r _ => mul_pos (pow_pos hω _) ?_) Finset.univ_nonempty
  exact_mod_cast hV r

/-- The order `m` spectral estimate given a block certificate for the transformed forcing. -/
theorem gap_of_supported_stencil {k s width q L m : ℕ} {G F : Fin (k + 1) → ℤ} {A : ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hL : 0 < L) (hsep : ModularSeparation k s width (L + q))
    (hsupport : ∀ r, ((dyadicDifference ^ m) F) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    (hF : ∀ r, 1 ≤ F r ∧ F r ≤ A) (hFzero : F 0 = 1) (hG : ∀ r, 0 < G r)
    {B : ℚ} (hB : 0 ≤ B) (hHB : ∀ r, |(((dyadicDifference ^ m) F) r : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) * (ω - 1) ^ m := by
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have heG := eval_pos hwpos hG
  have heF := eval_pos hwpos (fun r => lt_of_lt_of_le (by decide) (hF r).1)
  have hgap : 0 < ω ^ s - 3 := by
    rw [hrec.eval_balance (RankGap.transport_calibration k s hω)] at heF
    exact (mul_pos_iff_of_pos_right heG).mp heF
  have hrec' := recurrence_difference_power hrec m
  have hseed := nonzero_at_zero_of_difference_forcing hrec' hslo hFzero
  have hJpos : 0 < eval (fun r => ω ^ r.val) ((dyadicDifference ^ m) G) := by
    rw [eval_difference_power m G hω]
    exact mul_pos (pow_pos (sub_pos.mpr hw) _) heG
  have he := eval_gap_of_interval hrec' hcop hshi hL hsep hsupport hB hHB hstrict hseed
    hwpos hω (by linarith) hJpos
  have hsum : 0 < ∑ r : Fin (k + 1), ω ^ r.val :=
    Finset.sum_pos (fun _ _ => pow_pos hwpos _) Finset.univ_nonempty
  have hFeval : eval (fun r => ω ^ r.val) F ≤ (A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val := by
    rw [eval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm (A : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hF r).2) (pow_nonneg hwpos.le _)
  rw [eval_difference_power m F hω] at he
  refine ⟨hgap, (mul_le_mul_iff_left₀ hsum).mp (he.trans ?_)⟩
  calc
    _ ≤ (ω - 1) ^ m * ((A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val) :=
      mul_le_mul_of_nonneg_left hFeval (pow_nonneg (sub_nonneg.mpr hw.le) _)
    _ = _ := by ring

/-- The geometric gap bound from support of the first difference, without a support assumption on `F-1`. -/
theorem gap_of_first_difference_support {k s width q L m : ℕ} {G F : Fin (k + 1) → ℤ} {A B₁ : ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hL : 0 < L) (hm : 0 < m) (hsep : ModularSeparation k s (width + (m - 1)) (L + q))
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    (hF : ∀ r, 1 ≤ F r ∧ F r ≤ A) (hFzero : F 0 = 1) (hG : ∀ r, 0 < G r)
    (hB₁ : 0 ≤ B₁) (hbound : ∀ r, |dyadicDifference F r| ≤ B₁)
    (hstrict : ((3 : ℚ) ^ (m - 1) * (B₁ : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) * (ω - 1) ^ m := by
  refine gap_of_supported_stencil hrec hcop hslo hshi hL hsep (support_of_first_difference hm hsupport)
    hF hFzero hG (by positivity) ?_ hstrict hw hω
  intro r
  exact_mod_cast abs_le_of_first_difference hm hB₁ hbound r

/-- An actual centered cycle with separated first-difference support has an order `m` gap bound. -/
theorem centered_cycle_gap_of_first_difference_support {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hm : 0 < m) (hsep : ModularSeparation k s (width + (m - 1)) (L + q))
    (hsupport : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    {A B₁ : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hB₁ : 0 ≤ B₁) (hbound : ∀ r, |dyadicDifference (forcing C hcop 0) r| ≤ B₁)
    (hstrict : ((3 : ℚ) ^ (m - 1) * (B₁ : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ m := by
  have hF (r : Fin (k + 1)) : 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ A :=
    ⟨one_le_pow₀ (by norm_num), hA r⟩
  have he : (phaseRank k s hcop).symm 0 = 0 := by
    apply (phaseRank k s hcop).injective
    simp [phaseRank_apply, rankAt]
  have hF0 : forcing C hcop 0 0 = 1 := by
    simp [forcing, he, height, C.cumulative_zero, clock_zero]
  obtain ⟨hpos, hgap⟩ := gap_of_first_difference_support (recurrence_centered C hcop hcenter)
    hcop hslo hshi hL hm hsep hsupport hF hF0 (liftedState_positive C hcop 0) hB₁ hbound hstrict hw hω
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
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hw.le) hωsmall m) hA₀

/-- An independently supplied larger lower bound rules out the separated first-difference support. -/
theorem centered_cycle_not_supported_of_gap_lower_bound {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hm : 0 < m) (hsep : ModularSeparation k s (width + (m - 1)) (L + q))
    {A B₁ : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hB₁ : 0 ≤ B₁) (hbound : ∀ r, |dyadicDifference (forcing C hcop 0) r| ≤ B₁)
    (hstrict : ((3 : ℚ) ^ (m - 1) * (B₁ : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω lower : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (hlower : lower ≤ ω ^ s - 3) (hcompare : (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ m < lower) :
    ¬ ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L := by
  intro hsupport
  have hup := (centered_cycle_gap_of_first_difference_support C hcop hslo hshi hcenter hL hm hsep
    hsupport hA hB₁ hbound hstrict hw hω).2
  exact (not_lt_of_ge (hlower.trans hup)) hcompare

/-- A lower bound for the homogeneous linear form transfers to the positive spectral gap. -/
theorem spectral_gap_of_log_lower_bound {n s : ℕ} (hn : 0 < n) {ω D : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hpos : 0 < ω ^ s - 3)
    (hD : D ≤ |(s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3|) :
    3 * D / (n : ℝ) ≤ ω ^ s - 3 := by
  obtain ⟨hmean, hmean_bound⟩ := RankGap.mean_gap_of_dyadic_gap hn hw hω hpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 =
      (n : ℝ) * Real.log 2 * ((s : ℝ) / n - Real.log 3 / Real.log 2) := by
    field_simp
  have hform : 0 < (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 := by
    rw [he]
    exact mul_pos (mul_pos hn' hlog2) hmean
  rw [abs_of_pos hform] at hD
  calc
    _ ≤ 3 * ((s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3) / (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) hn'.le
    _ = ((s : ℝ) / n - Real.log 3 / Real.log 2) * (3 * Real.log 2) := by
      rw [he]
      field_simp
    _ ≤ _ := le_of_lt ((lt_div_iff₀ (by positivity)).mp hmean_bound)

#print axioms support_of_first_difference
#print axioms abs_le_of_first_difference
#print axioms first_difference_abs_le_two
#print axioms gap_of_supported_stencil
#print axioms gap_of_first_difference_support
#print axioms centered_cycle_gap_of_first_difference_support
#print axioms centered_cycle_not_supported_of_gap_lower_bound
#print axioms spectral_gap_of_log_lower_bound

end CollatzConjecture.RankChanges
