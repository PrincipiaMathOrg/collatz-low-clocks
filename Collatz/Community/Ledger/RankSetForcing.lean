import Collatz.Community.Ledger.RankDifferenceSupport

/-!
# Arbitrary rank sets for signed forcing
Extends RankIntervals' separated-entrance argument beyond initial intervals.
All set separation, forcing bounds and spectral inequalities remain explicit.
-/
namespace CollatzConjecture.RankSetForcing

open RankLift RankSign RankIntervals RankDifferenceSupport Fin.CommRing

/-- No short chronological displacement is a difference of two base ranks. -/
def DifferenceAvoidance (k s : ℕ) (base : Set (Fin (k + 1))) (minGap : ℕ) : Prop :=
  ∀ a ∈ base, ∀ b ∈ base, ∀ d : ℕ, 0 < d → d < minGap →
    a - b ≠ ((d * s : ℕ) : Fin (k + 1))

/-- Forward rank enlargement by at most m sites, with cyclic wrap. -/
def thickening (k : ℕ) (base : Set (Fin (k + 1))) (m : ℕ) : Set (Fin (k + 1)) :=
  {r | ∃ t ≤ m, predecessor k t r ∈ base}

theorem differenceAvoidance_iff_separated {k s minGap : ℕ} {base : Set (Fin (k + 1))} :
    DifferenceAvoidance k s base minGap ↔
      SeparatedVisits (predecessor k s) base minGap := by
  constructor
  · intro h a ha d hd hshort hb
    apply h a ha ((predecessor k s)^[d] a) hb d hd hshort
    rw [predecessor_iterate, predecessor_apply]
    abel
  · intro h a ha b hb d hd hshort he
    apply h a ha d hd hshort
    have heq : (predecessor k s)^[d] a = b := by
      rw [predecessor_iterate, predecessor_apply, ← he]
      abel
    rwa [heq]

theorem mem_thickening {k m : ℕ} {base : Set (Fin (k + 1))} {r : Fin (k + 1)}
    (hr : r ∈ base) : r ∈ thickening k base m := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  simpa [predecessor_apply] using hr

theorem thickening_mono {k m n : ℕ} {base : Set (Fin (k + 1))} (hmn : m ≤ n) :
    thickening k base m ⊆ thickening k base n := by
  rintro r ⟨t, ht, hr⟩
  exact ⟨t, ht.trans hmn, hr⟩

theorem thickening_step {k m : ℕ} {base : Set (Fin (k + 1))} {r : Fin (k + 1)}
    (hr : predecessor k 1 r ∈ thickening k base m) :
    r ∈ thickening k base (m + 1) := by
  obtain ⟨t, ht, hr⟩ := hr
  refine ⟨t + 1, by omega, ?_⟩
  have he : predecessor k (t + 1) r = predecessor k t (predecessor k 1 r) := by
    simp only [predecessor_apply, Nat.cast_add, Nat.cast_one]
    abel
  rwa [he]

private theorem difference_apply {k : ℕ} (V : Fin (k + 1) → ℤ) (r : Fin (k + 1)) :
    dyadicDifference V r =
      (2 : ℤ) ^ wrap k 1 r * V (predecessor k 1 r) - V r := by
  have he := congrFun (transport_one k V) r
  simp only [transport_apply, Pi.add_apply] at he
  omega

/-- Any support set, including a dispersed one, grows by m forward ranks. -/
theorem difference_power_support {k m : ℕ} {V : Fin (k + 1) → ℤ}
    {base : Set (Fin (k + 1))} (hsupport : ∀ r, V r ≠ 0 → r ∈ base) :
    ∀ r, ((dyadicDifference (k := k) ^ m) V) r ≠ 0 → r ∈ thickening k base m := by
  induction m with
  | zero =>
    intro r hr
    exact mem_thickening (hsupport r (by simpa using hr))
  | succ m ih =>
    intro r hr
    rw [pow_succ'] at hr
    change dyadicDifference ((dyadicDifference ^ m) V) r ≠ 0 at hr
    by_contra hout
    have hz : ((dyadicDifference ^ m) V) r = 0 := by
      by_contra hv
      exact hout (thickening_mono (by omega) (ih r hv))
    have hp : ((dyadicDifference ^ m) V) (predecessor k 1 r) = 0 := by
      by_contra hv
      exact hout (thickening_step (ih _ hv))
    exact hr (by rw [difference_apply, hz, hp]; simp)

theorem difference_power_support_of_first {k m : ℕ} {F : Fin (k + 1) → ℤ}
    {base : Set (Fin (k + 1))}
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 → r ∈ base) :
    ∀ r, ((dyadicDifference (k := k) ^ (m + 1)) F) r ≠ 0 →
      r ∈ thickening k base m := by
  intro r hr
  rw [pow_succ] at hr
  exact difference_power_support (m := m) hsupport r hr

private theorem scale_le_four {k s : ℕ} (hs : s ≤ 2 * (k + 1)) (r : Fin (k + 1)) :
    (2 : ℤ) ^ wrap k s r ≤ 4 := by
  have hw : wrap k s r ≤ 2 := by
    by_contra! hn
    have hmul := Nat.mul_le_mul_left (k + 1) (show 3 ≤ wrap k s r by omega)
    have h := wrap_identity k s r
    have hp := (predecessor k s r).isLt
    omega
  calc
    _ ≤ (2 : ℤ) ^ 2 := pow_le_pow_right₀ (by norm_num) hw
    _ = _ := by norm_num

/-- The block argument with an arbitrary base and an exact difference-set test. -/
theorem eval_gap_of_rank_set {k s q L : ℕ} {J H : Fin (k + 1) → ℤ}
    {base : Set (Fin (k + 1))}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) J H)
    (hcop : Nat.Coprime s (k + 1)) (hs : s ≤ 2 * (k + 1)) (hL : 0 < L)
    (hsep : DifferenceAvoidance k s base (L + q))
    (hsupport : ∀ r, H r ≠ 0 → r ∈ translates (predecessor k s) base L)
    {B : ℚ} (hB : 0 ≤ B) (hH : ∀ r, |(H r : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    (hzero : (0 : Fin (k + 1)) ∈ base) (hseed : J 0 ≠ 0)
    {ω : ℝ} (hw : 0 < ω) (hω : ω ^ (k + 1) = 2) (heigen : 3 ≤ ω ^ s)
    (he : 0 < eval (fun r => ω ^ r.val) J) :
    (ω ^ s - 3) * (∑ r : Fin (k + 1), ω ^ r.val) ≤
      eval (fun r => ω ^ r.val) H := by
  have hvisit := differenceAvoidance_iff_separated.mp hsep
  have hschedule := blockSchedule_of_separated_translates hL hvisit hsupport
  obtain ⟨b, hb, hgap⟩ := preceding_gap_of_separated_translates hvisit hsupport hzero
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact hrec.eval_gap_of_block_schedule (fun _ => pow_pos (by norm_num) _) (scale_le_four hs)
    (fun _ => h23.pow_left) hschedule hB hH hstrict hzero hb hgap hseed
    (predecessor_transitive k s hcop 0) (fun _ => pow_nonneg hw.le _) he heigen
    (RankGap.transport_calibration k s hω)

#print axioms differenceAvoidance_iff_separated
#print axioms difference_power_support
#print axioms difference_power_support_of_first
#print axioms eval_gap_of_rank_set

/-- Sparse but arbitrarily placed first-difference sites give the same gap
bound when their enlarged difference set avoids the first q displacements. -/
theorem first_difference_gap_of_rank_set {k s q m : ℕ} {G F : Fin (k + 1) → ℤ}
    {base : Set (Fin (k + 1))}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hsep : DifferenceAvoidance k s (thickening k base m) (q + 1))
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 → r ∈ base)
    {A : ℤ} (hF : ∀ r, 1 ≤ F r ∧ F r ≤ A) (hFzero : F 0 = 1)
    (hG : ∀ r, 0 < G r)
    (hstrict : (3 : ℚ) ^ m * (A : ℚ) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) * (ω - 1) ^ (m + 1) := by
  let T := dyadicDifference (k := k) ^ (m + 1)
  have hrec' := hrec.map T (difference_power_transport k s (m + 1))
  have hseed := nonzero_at_zero_of_difference_forcing hrec' hslo hFzero
  have hsup := difference_power_support_of_first (m := m) hsupport
  have hzero : (0 : Fin (k + 1)) ∈ thickening k base m := by
    apply mem_thickening
    apply hsupport
    rw [dyadicDifference_zero, hFzero]
    omega
  have htrans : ∀ r, (T F) r ≠ 0 →
      r ∈ translates (predecessor k s) (thickening k base m) 1 := by
    intro r hr
    exact ⟨r, hsup r hr, 0, by omega, by simp⟩
  have hwpos : 0 < ω := lt_trans zero_lt_one hw
  have hspos : 0 < ∑ r : Fin (k + 1), ω ^ r.val :=
    Finset.sum_pos (fun _ _ => pow_pos hwpos _) Finset.univ_nonempty
  have hEpos (V : Fin (k + 1) → ℤ) (hV : ∀ r, 0 < V r) :
      0 < eval (fun r => ω ^ r.val) V := by
    refine Finset.sum_pos (fun r _ => mul_pos (pow_pos hwpos _) ?_) Finset.univ_nonempty
    exact_mod_cast hV r
  have heG := hEpos G hG
  have heF := hEpos F (fun r => lt_of_lt_of_le (by decide) (hF r).1)
  have hgap : 0 < ω ^ s - 3 := by
    rw [hrec.eval_balance (RankGap.transport_calibration k s hω)] at heF
    exact (mul_pos_iff_of_pos_right heG).mp heF
  have hA : 0 ≤ A := by
    have := (hF (0 : Fin (k + 1))).1.trans (hF 0).2
    omega
  have hHB (r : Fin (k + 1)) :
      |((T F) r : ℚ)| ≤ (3 : ℚ) ^ (m + 1) * (A : ℚ) := by
    exact_mod_cast difference_power_abs_le (m := m + 1) hA
      (fun i => by rw [abs_of_nonneg (by have := (hF i).1; omega)]; exact (hF i).2) r
  have hJpos : 0 < eval (fun r => ω ^ r.val) (T G) := by
    rw [eval_difference_power (m + 1) G hω]
    exact mul_pos (pow_pos (sub_pos.mpr hw) _) heG
  have hstrict' : ((3 : ℚ) ^ (m + 1) * (A : ℚ)) * ((4 / 3 : ℚ) ^ 1 - 1) <
      (3 : ℚ) ^ q := by
    calc
      _ = (3 : ℚ) ^ m * (A : ℚ) := by rw [pow_one, pow_succ]; ring
      _ < _ := hstrict
  have he := eval_gap_of_rank_set hrec' hcop hshi (by omega : 0 < (1 : ℕ))
    (by simpa only [Nat.add_comm 1 q] using hsep) htrans
    (show (0 : ℚ) ≤ (3 : ℚ) ^ (m + 1) * (A : ℚ) by positivity)
    hHB hstrict' hzero hseed hwpos hω (by linarith) hJpos
  have hFeval : eval (fun r => ω ^ r.val) F ≤
      (A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val := by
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

/-- Actual centered integral cycles obey the inverse-power gap bound for
any enlarged rank-change set satisfying the finite separation test. -/
theorem centered_cycle_gap_of_rank_set {k s q m : ℕ} (C : CycleData k s)
    {base : Set (Fin (k + 1))}
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hsep : DifferenceAvoidance k s (thickening k base m) (q + 1))
    (hsupport : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 → r ∈ base)
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : (3 : ℚ) ^ m * (A : ℚ) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤
      (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (m + 1) := by
  have hF (r : Fin (k + 1)) : 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ A :=
    ⟨one_le_pow₀ (by norm_num), hA r⟩
  have he : (phaseRank k s hcop).symm 0 = 0 := by
    apply (phaseRank k s hcop).injective
    simp [phaseRank_apply, rankAt]
  have hF0 : forcing C hcop 0 0 = 1 := by
    simp [forcing, he, height, C.cumulative_zero, clock_zero]
  obtain ⟨hpos, hgap⟩ := first_difference_gap_of_rank_set
    (recurrence_centered C hcop hcenter) hcop hslo hshi hsep hsupport hF hF0
    (liftedState_positive C hcop 0) hstrict hw hω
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
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hw.le) hωsmall (m + 1)) hA₀

/-- A gap larger than the finite bound forces a short chronological collision
between enlarged rank-change sites, however widely the sites are distributed. -/
theorem centered_cycle_rank_change_collision {k s q m : ℕ} (C : CycleData k s)
    {base : Set (Fin (k + 1))}
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hsupport : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 → r ∈ base)
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : (3 : ℚ) ^ m * (A : ℚ) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (hlarge : (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (m + 1) < ω ^ s - 3) :
    ∃ a ∈ thickening k base m, ∃ b ∈ thickening k base m,
      ∃ d : ℕ, 0 < d ∧ d ≤ q ∧
        a - b = ((d * s : ℕ) : Fin (k + 1)) := by
  by_contra h
  have hsep : DifferenceAvoidance k s (thickening k base m) (q + 1) := by
    intro a ha b hb d hd hshort he
    exact h ⟨a, ha, b, hb, d, hd, by omega, he⟩
  have hgap := (centered_cycle_gap_of_rank_set C hcop hslo hshi hcenter hsep
    hsupport hA hstrict hw hω).2
  linarith

#print axioms first_difference_gap_of_rank_set
#print axioms centered_cycle_gap_of_rank_set
#print axioms centered_cycle_rank_change_collision

end CollatzConjecture.RankSetForcing
