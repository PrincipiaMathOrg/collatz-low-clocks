import Collatz.Ledger.RankBlocks
import Collatz.Ledger.RankGap

/-!
# Separated rank intervals give forcing blocks

The chronological translates of a set of separated entrances cover
short forcing blocks. A modular distance test gives the separation
for an interval of ranks in the dyadic lift.
-/

namespace CollatzConjecture.RankIntervals

open RankLift RankSign Fin.CommRing

variable {ι : Type*}

/-- The points in the first `L` chronological translates of a base set. -/
def translates (next : ι → ι) (base : Set ι) (L : ℕ) : Set ι :=
  {r | ∃ a ∈ base, ∃ t < L, next^[t] a = r}

/-- Positive returns to the base set take at least the specified number of steps. -/
def SeparatedVisits (next : ι → ι) (base : Set ι) (minGap : ℕ) : Prop :=
  ∀ a ∈ base, ∀ t : ℕ, 0 < t → t < minGap → next^[t] a ∉ base

private theorem pos_return [Finite ι] (next : Equiv.Perm ι) (a : ι) :
    ∃ n : ℕ, 0 < n ∧ next^[n] a = a := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => next^[n] a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, next.injective.iterate i ?_⟩
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact h.symm
  · refine ⟨i - j, by omega, next.injective.iterate j ?_⟩
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
    exact h

/-- The least positive return to a separated base schedules a block and the following homogeneous gap. -/
theorem blockSchedule_of_separated_translates [Finite ι] {next : Equiv.Perm ι} {H : ι → ℤ}
    {base : Set ι} {q L : ℕ} (hL : 0 < L) (hsep : SeparatedVisits next base (L + q))
    (hsupport : ∀ r, H r ≠ 0 → r ∈ translates next base L) : BlockSchedule next H base q L := by
  classical
  intro a ha
  have hreturn : ∃ n : ℕ, 0 < n ∧ next^[n] a ∈ base := by
    obtain ⟨n, hn, heq⟩ := pos_return next a
    exact ⟨n, hn, by rwa [heq]⟩
  let n := Nat.find hreturn
  have hminspec : 0 < n ∧ next^[n] a ∈ base := Nat.find_spec hreturn
  have hmin (j : ℕ) (hj : 0 < j) (hjn : j < n) : next^[j] a ∉ base := by
    intro hvisit
    exact (Nat.find_min hreturn hjn) ⟨hj, hvisit⟩
  have hn : L + q ≤ n := by
    by_contra! hlt
    exact hsep a ha n hminspec.1 hlt hminspec.2
  refine ⟨L, n - L, le_rfl, by omega, by omega, ?_, ?_⟩
  · rw [show L + (n - L) = n by omega]
    exact hminspec.2
  · intro t ht
    by_contra hH
    obtain ⟨v, hv, u, hu, heq⟩ := hsupport _ hH
    have hv' : v = next^[t + L - u] a := by
      apply next.injective.iterate u
      rw [← Function.iterate_add_apply, show u + (t + L - u) = t + L by omega]
      exact heq
    exact hmin _ (by omega) (by omega) (hv' ▸ hv)

/-- The `q` steps immediately before any of these entrances have zero forcing. -/
theorem preceding_gap_of_separated_translates {next : Equiv.Perm ι} {H : ι → ℤ}
    {base : Set ι} {q L : ℕ} (hsep : SeparatedVisits next base (L + q))
    (hsupport : ∀ r, H r ≠ 0 → r ∈ translates next base L) {a : ι} (ha : a ∈ base) :
    ∃ b, next^[q] b = a ∧ ∀ t < q, H (next^[t] b) = 0 := by
  let b := next.symm^[q] a
  have hinv : Function.LeftInverse next next.symm := next.apply_symm_apply
  have hb : next^[q] b = a := hinv.iterate q a
  refine ⟨b, hb, ?_⟩
  intro t ht
  by_contra hH
  obtain ⟨v, hv, u, hu, heq⟩ := hsupport _ hH
  have hreaches : next^[q - t + u] v = a := by
    rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply, Nat.sub_add_cancel ht.le]
    exact hb
  exact hsep v hv (q - t + u) (by omega) (by omega) (by rwa [hreaches])

/-- Iterating chronological rank displacement multiplies the displacement by the clock count. -/
theorem predecessor_iterate (k s n : ℕ) (r : Fin (k + 1)) :
    (predecessor k s)^[n] r = predecessor k (n * s) r := by
  induction n with
  | zero => simp [predecessor_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, predecessor_add, Nat.succ_mul, Nat.add_comm s]

/-- Ranks from zero up to and including `width`. -/
def initialInterval (k width : ℕ) : Set (Fin (k + 1)) := {r | r.val ≤ width}

/-- The two directions of each short displacement both exceed the interval width. -/
def ModularSeparation (k s width minGap : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < minGap →
    width < (d * s) % (k + 1) ∧ width < (k + 1) - (d * s) % (k + 1)

theorem separated_visits_of_modular_separation {k s width minGap : ℕ}
    (hsep : ModularSeparation k s width minGap) :
    SeparatedVisits (predecessor k s) (initialInterval k width) minGap := by
  intro r hr d hd hshort hvisit
  let v := (predecessor k s)^[d] r
  have hv : v.val ≤ width := hvisit
  have hr' : r.val ≤ width := hr
  have he : ((d * s : ℕ) : Fin (k + 1)) = r - v := by
    dsimp [v]
    rw [predecessor_iterate, predecessor_apply]
    abel
  have hval : (d * s) % (k + 1) = (r - v).val := by
    simpa only [Fin.val_natCast] using congrArg Fin.val he
  have hsub := Fin.intCast_val_sub_eq_sub_add_ite r v
  rw [← hval] at hsub
  obtain ⟨hforward, hback⟩ := hsep d hd hshort
  rcases le_or_gt v r with hle | hgt
  · simp only [ite_eq_left hle] at hsub
    omega
  · simp only [ite_eq_right (not_le_of_gt hgt)] at hsub
    omega

/-- The modular interval test gives a block schedule and the preceding gap at every entrance. -/
theorem interval_block_schedule {k s width q L : ℕ} {H : Fin (k + 1) → ℤ}
    (hL : 0 < L) (hsep : ModularSeparation k s width (L + q))
    (hsupport : ∀ r, H r ≠ 0 → r ∈ translates (predecessor k s) (initialInterval k width) L) :
    BlockSchedule (predecessor k s) H (initialInterval k width) q L ∧
      ∀ a ∈ initialInterval k width, ∃ b, (predecessor k s)^[q] b = a ∧
        ∀ t < q, H ((predecessor k s)^[t] b) = 0 := by
  have hvisit := separated_visits_of_modular_separation hsep
  exact ⟨blockSchedule_of_separated_translates hL hvisit hsupport,
    fun _ ha => preceding_gap_of_separated_translates hvisit hsupport ha⟩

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

/-- For a coprime rank recurrence, the interval certificate supplies the signed spectral gap bound. -/
theorem eval_gap_of_interval {k s width q L : ℕ} {J H : Fin (k + 1) → ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) J H)
    (hcop : Nat.Coprime s (k + 1)) (hs : s ≤ 2 * (k + 1)) (hL : 0 < L)
    (hsep : ModularSeparation k s width (L + q))
    (hsupport : ∀ r, H r ≠ 0 → r ∈ translates (predecessor k s) (initialInterval k width) L)
    {B : ℚ} (hB : 0 ≤ B) (hH : ∀ r, |(H r : ℚ)| ≤ B)
    (hstrict : B * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q) (hseed : J 0 ≠ 0)
    {ω : ℝ} (hw : 0 < ω) (hω : ω ^ (k + 1) = 2) (heigen : 3 ≤ ω ^ s)
    (he : 0 < eval (fun r => ω ^ r.val) J) :
    (ω ^ s - 3) * (∑ r : Fin (k + 1), ω ^ r.val) ≤ eval (fun r => ω ^ r.val) H := by
  obtain ⟨hschedule, hbefore⟩ := interval_block_schedule hL hsep hsupport
  have hzero : (0 : Fin (k + 1)) ∈ initialInterval k width := by simp [initialInterval]
  obtain ⟨b, hb, hgap⟩ := hbefore 0 hzero
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact hrec.eval_gap_of_block_schedule (fun _ => pow_pos (by norm_num) _) (scale_le_four hs)
    (fun _ => h23.pow_left) hschedule hB hH hstrict hzero hb hgap hseed
    (predecessor_transitive k s hcop 0) (fun _ => pow_nonneg hw.le _) he heigen
    (RankGap.transport_calibration k s hω)

private theorem translates_mono_width {k s u v L : ℕ} (huv : u ≤ v) :
    translates (predecessor k s) (initialInterval k u) L ⊆
      translates (predecessor k s) (initialInterval k v) L := by
  intro r hr
  obtain ⟨a, ha, t, ht, he⟩ := hr
  exact ⟨a, (show a.val ≤ u from ha).trans huv, t, ht, he⟩

private theorem in_expanded_translates_of_predecessor {k s width L : ℕ} {r : Fin (k + 1)}
    (hr : predecessor k 1 r ∈ translates (predecessor k s) (initialInterval k width) L) :
    r ∈ translates (predecessor k s) (initialInterval k (width + 1)) L := by
  obtain ⟨a, ha, t, ht, he⟩ := hr
  have ha' : finRotate (k + 1) a ∈ initialInterval k (width + 1) := by
    change (finRotate (k + 1) a).val ≤ width + 1
    have hav : a.val ≤ width := ha
    rw [coe_finRotate]
    split <;> omega
  refine ⟨_, ha', t, ht, ?_⟩
  rw [predecessor_iterate, predecessor_apply, finRotate_apply]
  rw [predecessor_iterate, predecessor_apply, predecessor_apply, Nat.cast_one] at he
  calc
    _ = (a - ((t * s : ℕ) : Fin (k + 1))) + 1 := by abel
    _ = r := by rw [he, sub_add_cancel]

private theorem dyadicDifference_apply {k : ℕ} (V : Fin (k + 1) → ℤ) (r : Fin (k + 1)) :
    dyadicDifference V r = (2 : ℤ) ^ wrap k 1 r * V (predecessor k 1 r) - V r := by
  have he := congrFun (transport_one k V) r
  simp only [transport_apply, Pi.add_apply] at he
  omega

/-- Each dyadic difference increases the width of a rank support interval by at most one. -/
theorem difference_power_support {k s width L m : ℕ} {V : Fin (k + 1) → ℤ}
    (hsupport : ∀ r, V r ≠ 0 → r ∈ translates (predecessor k s) (initialInterval k width) L) :
    ∀ r, ((dyadicDifference (k := k) ^ m) V) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k (width + m)) L := by
  induction m with
  | zero =>
    simpa using hsupport
  | succ m ih =>
    intro r hr
    rw [pow_succ'] at hr
    change dyadicDifference ((dyadicDifference ^ m) V) r ≠ 0 at hr
    by_contra hout
    have hzero : ((dyadicDifference ^ m) V) r = 0 := by
      by_contra! h
      exact hout (translates_mono_width (by omega) (ih r h))
    have hprev : ((dyadicDifference ^ m) V) (predecessor k 1 r) = 0 := by
      by_contra! h
      exact hout (in_expanded_translates_of_predecessor (ih _ h))
    exact hr (by rw [dyadicDifference_apply, hzero, hprev]; simp)

private theorem first_difference_const_support {k s L : ℕ} (hL : 0 < L) (r : Fin (k + 1))
    (h : dyadicDifference (fun _ => 1) r ≠ 0) :
    r ∈ translates (predecessor k s) (initialInterval k 0) L := by
  refine Fin.cases ?_ (fun i => ?_) r h
  · intro _
    exact ⟨0, by simp [initialInterval], 0, hL, rfl⟩
  · intro hsucc
    simp at hsucc

/-- Differencing a forcing equal to one off the indicated translates preserves the expanded support. -/
theorem difference_power_support_of_eq_one {k s width L m : ℕ} {F : Fin (k + 1) → ℤ}
    (hL : 0 < L) (hm : 0 < m)
    (hsupport : ∀ r, F r ≠ 1 → r ∈ translates (predecessor k s) (initialInterval k width) L) :
    ∀ r, ((dyadicDifference (k := k) ^ m) F) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k (width + m)) L := by
  intro r hr
  let one : Fin (k + 1) → ℤ := fun _ => 1
  have hdiff (z : Fin (k + 1)) (hz : (F - one) z ≠ 0) :
      z ∈ translates (predecessor k s) (initialInterval k width) L := by
    apply hsupport
    intro he
    exact hz (by simp [one, he])
  by_contra hout
  have hzero : ((dyadicDifference ^ m) (F - one)) r = 0 := by
    by_contra! hz
    exact hout (difference_power_support hdiff r hz)
  have hone : ((dyadicDifference ^ m) one) r = 0 := by
    by_contra! hz
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ] at hz
    change ((dyadicDifference ^ n) (dyadicDifference one)) r ≠ 0 at hz
    exact hout (translates_mono_width (by omega)
      (difference_power_support (first_difference_const_support hL) r hz))
  have h := hzero
  rw [map_sub, Pi.sub_apply, hone, sub_zero] at h
  exact hr h

/-- Dyadic differencing preserves the parity of the rank-zero entry. -/
theorem difference_power_zero_parity (k m : ℕ) (V : Fin (k + 1) → ℤ) :
    ((dyadicDifference (k := k) ^ m) V) 0 % 2 = V 0 % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change (dyadicDifference ((dyadicDifference ^ m) V) 0) % 2 = _
    rw [dyadicDifference_zero]
    omega

private theorem two_dvd_scale {k s : ℕ} (hs : k + 1 ≤ s) (r : Fin (k + 1)) :
    (2 : ℤ) ∣ (2 : ℤ) ^ wrap k s r := by
  apply dvd_pow_self
  intro hzero
  have h := wrap_identity k s r
  have hr := r.isLt
  rw [hzero, Nat.mul_zero, add_zero] at h
  omega

/-- A dyadic stencil with initial forcing one has nonzero state at the rank-zero entrance. -/
theorem nonzero_at_zero_of_difference_forcing {k s m : ℕ} {J F : Fin (k + 1) → ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) J ((dyadicDifference ^ m) F))
    (hs : k + 1 ≤ s) (hzero : F 0 = 1) : J 0 ≠ 0 := by
  intro hJ
  have hd := dvd_mul_of_dvd_left (two_dvd_scale hs 0) (J (predecessor k s 0))
  rw [hrec 0, hJ, mul_zero, zero_add] at hd
  have hp := difference_power_zero_parity k m F
  rw [hzero] at hp
  have hz := Int.emod_eq_zero_of_dvd hd
  omega

private theorem difference_abs_le {k : ℕ} {V : Fin (k + 1) → ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hV : ∀ r, |V r| ≤ A) (r : Fin (k + 1)) : |dyadicDifference V r| ≤ 3 * A := by
  have habs (a b : ℤ) : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
  refine Fin.cases ?_ (fun i => ?_) r
  · rw [dyadicDifference_zero]
    have hh := habs (2 * V (Fin.last k)) (V 0)
    simp only [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide)] at hh
    have h₁ := hV 0
    have h₂ := hV (Fin.last k)
    omega
  · rw [dyadicDifference_succ]
    have hh := habs (V i.castSucc) (V i.succ)
    have h₁ := hV i.castSucc
    have h₂ := hV i.succ
    omega

/-- A uniform geometric bound for the integer forcing of a dyadic difference power. -/
theorem difference_power_abs_le {k m : ℕ} {V : Fin (k + 1) → ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hV : ∀ r, |V r| ≤ A) : ∀ r, |((dyadicDifference ^ m) V) r| ≤ 3 ^ m * A := by
  induction m with
  | zero => simpa using hV
  | succ m ih =>
    intro r
    rw [pow_succ']
    change |dyadicDifference ((dyadicDifference ^ m) V) r| ≤ 3 ^ (m + 1) * A
    rw [pow_succ', mul_assoc]
    exact difference_abs_le (mul_nonneg (by positivity) hA) ih r

private theorem difference_power_transport (k s m : ℕ) (V : Fin (k + 1) → ℤ) :
    (dyadicDifference ^ m) (transport k s V) = transport k s ((dyadicDifference ^ m) V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change dyadicDifference ((dyadicDifference ^ m) (transport k s V)) =
      transport k s (dyadicDifference ((dyadicDifference ^ m) V))
    rw [ih, dyadicDifference_transport]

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

/-- An interval restriction on the original forcing gives an `m`th-order spectral gap bound. -/
theorem stencil_gap_of_interval {k s width q L m : ℕ} {G F : Fin (k + 1) → ℤ} {A : ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hL : 0 < L) (hm : 0 < m) (hsep : ModularSeparation k s (width + m) (L + q))
    (hsupport : ∀ r, F r ≠ 1 → r ∈ translates (predecessor k s) (initialInterval k width) L)
    (hF : ∀ r, 1 ≤ F r ∧ F r ≤ A) (hFzero : F 0 = 1) (hG : ∀ r, 0 < G r)
    (hstrict : ((3 : ℚ) ^ m * (A : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) * (ω - 1) ^ m := by
  let T := dyadicDifference (k := k) ^ m
  have hrec' := hrec.map T (difference_power_transport k s m)
  have hseed := nonzero_at_zero_of_difference_forcing hrec' hslo hFzero
  have hsup := difference_power_support_of_eq_one hL hm hsupport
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
  have hHB (r : Fin (k + 1)) : |((T F) r : ℚ)| ≤ (3 : ℚ) ^ m * (A : ℚ) := by
    exact_mod_cast difference_power_abs_le (m := m) hA
      (fun i => by rw [abs_of_nonneg (by have := (hF i).1; omega)]; exact (hF i).2) r
  have hJpos : 0 < eval (fun r => ω ^ r.val) (T G) := by
    rw [eval_difference_power m G hω]
    exact mul_pos (pow_pos (sub_pos.mpr hw) _) heG
  have he := eval_gap_of_interval hrec' hcop hshi hL hsep hsup
    (show (0 : ℚ) ≤ (3 : ℚ) ^ m * (A : ℚ) by positivity) hHB hstrict hseed hwpos hω (by linarith) hJpos
  have hFeval : eval (fun r => ω ^ r.val) F ≤ (A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val := by
    rw [eval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm (A : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hF r).2) (pow_nonneg hwpos.le _)
  change _ ≤ eval (fun r => ω ^ r.val) ((dyadicDifference ^ m) F) at he
  rw [eval_difference_power m F hω] at he
  refine ⟨hgap, (mul_le_mul_iff_left₀ hspos).mp (he.trans ?_)⟩
  calc
    _ ≤ (ω - 1) ^ m * ((A : ℝ) * ∑ r : Fin (k + 1), ω ^ r.val) :=
      mul_le_mul_of_nonneg_left hFeval (pow_nonneg (sub_nonneg.mpr hw.le) _)
    _ = _ := by ring

/-- A centered cycle with the stated rank support and modular separation has an inverse-power spectral gap. -/
theorem centered_cycle_gap_of_interval {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hm : 0 < m) (hsep : ModularSeparation k s (width + m) (L + q))
    (hsupport : ∀ r, forcing C hcop 0 r ≠ 1 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : ((3 : ℚ) ^ m * (A : ℚ)) * ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ m := by
  have hF (r : Fin (k + 1)) : 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ A :=
    ⟨one_le_pow₀ (by norm_num), hA r⟩
  have he : (phaseRank k s hcop).symm 0 = 0 := by
    apply (phaseRank k s hcop).injective
    simp [phaseRank_apply, rankAt]
  have hF0 : forcing C hcop 0 0 = 1 := by
    simp [forcing, he, height, C.cumulative_zero, clock_zero]
  obtain ⟨hpos, hgap⟩ := stencil_gap_of_interval (recurrence_centered C hcop hcenter) hcop hslo hshi
    hL hm hsep hsupport hF hF0 (liftedState_positive C hcop 0) hstrict hw hω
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


#print axioms blockSchedule_of_separated_translates
#print axioms preceding_gap_of_separated_translates
#print axioms predecessor_iterate
#print axioms separated_visits_of_modular_separation
#print axioms interval_block_schedule
#print axioms eval_gap_of_interval
#print axioms difference_power_support
#print axioms difference_power_support_of_eq_one
#print axioms difference_power_zero_parity
#print axioms nonzero_at_zero_of_difference_forcing
#print axioms difference_power_abs_le
#print axioms stencil_gap_of_interval
#print axioms centered_cycle_gap_of_interval

end CollatzConjecture.RankIntervals
