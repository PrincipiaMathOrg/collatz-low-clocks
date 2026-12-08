import Collatz.Community.Ledger.CyclicReciprocalBudget
import Collatz.Community.Ledger.PrimitiveShortcutCycle
import Collatz.Community.Ledger.AllPeriodCycleNormalization

/-!
# Unconditional primitive-cycle defect decay

Supporting the existing Cycle Arithmetic route. Uniform reciprocal tails
and deterministic primitive-orbit periods yield an unconditional asymptotic
restriction. No finite convergence hypothesis, additional route, or cycle
exclusion is introduced. The period threshold is potentially ineffective.
This is a formal proof contribution, without a literature-novelty claim.
-/

/-!
Uniform reciprocal tails from dyadic compression.  The finite summation keeps
both endpoint terms, so the population below the cutoff cancels completely.
-/

namespace CollatzConjecture.UniformCycleTail

open Finset Function
noncomputable section

set_option maxHeartbeats 1200000

/-- Population below a dyadic height. -/
def dyadicCount (S : Finset ℕ) (L : ℕ) : ℕ :=
  (S.filter (fun n => n < 2 ^ L)).card

/-- Summing a contracting recurrence retains its favorable terminal term. -/
theorem contracting_recurrence_sum (d p : ℕ → ℝ) (K : ℕ)
    (hrec : ∀ j < K, d (j + 1) ≤ d j / 2 + p j) :
    (∑ j ∈ range K, d (j + 1)) + d K ≤
      d 0 + 2 * ∑ j ∈ range K, p j := by
  have hs := sum_le_sum (s := range K) (fun j hj => hrec j (mem_range.mp hj))
  simp only [sum_add_distrib, ← sum_div] at hs
  have he : (∑ j ∈ range K, d j) + d K =
      d 0 + ∑ j ∈ range K, d (j + 1) := by
    rw [← sum_range_succ, sum_range_succ', add_comm]
  linarith

/-- A reciprocal tail is bounded by twice the compression errors.  This is a
finite identity: `K` only needs to cover the finite set, and no limiting
argument or minimum-height assumption on the set is required. -/
theorem reciprocal_tail_of_recurrence (S : Finset ℕ) (L K : ℕ) (p : ℕ → ℝ)
    (hpos : ∀ n ∈ S, 0 < n)
    (hcover : ∀ n ∈ S, n < 2 ^ (L + K))
    (hrec : ∀ j < K,
      (dyadicCount S (L + j + 1) : ℝ) ≤ dyadicCount S (L + j) +
        (2 : ℝ) ^ (L + j + 1) * p j) :
    (∑ n ∈ S.filter (fun n => 2 ^ L ≤ n), 1 / (n : ℝ)) ≤
      2 * ∑ j ∈ range K, p j := by
  classical
  let J := S.filter (fun n => 2 ^ L ≤ n)
  let b : ℕ → ℕ := fun n => n.log2 - L
  let d : ℕ → ℝ := fun j => (dyadicCount S (L + j) : ℝ) / (2 : ℝ) ^ (L + j)
  have hmap (n : ℕ) (hn : n ∈ J) : b n ∈ range K := by
    obtain ⟨hs,hl⟩ := mem_filter.mp hn
    have hh := (Nat.log2_lt (hpos n hs).ne').mpr (hcover n hs)
    have hlo : L ≤ n.log2 := (Nat.le_log2 (hpos n hs).ne').mpr hl
    dsimp [b]
    exact mem_range.mpr (by omega)
  have hpart := sum_fiberwise_of_maps_to hmap (fun n => 1 / (n : ℝ))
  have hshell : (∑ n ∈ J, 1 / (n : ℝ)) ≤
      ∑ j ∈ range K, (2 * d (j + 1) - d j) := by
    rw [← hpart]
    apply sum_le_sum
    intro j hj
    let I := J.filter (fun n => b n = j)
    let A := S.filter (fun n => n < 2 ^ (L + j + 1))
    let B := S.filter (fun n => n < 2 ^ (L + j))
    have hlog (n : ℕ) (hn : n ∈ I) : n.log2 = L + j := by
      obtain ⟨hn,hj⟩ := mem_filter.mp hn
      obtain ⟨hs,hl⟩ := mem_filter.mp hn
      have hh : L ≤ n.log2 := (Nat.le_log2 (hpos n hs).ne').mpr hl
      change n.log2 - L = j at hj
      omega
    have hsmall : A.filter (fun n => n < 2 ^ (L + j)) = B := by
      ext n
      simp only [A, B, mem_filter]
      have hp : (2 : ℕ) ^ (L + j) ≤ 2 ^ (L + j + 1) := by
        exact Nat.pow_le_pow_right (by decide) (by omega)
      constructor
      · rintro ⟨⟨hs, _⟩, hn⟩
        exact ⟨hs, hn⟩
      · rintro ⟨hs, hn⟩
        exact ⟨⟨hs, hn.trans_le hp⟩, hn⟩
    have hlarge : A.filter (fun n => ¬ n < 2 ^ (L + j)) = I := by
      ext n
      simp only [A, I, J, mem_filter]
      constructor
      · rintro ⟨⟨hs,hu⟩,hl⟩
        have hn := hpos n hs
        have hloglo : L + j ≤ n.log2 := (Nat.le_log2 hn.ne').mpr (by omega)
        have hloghi : n.log2 < L + j + 1 := (Nat.log2_lt hn.ne').mpr hu
        have hh : n.log2 = L + j := by omega
        have hp : (2 : ℕ) ^ L ≤ 2 ^ (L + j) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        refine ⟨⟨hs, by omega⟩, ?_⟩
        dsimp [b]
        omega
      · rintro ⟨⟨hs,hl⟩,hb⟩
        have hn := hpos n hs
        have hlo : L ≤ n.log2 := (Nat.le_log2 hn.ne').mpr hl
        change n.log2 - L = j at hb
        have hh : n.log2 = L + j := by omega
        exact ⟨⟨hs, (Nat.log2_lt hn.ne').mp (by omega)⟩,
          not_lt.mpr ((Nat.le_log2 hn.ne').mp (by omega))⟩
    have hc : (I.card : ℝ) + B.card = A.card := by
      have hh := card_filter_add_card_filter_not (s := A) (fun n => n < 2 ^ (L + j))
      rw [hsmall, hlarge] at hh
      exact_mod_cast (by omega : I.card + B.card = A.card)
    have hp : (2 : ℝ) ^ (L + (j + 1)) = (2 : ℝ) ^ (L + j) * 2 := by
      rw [show L + (j + 1) = L + j + 1 by omega, pow_succ]
    change (∑ n ∈ I, 1 / (n : ℝ)) ≤ _
    calc
      _ ≤ ∑ _n ∈ I, 1 / (2 : ℝ) ^ (L + j) := by
        apply sum_le_sum
        intro n hn
        have hs : n ∈ S := (mem_filter.mp (mem_filter.mp hn).1).1
        have hh : 2 ^ (L + j) ≤ n :=
          (Nat.le_log2 (hpos n hs).ne').mp (by rw [hlog n hn])
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hh)
      _ = (I.card : ℝ) / (2 : ℝ) ^ (L + j) := by simp [div_eq_mul_inv]
      _ = 2 * d (j + 1) - d j := by
        dsimp [d, dyadicCount] at *
        change (I.card : ℝ) + (S.filter (fun n => n < 2 ^ (L + j))).card =
          (S.filter (fun n => n < 2 ^ (L + j + 1))).card at hc
        rw [hp]
        field_simp
        simp only [Nat.add_assoc] at hc ⊢
        nlinarith [hc]
  have hnormalized (j : ℕ) (hj : j < K) : d (j + 1) ≤ d j / 2 + p j := by
    have hh := div_le_div_of_nonneg_right (hrec j hj)
      (show (0 : ℝ) ≤ 2 ^ (L + j + 1) by positivity)
    have hp : (2 : ℝ) ^ (L + j + 1) = (2 : ℝ) ^ (L + j) * 2 := pow_succ _ _
    dsimp [d]
    rw [show L + (j + 1) = L + j + 1 by omega]
    rw [add_div, mul_div_cancel_left₀ _ (by positivity), hp] at hh
    simpa only [div_div, hp] using hh
  have hsum := contracting_recurrence_sum d p K hnormalized
  have he : (∑ j ∈ range K, d j) + d K =
      d 0 + ∑ j ∈ range K, d (j + 1) := by
    rw [← sum_range_succ, sum_range_succ', add_comm]
  simp only [sum_sub_distrib, ← mul_sum] at hshell
  change (∑ n ∈ J, 1 / (n : ℝ)) ≤ _
  linarith

private theorem grouped_geometric (q : ℝ) (n : ℕ) :
    (∑ j ∈ range (8 * n), q ^ (j / 8)) = 8 * ∑ j ∈ range n, q ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have he : (∑ j ∈ range 8, q ^ ((8 * n + j) / 8)) = 8 * q ^ n := by
      have hh : ∀ j ∈ range 8, (8 * n + j) / 8 = n := by
        intro j hj
        have := mem_range.mp hj
        omega
      simp only [sum_congr rfl (fun j hj => congrArg (fun t => q ^ t) (hh j hj)),
        sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
    rw [he, sum_range_succ]
    ring

private theorem geometric_div_eight_sum_le (n : ℕ) :
    (∑ j ∈ range n, (777 / 1000 : ℝ) ^ (j / 8)) ≤ 8 / (1 - 777 / 1000) := by
  have hs : Summable (fun j : ℕ => (777 / 1000 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb := hs.sum_le_tsum (range n) (by intro j hj; positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 777 / 1000)
    (by norm_num : (777 / 1000 : ℝ) < 1)] at hb
  calc
    _ ≤ ∑ j ∈ range (8 * n), (777 / 1000 : ℝ) ^ (j / 8) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = 8 * ∑ j ∈ range n, (777 / 1000 : ℝ) ^ j := grouped_geometric _ _
    _ ≤ _ := by nlinarith only [hb]

/-- Explicit uniform reciprocal-tail envelope. -/
def geometricTailBound (L : ℕ) : ℝ :=
  16 * (777 / 1000 : ℝ) ^ ((L + 1) / 8) / (1 - 777 / 1000)

theorem twice_geometric_cap_sum_le (L K : ℕ) :
    2 * (∑ j ∈ range K, (777 / 1000 : ℝ) ^ ((L + j + 1) / 8)) ≤
      geometricTailBound L := by
  have hs : (∑ j ∈ range K, (777 / 1000 : ℝ) ^ ((L + j + 1) / 8)) ≤
      (777 / 1000 : ℝ) ^ ((L + 1) / 8) *
        ∑ j ∈ range K, (777 / 1000 : ℝ) ^ (j / 8) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← pow_add]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    omega
  have ht := mul_le_mul_of_nonneg_left (geometric_div_eight_sum_le K)
    (show (0 : ℝ) ≤ (777 / 1000) ^ ((L + 1) / 8) by positivity)
  calc
    _ ≤ 2 * ((777 / 1000 : ℝ) ^ ((L + 1) / 8) * (8 / (1 - 777 / 1000))) :=
      mul_le_mul_of_nonneg_left (hs.trans ht) (by norm_num)
    _ = geometricTailBound L := by unfold geometricTailBound; ring

/-- The large-scale branch of the accepted compression recurrence, with its
private table implementation eliminated by definitional unfolding. -/
theorem large_count_recurrence {S : Finset ℕ}
    (hc : ∀ n ∈ S, shortcutStep n ∈ S) (hi : Set.InjOn shortcutStep S)
    {L : ℕ} (hL : 200 ≤ L) :
    (dyadicCount S L : ℝ) ≤ dyadicCount S (L - 1) +
      (2 : ℝ) ^ L * (777 / 1000 : ℝ) ^ (L / 8) := by
  have hrec := CycleOccupation.count_recurrence hc hi (L := L) (by omega)
  change (dyadicCount S L : ℝ) ≤ dyadicCount S (L - 1) + (2 : ℝ) ^ L *
    (((if L < 112 then _ else if L < 200 then _
      else (777 / 1000 : ℚ) ^ (L / 8)) : ℚ) : ℝ) at hrec
  simpa only [ite_eq_right (show ¬ L < 112 by omega), ite_eq_right (show ¬ L < 200 by omega),
    Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hrec

/-- Every finite positive shortcut permutation has the same decaying tail
envelope, regardless of its period and of the states below the cutoff. -/
theorem high_reciprocal_sum_le {S : Finset ℕ}
    (hpos : ∀ n ∈ S, 0 < n) (hc : ∀ n ∈ S, shortcutStep n ∈ S)
    (hi : Set.InjOn shortcutStep S) {L : ℕ} (hL : 200 ≤ L) :
    (∑ n ∈ S.filter (fun n => 2 ^ L ≤ n), 1 / (n : ℝ)) ≤
      geometricTailBound L := by
  let K := S.sup Nat.log2 + 1
  have hcover (n : ℕ) (hn : n ∈ S) : n < 2 ^ (L + K) := by
    apply (Nat.log2_lt (hpos n hn).ne').mp
    have hh : n.log2 ≤ S.sup Nat.log2 := le_sup (f := Nat.log2) hn
    dsimp [K]
    omega
  apply (reciprocal_tail_of_recurrence S L K
    (fun j => (777 / 1000 : ℝ) ^ ((L + j + 1) / 8)) hpos hcover ?_).trans
    (twice_geometric_cap_sum_le L K)
  intro j hj
  have hh := large_count_recurrence hc hi (L := L + j + 1) (by omega)
  simpa only [show L + j + 1 - 1 = L + j by omega] using hh

open Filter Topology

theorem geometricTailBound_tendsto_zero :
    Tendsto geometricTailBound atTop (𝓝 0) := by
  change Tendsto (fun L : ℕ =>
    16 * (777 / 1000 : ℝ) ^ ((L + 1) / 8) / (1 - 777 / 1000)) atTop (𝓝 0)
  have he : Tendsto (fun L : ℕ => (L + 1) / 8) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide : (8 : ℕ) ≠ 0)).comp
      (tendsto_add_atTop_nat 1)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 777 / 1000)
    (by norm_num : (777 / 1000 : ℝ) < 1)).comp he
  simpa only [geometricTailBound, Function.comp_def, mul_zero, zero_div] using
    (hp.const_mul 16).div_const (1 - 777 / 1000)

/-- Uniform integrability of reciprocal height over all finite positive
shortcut permutation cycles.  There is no finite-convergence premise. -/
theorem reciprocal_tail_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ S : Finset ℕ,
      (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, shortcutStep n ∈ S) →
      Set.InjOn shortcutStep S →
      (∑ n ∈ S.filter (fun n => 2 ^ L ≤ n), 1 / (n : ℝ)) < ε := by
  have he := geometricTailBound_tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp he
  refine ⟨max 200 L0, ?_⟩
  intro S hpos hc hi
  exact (high_reciprocal_sum_le hpos hc hi (le_max_left _ _)).trans_lt
    (hL0 _ (le_max_right _ _))

end
end CollatzConjecture.UniformCycleTail

/-! Deterministic escape of the minimum as a primitive integral cycle's
odd period grows. No convergence verification is assumed. The period
threshold is finite but uses noncomputable least periods of small states.
The cyclic-orbit hypothesis is essential; finite permutation sets can be
unions of unrelated cycles.
-/

namespace CollatzConjecture.UniformCycleTail

open scoped BigOperators
open Function BinaryAlphabet

/-- A deterministic map restricted to one injective cyclic enumeration has
least period exactly the size of that enumeration, at every phase. -/
theorem minimalPeriod_of_injective_cycle {α : Type*} {k : ℕ} (hk : 0 < k)
    (f : α → α) (x : Fin k → α) (hinj : Function.Injective x)
    (hedge : ∀ i, f (x i) = x (finRotate k i)) (i : Fin k) :
    Function.minimalPeriod f (x i) = k := by
  let : NeZero k := ⟨hk.ne'⟩
  have hiter (m : ℕ) : f^[m] (x i) = x ((finRotate k)^[m] i) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hedge,
        Function.iterate_succ_apply']
  have hval (m : ℕ) : ((finRotate k)^[m] i).val = (i.val + m) % k := by
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [Function.iterate_succ_apply', finRotate_apply]
      simpa only [Fin.val_add, Fin.val_one', ih, Nat.add_assoc] using
        (Nat.add_mod (i.val + m) 1 k).symm
  have hperiod : Function.IsPeriodicPt f k (x i) := by
    change f^[k] (x i) = x i
    rw [hiter]
    congr 1
    apply Fin.ext
    rw [hval]
    simp [Nat.mod_eq_of_lt i.isLt]
  have hpositive := hperiod.minimalPeriod_pos hk
  have hle := hperiod.minimalPeriod_le hk
  apply Nat.le_antisymm hle
  by_contra! hsmall
  have hreturn : f^[Function.minimalPeriod f (x i)] (x i) = x i :=
    Function.iterate_minimalPeriod
  rw [hiter] at hreturn
  have hrotate := hinj hreturn
  have hmod : (i.val + Function.minimalPeriod f (x i)) % k = i.val := by
    rw [← hval, hrotate]
  have hcancel : Nat.ModEq k (Function.minimalPeriod f (x i)) 0 :=
    Nat.ModEq.add_left_cancel' i.val (by
      simpa only [Nat.ModEq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] using hmod)
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hsmall, Nat.zero_mod] at hcancel
  omega

/-- This finite threshold depends only on the deterministic map and the
finite set of forbidden small states; it contains no orbit bound premise. -/
noncomputable def periodEscapeThreshold (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  1 + ∑ n ∈ Finset.range N, Function.minimalPeriod f n

theorem floor_of_periodEscapeThreshold {f : ℕ → ℕ} {N k : ℕ}
    {x : Fin k → ℕ} (hk : 0 < k) (hinj : Function.Injective x)
    (hedge : ∀ i, f (x i) = x (finRotate k i))
    (hlarge : periodEscapeThreshold f N ≤ k) (i : Fin k) : N ≤ x i := by
  by_contra! hsmall
  have hterm : Function.minimalPeriod f (x i) ≤
      ∑ n ∈ Finset.range N, Function.minimalPeriod f n :=
    Finset.single_le_sum (fun n _ => Nat.zero_le _)
      (Finset.mem_range.mpr hsmall)
  rw [minimalPeriod_of_injective_cycle hk f x hinj hedge i] at hterm
  unfold periodEscapeThreshold at hlarge
  omega

/-- The deterministic first odd return, defined even at states that are
not themselves odd. Its only use below is on actual positive odd phases. -/
def oddReturn (n : ℕ) : ℕ := ordCompl[2] (3 * n + 1)

theorem oddReturn_phase (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (i : Fin w.length) :
    oddReturn (phaseHeight w i) = phaseHeight w (finRotate w.length i) := by
  have hedge := SingleWindowCycles.actual_edge w hd hi i
  have hodd := SingleWindowCycles.phase_odd w ha hd hi (finRotate w.length i)
  unfold oddReturn
  rw [← hedge]
  exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hodd.not_two_dvd_nat

/-- Every actual odd phase has least odd-return period equal to the
primitive word length. In particular, a repeated traversal is excluded. -/
theorem phase_minimalPeriod (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    Function.minimalPeriod oddReturn (phaseHeight w i) = w.length := by
  apply minimalPeriod_of_injective_cycle
    (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) oddReturn (phaseHeight w)
    (phaseHeight_injective w hd ha hp)
  exact oddReturn_phase w ha hd hi

/-- Primitive positive integral cycle words of sufficiently large odd
period have every actual odd phase above any prescribed finite floor. -/
theorem primitive_phase_floor (N : ℕ) (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hlarge : periodEscapeThreshold oddReturn N ≤ w.length)
    (i : Fin w.length) : N ≤ phaseHeight w i := by
  apply floor_of_periodEscapeThreshold
    (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    (phaseHeight_injective w hd ha hp) (oddReturn_phase w ha hd hi) hlarge

theorem primitive_states_floor (N : ℕ) (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hlarge : periodEscapeThreshold oddReturn N ≤ w.length) :
    ∀ n ∈ PrimitiveShortcutCycle.states w, N ≤ n := by
  intro n hn
  exact PrimitiveShortcutCycle.states_floor w N
    (primitive_phase_floor N w ha hp hd hi hlarge) hn

/-- Existential consumer with no convergence or externally supplied state
floor. The threshold may be ineffective because small least periods are. -/
theorem exists_period_escape (N : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) → PrimitiveRotations w →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → K ≤ w.length →
      (∀ i : Fin w.length, N ≤ phaseHeight w i) ∧
      ∀ n ∈ PrimitiveShortcutCycle.states w, N ≤ n := by
  refine ⟨periodEscapeThreshold oddReturn N, ?_, ?_⟩
  · unfold periodEscapeThreshold
    omega
  · intro w ha hp hd hi hlarge
    exact ⟨primitive_phase_floor N w ha hp hd hi hlarge,
      primitive_states_floor N w ha hp hd hi hlarge⟩

end CollatzConjecture.UniformCycleTail

/-!
# Unconditional asymptotic normalization of primitive integer cycles

The threshold is existential and need not be computable from this proof.
No finite convergence range is assumed. The result constrains hypothetical
cycles; it does not exclude primitive candidates at their first admissible sum.
-/

namespace CollatzConjecture.AsymptoticCycleNormalization

open BinaryAlphabet

noncomputable def logarithmicDefect (w : List ℕ) : ℝ :=
  (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3

theorem logarithmicDefect_pos (w : List ℕ)
    (hd : 0 < cycleDenominator w) : 0 < logarithmicDefect w := by
  have hp : (3 : ℝ) ^ w.length < 2 ^ w.sum := by
    exact_mod_cast sub_pos.mp hd
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ w.length) hp
  rw [Real.log_pow, Real.log_pow] at hl
  unfold logarithmicDefect
  linarith

/-- The logarithmic defect tends to zero uniformly over actual primitive
integer cycle words as their odd periods tend to infinity. The threshold
is derived, and no convergence verification or state-floor premise is
passed by the caller. -/
theorem eventually_logarithmicDefect_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) → PrimitiveRotations w →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → K ≤ w.length →
      0 < logarithmicDefect w ∧ logarithmicDefect w < ε := by
  obtain ⟨L, hL⟩ := UniformCycleTail.reciprocal_tail_uniform (4 * ε) (by positivity)
  obtain ⟨K, hKpos, hK⟩ := UniformCycleTail.exists_period_escape (2 ^ L)
  refine ⟨K, hKpos, ?_⟩
  intro w ha hp hd hi hlarge
  refine ⟨logarithmicDefect_pos w hd, ?_⟩
  have hfloor := (hK w ha hp hd hi hlarge).2
  have hfilter : (PrimitiveShortcutCycle.states w).filter
      (fun n => 2 ^ L ≤ n) = PrimitiveShortcutCycle.states w :=
    Finset.filter_eq_self.mpr hfloor
  have htail := hL (PrimitiveShortcutCycle.states w)
    (fun n hn => PrimitiveShortcutCycle.states_positive w hd hn)
    (fun n hn => PrimitiveShortcutCycle.states_closed w ha hd hi hn)
    (PrimitiveShortcutCycle.states_inj w ha hd hi hp)
  rw [hfilter] at htail
  have hdef := PrimitiveShortcutCycle.quarter_defect_bound w ha hp hd hi
  change logarithmicDefect w ≤ _ at hdef
  linarith

/-- Beyond one finite, potentially ineffective odd-period threshold,
every primitive positive integer cycle has exactly its first admissible
halving total. No convergence verification is a hypothesis. -/
theorem eventually_sum_eq_firstSum :
    ∃ K : ℕ, 0 < K ∧ ∀ w : List ℕ,
      (∀ a ∈ w, 0 < a) → PrimitiveRotations w →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → K ≤ w.length →
      w.sum = CycleHeightGap.firstSum w.length := by
  obtain ⟨K, hKpos, hK⟩ := UniformCycleTail.exists_period_escape (2 ^ 69)
  refine ⟨K, hKpos, ?_⟩
  intro w ha hp hd hi hlarge
  apply AllPeriodCycleNormalization.exponent_eq_firstSum
    (by exact_mod_cast sub_pos.mp hd)
  have hdef := AllPeriodCycleNormalization.primitive_defect_lt_three_fifths
    w ha hp hd hi (hK w ha hp hd hi hlarge).1
  linarith [Real.log_two_gt_d9]

end CollatzConjecture.AsymptoticCycleNormalization

#print axioms CollatzConjecture.UniformCycleTail.contracting_recurrence_sum
#print axioms CollatzConjecture.UniformCycleTail.reciprocal_tail_of_recurrence
#print axioms CollatzConjecture.UniformCycleTail.twice_geometric_cap_sum_le
#print axioms CollatzConjecture.UniformCycleTail.large_count_recurrence
#print axioms CollatzConjecture.UniformCycleTail.high_reciprocal_sum_le
#print axioms CollatzConjecture.UniformCycleTail.geometricTailBound_tendsto_zero
#print axioms CollatzConjecture.UniformCycleTail.reciprocal_tail_uniform
#print axioms CollatzConjecture.UniformCycleTail.minimalPeriod_of_injective_cycle
#print axioms CollatzConjecture.UniformCycleTail.floor_of_periodEscapeThreshold
#print axioms CollatzConjecture.UniformCycleTail.oddReturn_phase
#print axioms CollatzConjecture.UniformCycleTail.phase_minimalPeriod
#print axioms CollatzConjecture.UniformCycleTail.primitive_phase_floor
#print axioms CollatzConjecture.UniformCycleTail.primitive_states_floor
#print axioms CollatzConjecture.UniformCycleTail.exists_period_escape
#print axioms CollatzConjecture.AsymptoticCycleNormalization.logarithmicDefect_pos
#print axioms CollatzConjecture.AsymptoticCycleNormalization.eventually_logarithmicDefect_lt
#print axioms CollatzConjecture.AsymptoticCycleNormalization.eventually_sum_eq_firstSum
