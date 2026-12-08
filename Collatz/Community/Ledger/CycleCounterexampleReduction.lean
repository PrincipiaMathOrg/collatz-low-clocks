import Collatz.Community.Ledger.CyclesThrough252
import Collatz.Community.Ledger.PrimitiveCycleReduction
import Collatz.Community.Ledger.KraftFourBound

set_option exponentiation.threshold 1024

/-!
# Exact remaining cycle candidates and global exponent-density exclusions

A certified multiplier gap gives an unbounded-length rational slope bound and
a minimum density of exponent one. Primitive representative existence connects
all checked shape, physical-phase and matching restrictions to NoNontrivialCycle.
-/

namespace CollatzConjecture.CycleCounterexampleReduction

theorem exponent_sum_lt_of_gap (B P Q k s : ℕ) (hk : 0 < k)
    (hbound : B ^ k * 2 ^ s ≤ (3 * B + 1) ^ k)
    (hgap : (3 * B + 1) ^ P < B ^ P * 2 ^ Q) : P * s < Q * k := by
  by_contra! hge
  have ht : (B ^ k * 2 ^ s) ^ P ≤ ((3 * B + 1) ^ k) ^ P := by gcongr
  have hu : B ^ (P * k) * 2 ^ (P * s) ≤ (3 * B + 1) ^ (P * k) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using ht
  have hs : (2 : ℕ) ^ (Q * k) ≤ 2 ^ (P * s) :=
    Nat.pow_le_pow_right (by decide) hge
  have hstrict : (3 * B + 1) ^ (P * k) < B ^ (P * k) * 2 ^ (Q * k) := by
    have hp : ((3 * B + 1) ^ P) ^ k < (B ^ P * 2 ^ Q) ^ k := by gcongr
    simpa only [mul_pow, ← pow_mul] using hp
  have hbad := (Nat.mul_le_mul_left (B ^ (P * k)) hs).trans hu
  exact (not_lt_of_ge hbad) hstrict

set_option maxRecDepth 10000 in
theorem firstSum_two_hundred : CycleHeightGap.firstSum 200 = 317 := by decide

theorem slope_gap_12825 :
    (3 * 12825 + 1 : ℕ) ^ 200 < 12825 ^ 200 * 2 ^ 317 := by
  have h := (CycleHeightGap.gapCheck_spec 12825 252).mp
    CyclesThrough252.gapCheck_12825_252 200 (by decide) (by decide)
  rwa [firstSum_two_hundred] at h

theorem nontrivial_sum_ratio (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 200 * w.sum < 317 * w.length := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  exact exponent_sum_lt_of_gap 12825 200 317 w.length w.sum
    (List.length_pos_iff.mpr hw)
    (CyclesThrough252.nontrivial_multiplier_bound w hpos hd hi hne) slope_gap_12825

theorem twice_length_le_sum_add_count_one (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a) :
    2 * w.length ≤ w.sum + w.count 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun b hb => hpos b (List.mem_cons_of_mem a hb))
    by_cases h : a = 1
    · subst a
      have hc : (1 :: w).count 1 = w.count 1 + 1 := by simp
      rw [List.length_cons, List.sum_cons, hc]
      omega
    · have hc : (a :: w).count 1 = w.count 1 := by simp [h]
      rw [List.length_cons, List.sum_cons, hc]
      omega

theorem nontrivial_one_density (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 83 * w.length < 200 * w.count 1 := by
  have hm := twice_length_le_sum_add_count_one w hpos
  have hs := nontrivial_sum_ratio w hpos hd hi hne
  omega

theorem root_eq_one_of_few_ones (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hcount : 200 * w.count 1 ≤ 83 * w.length) : cycleRoot w = 1 := by
  by_contra hne
  have h := nontrivial_one_density w hpos hd hi hne
  omega

#print axioms exponent_sum_lt_of_gap
#print axioms slope_gap_12825
#print axioms nontrivial_sum_ratio
#print axioms nontrivial_one_density
#print axioms root_eq_one_of_few_ones


open BinaryAlphabet PrimitiveCycleReduction

theorem nontrivial_length_ge_253 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 253 ≤ w.length := by
  by_contra! hshort
  exact hne (CyclesThrough252.root_length_le_252 w (by omega) hpos hd hi)

theorem nontrivial_count_one_ge_105 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 105 ≤ w.count 1 := by
  have hk := nontrivial_length_ge_253 w hpos hd hi hne
  have hq := nontrivial_one_density w hpos hd hi hne
  omega

theorem root_eq_one_of_count_one_le_104 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hcount : w.count 1 ≤ 104) : cycleRoot w = 1 := by
  by_contra hne
  have hq := nontrivial_count_one_ge_105 w hpos hd hi hne
  omega

/-- Every actual nontrivial cycle has a representative satisfying all these
checked restrictions. Refuting this exact form is the remaining cycle goal. -/
structure Counterexample (w : List ℕ) : Prop where
  exponents_pos : ∀ a ∈ w, 0 < a
  primitive : PrimitiveRotations w
  denominator_pos : 0 < cycleDenominator w
  integral : (cycleRoot w).den = 1
  nontrivial : cycleRoot w ≠ 1
  root_positive : 0 < cycleRoot w
  length_ge : 253 ≤ w.length
  sum_lower : w.length < w.sum
  sum_upper : w.sum < 2 * w.length
  sum_ratio : 200 * w.sum < 317 * w.length
  one_density : 83 * w.length < 200 * w.count 1
  count_one_ge : 105 ≤ w.count 1
  phase_injective : Function.Injective (phaseHeight w)
  phase_odd : ∀ i : Fin w.length, ¬Even (phaseHeight w i)
  phase_above : ∀ i : Fin w.length, 12825 < phaseHeight w i
  multiplier_bound : 12825 ^ w.length * 2 ^ w.sum ≤ (3 * 12825 + 1 : ℕ) ^ w.length
  matching : ∀ L : ℕ, L ≤ w.length → 4 ^ L < w.length →
    ∃ i j : Fin w.length, w.rotate i.val ≠ w.rotate j.val ∧
      (w.rotate i.val).take L = (w.rotate j.val).take L

theorem counterexample_of_primitive (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) : Counterexample w := by
  obtain ⟨hslo, hshi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hne
  refine {
    exponents_pos := hpos
    primitive := hp
    denominator_pos := hd
    integral := hi
    nontrivial := hne
    root_positive := ?_
    length_ge := nontrivial_length_ge_253 w hpos hd hi hne
    sum_lower := hslo
    sum_upper := hshi
    sum_ratio := nontrivial_sum_ratio w hpos hd hi hne
    one_density := nontrivial_one_density w hpos hd hi hne
    count_one_ge := nontrivial_count_one_ge_105 w hpos hd hi hne
    phase_injective := phaseHeight_injective w hd hpos hp
    phase_odd := phaseHeight_not_even w hpos hd hi
    phase_above := ?_
    multiplier_bound := CyclesThrough252.nontrivial_multiplier_bound w hpos hd hi hne
    matching := ?_
  }
  · rw [cycleRoot_eq_cycleValue hd hi]
    exact_mod_cast cycleValue_pos hd hi
  · intro i
    rw [phaseHeight_eq_cycleValue_rotate w hd hi i]
    have hdr : 0 < cycleDenominator (w.rotate i.val) := by
      rwa [cycleDenominator_list_rotate]
    have hir : (cycleRoot (w.rotate i.val)).den = 1 := by
      rw [cycleRoot_den_list_rotate w i.val hd]
      exact hi
    have hbad := not_reachesOne_rotate w i.val i.isLt hpos hd hi hne
    by_contra! hsmall
    exact hbad (CyclesThrough252.lowConverges _ (cycleValue_pos hdr hir) hsmall)
  · intro L hL hlarge
    exact KraftFourBound.exists_matching_rotation_prefix_four_pow w L hpos hshi.le hL hlarge hp

theorem exists_reduced_counterexample (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    ∃ u : List ℕ, u.length ≤ w.length ∧ cycleRoot u = cycleRoot w ∧ Counterexample u := by
  obtain ⟨u, _, hul, hupos, hup, hud, hui, hur⟩ :=
    exists_primitive_representative w hpos hd hi
  have hune : cycleRoot u ≠ 1 := by
    intro he
    exact hne (hur.symm.trans he)
  exact ⟨u, hul, hur, counterexample_of_primitive u hupos hup hud hui hune⟩

theorem noNontrivialCycle_iff_no_reduced_counterexample :
    NoNontrivialCycle ↔ ¬∃ w : List ℕ, Counterexample w := by
  constructor
  · intro hc ⟨w, hw⟩
    have hne : w ≠ [] := by
      intro he
      have hd := hw.denominator_pos
      simp [he, cycleDenominator] at hd
    exact hw.nontrivial
      ((integralCycleWordExclusion_iff_noNontrivialCycle.mpr hc) w hne
        hw.exponents_pos hw.denominator_pos hw.integral)
  · intro hn
    apply primitive_exclusion_iff_noNontrivialCycle.mp
    intro w _ hpos hp hd hi
    by_contra hne
    exact hn ⟨w, counterexample_of_primitive w hpos hp hd hi hne⟩

theorem exists_counterexample_of_not_noNontrivialCycle (hn : ¬NoNontrivialCycle) :
    ∃ w : List ℕ, Counterexample w := by
  classical
  by_contra he
  exact hn (noNontrivialCycle_iff_no_reduced_counterexample.mpr he)

#print axioms nontrivial_count_one_ge_105
#print axioms root_eq_one_of_count_one_le_104
#print axioms counterexample_of_primitive
#print axioms exists_reduced_counterexample
#print axioms noNontrivialCycle_iff_no_reduced_counterexample

end CollatzConjecture.CycleCounterexampleReduction
