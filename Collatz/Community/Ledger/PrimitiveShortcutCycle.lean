import Mathlib
import Collatz.Community.Ledger.SingleWindowCycles
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.CycleHarmonic

/-!
# Actual primitive odd words as full shortcut permutation cycles

Every positive primitive integral-root word supplies a finite positive set
of actual shortcut states, closed and injective under the shortcut map.
The set has cardinality equal to the full exponent sum and inherits every
lower bound on the actual odd phases. Its odd states are exactly those phases.
The logarithmic cycle defect is at most one quarter of its reciprocal mass.

The construction uses disjoint dyadic packets of the actual odd phases.
It derives the intermediate even states, closure and injectivity from the
integer affine recurrence; no external state vector or normalization is given.
Primitivity is essential because repeated traversals cannot be charged once
to a finite set. The generic quarter estimate is an exact reciprocal
coboundary summed over a finite shortcut permutation set.

This complete actual-word adapter was handed off by the coordinated
cycle-occupation author. It is intended to consume that author's independent
period-free reciprocal occupation bound, yielding all-period primitive shape
normalization under an explicit large finite-convergence input. That input
and the occupation bound are not assumptions of this adapter and are not
claimed proved here. Neither unrestricted Collatz obligation is closed.

Credit: the accepted BinaryAlphabet/PrimitiveCycleReduction actual phase
APIs, CycleHarmonic log identity, and MixedResiduesMore shortcut map are
imported unchanged. No new proof route or task card is introduced.
-/

namespace CollatzConjecture.PrimitiveShortcutCycle

open Finset BinaryAlphabet MatchingBlocks

/-- The complete shortcut cycle, decomposed into the disjoint dyadic lifts
of its odd phases. The outgoing block at `i` ends at the next odd phase. -/
def states (w : List ℕ) : Finset ℕ :=
  univ.biUnion fun i : Fin w.length =>
    (range (phaseExponent w i)).image fun h =>
      2 ^ h * phaseHeight w (finRotate w.length i)

theorem mem_states (w : List ℕ) (n : ℕ) :
    n ∈ states w ↔ ∃ i : Fin w.length, ∃ h : ℕ,
      h < phaseExponent w i ∧ n = 2 ^ h * phaseHeight w (finRotate w.length i) := by
  classical
  simp [states, eq_comm]

theorem states_positive (w : List ℕ) (hd : 0 < cycleDenominator w)
    {n : ℕ} (hn : n ∈ states w) : 0 < n := by
  obtain ⟨i,h,_,rfl⟩ := (mem_states w n).mp hn
  exact mul_pos (by positivity) (phaseHeight_pos w hd _)

theorem phase_mem_states (w : List ℕ) (hu : ∀ a ∈ w, 0 < a)
    (i : Fin w.length) : phaseHeight w i ∈ states w := by
  let j := (finRotate w.length).symm i
  apply (mem_states w _).mpr
  refine ⟨j,0,phaseExponent_pos w hu j,?_⟩
  change phaseHeight w i = 2 ^ 0 *
    phaseHeight w ((finRotate w.length) ((finRotate w.length).symm i))
  rw [Equiv.apply_symm_apply]
  simp

private theorem two_power_odd_inj {h l x y : ℕ} (hx : Odd x) (hy : Odd y)
    (he : 2 ^ h * x = 2 ^ l * y) : h = l ∧ x = y := by
  have hnx : ¬2 ∣ x := hx.not_two_dvd_nat
  have hny : ¬2 ∣ y := hy.not_two_dvd_nat
  have hxy := congrArg (fun n : ℕ => ordCompl[2] n) he
  rw [Nat.ordCompl_pow_mul_of_not_dvd h Nat.prime_two hnx,
    Nat.ordCompl_pow_mul_of_not_dvd l Nat.prime_two hny] at hxy
  have hx0 : 0 < x := by have := Nat.odd_iff.mp hx; omega
  have hpow : 2 ^ h = 2 ^ l := by
    apply Nat.eq_of_mul_eq_mul_right hx0
    simpa only [hxy] using he
  exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) hpow,hxy⟩

theorem shortcut_two_power_succ (h x : ℕ) :
    shortcutStep (2 ^ (h+1) * x) = 2 ^ h * x := by
  have he : 2 ^ (h+1) * x = 2 * (2 ^ h * x) := by ring
  rw [he,shortcutStep,ite_eq_left (even_two_mul _)]
  omega

theorem shortcut_phase (w : List ℕ) (hu : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (i : Fin w.length) :
    shortcutStep (phaseHeight w i) =
      2 ^ (phaseExponent w i - 1) * phaseHeight w (finRotate w.length i) := by
  have ha := phaseExponent_pos w hu i
  have hodd := SingleWindowCycles.phase_odd w hu hd hi i
  have hedge := SingleWindowCycles.actual_edge w hd hi i
  have hp : 2 ^ phaseExponent w i = 2 * 2 ^ (phaseExponent w i - 1) := by
    calc
      _ = 2 ^ ((phaseExponent w i - 1) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ]; ring
  have he : 2 * (2 ^ (phaseExponent w i - 1) *
      phaseHeight w (finRotate w.length i)) = 3 * phaseHeight w i + 1 := by
    rw [←mul_assoc,←hp]
    exact hedge
  rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
  omega

theorem states_closed (w : List ℕ) (hu : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    {n : ℕ} (hn : n ∈ states w) : shortcutStep n ∈ states w := by
  obtain ⟨i,h,hh,rfl⟩ := (mem_states w n).mp hn
  cases h with
  | zero =>
    simp only [pow_zero,one_mul]
    rw [shortcut_phase w hu hd hi]
    exact (mem_states w _).mpr ⟨_,_,Nat.sub_lt (phaseExponent_pos w hu _) (by decide),rfl⟩
  | succ h =>
    rw [shortcut_two_power_succ]
    exact (mem_states w _).mpr ⟨i,h,by omega,rfl⟩

theorem states_floor (w : List ℕ) (B : ℕ)
    (hf : ∀ i : Fin w.length, B ≤ phaseHeight w i)
    {n : ℕ} (hn : n ∈ states w) : B ≤ n := by
  obtain ⟨i,h,_,rfl⟩ := (mem_states w n).mp hn
  exact (hf _).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem states_inj (w : List ℕ) (hu : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) : Set.InjOn shortcutStep (↑(states w) : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨i,h,hh,rfl⟩ := (mem_states w x).mp hx
  obtain ⟨j,l,hl,rfl⟩ := (mem_states w y).mp hy
  have ho (i : Fin w.length) := SingleWindowCycles.phase_odd w hu hd hi i
  cases h with
  | zero =>
    simp only [pow_zero,one_mul] at he ⊢
    cases l with
    | zero =>
      simp only [pow_zero,one_mul] at he ⊢
      have hxi : 2 * shortcutStep (phaseHeight w (finRotate w.length i)) =
          3 * phaseHeight w (finRotate w.length i) + 1 := by
        rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr (ho _))]
        have hodd := Nat.odd_iff.mp (ho (finRotate w.length i))
        omega
      have hyj : 2 * shortcutStep (phaseHeight w (finRotate w.length j)) =
          3 * phaseHeight w (finRotate w.length j) + 1 := by
        rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr (ho _))]
        have hodd := Nat.odd_iff.mp (ho (finRotate w.length j))
        omega
      omega
    | succ l =>
      rw [shortcut_phase w hu hd hi,shortcut_two_power_succ] at he
      obtain ⟨hepow,hestate⟩ := two_power_odd_inj (ho _) (ho _) he
      have hij : finRotate w.length i = j :=
        (finRotate w.length).injective (phaseHeight_injective w hd hu hp hestate)
      have ha := phaseExponent_pos w hu (finRotate w.length i)
      rw [←hij] at hl
      omega
  | succ h =>
    cases l with
    | zero =>
      simp only [pow_zero,one_mul] at he ⊢
      rw [shortcut_two_power_succ,shortcut_phase w hu hd hi] at he
      obtain ⟨hepow,hestate⟩ := two_power_odd_inj (ho _) (ho _) he
      have hij : i = finRotate w.length j :=
        (finRotate w.length).injective (phaseHeight_injective w hd hu hp hestate)
      have ha := phaseExponent_pos w hu (finRotate w.length j)
      rw [hij] at hh
      omega
    | succ l =>
      rw [shortcut_two_power_succ,shortcut_two_power_succ] at he
      obtain ⟨rfl,hestate⟩ := two_power_odd_inj (ho _) (ho _) he
      rw [hestate]

theorem states_card (w : List ℕ) (hu : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) : (states w).card = w.sum := by
  classical
  let f : (Σ i : Fin w.length, Fin (phaseExponent w i)) → ℕ :=
    fun p => 2 ^ p.2.val * phaseHeight w (finRotate w.length p.1)
  have hinj : Function.Injective f := by
    rintro ⟨i,h⟩ ⟨j,l⟩ he
    obtain ⟨hpow,hstate⟩ := two_power_odd_inj
      (SingleWindowCycles.phase_odd w hu hd hi _)
      (SingleWindowCycles.phase_odd w hu hd hi _) he
    have hij : i = j :=
      (finRotate w.length).injective (phaseHeight_injective w hd hu hp hstate)
    subst j
    have hhl : h = l := Fin.ext hpow
    subst l
    rfl
  have hset : states w = univ.image f := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,h,hh,he⟩ := (mem_states w n).mp hn
      exact mem_image.mpr ⟨⟨i,⟨h,hh⟩⟩,mem_univ _,he.symm⟩
    · intro hn
      obtain ⟨⟨i,h⟩,_,he⟩ := mem_image.mp hn
      exact (mem_states w n).mpr ⟨i,h.val,h.isLt,he.symm⟩
  rw [hset,card_image_of_injective _ hinj,card_univ,Fintype.card_sigma]
  simpa only [Fintype.card_fin] using sum_phaseExponent w


end CollatzConjecture.PrimitiveShortcutCycle

namespace CollatzConjecture.ShortcutQuarterBudget

open scoped BigOperators

/-- The reciprocal coboundary charges each odd logarithmic multiplier to one
quarter of the full shortcut occupation weight. Even inputs give equality. -/
theorem pointwise_coboundary (n : ℕ) (hn : 0 < n) :
    (if Odd n then Real.log (1 + 1 / (3 * (n : ℝ))) else 0) ≤
      (1/4 : ℝ) * (n : ℝ)⁻¹ +
        (1/4 : ℝ) * ((n : ℝ)⁻¹ - (shortcutStep n : ℝ)⁻¹) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases heven : Even n
  · have hnotodd : ¬ Odd n := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at heven
      omega
    simp only [ite_eq_right hnotodd]
    have he : 2 * shortcutStep n = n := by
      simp only [shortcutStep, ite_eq_left heven]
      rw [Nat.even_iff] at heven
      omega
    have heR : (shortcutStep n : ℝ) = (n : ℝ) / 2 := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) he
      push_cast at h
      linarith
    rw [heR]
    have hz : (1/4 : ℝ) * (n : ℝ)⁻¹ +
        (1/4 : ℝ) * ((n : ℝ)⁻¹ - ((n : ℝ) / 2)⁻¹) = 0 := by
      field_simp
      ring
    exact hz.symm.le
  · have hodd : Odd n := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at heven
      omega
    simp only [ite_eq_left hodd]
    have he : 2 * shortcutStep n = 3*n+1 := by
      simp only [shortcutStep, ite_eq_right heven]
      rw [Nat.odd_iff] at hodd
      omega
    have heR : (shortcutStep n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) he
      push_cast at h
      linarith
    have hlog := CycleHarmonic.log_multiplier_lt n hn
    have hid :
        ((1/4 : ℝ) * (n : ℝ)⁻¹ +
          (1/4 : ℝ) * ((n : ℝ)⁻¹ - (shortcutStep n : ℝ)⁻¹)) -
          (1/3 : ℝ) * (n : ℝ)⁻¹ =
          1 / (6 * (n : ℝ) * (3 * (n : ℝ) + 1)) := by
      rw [heR]
      field_simp
      ring
    have hpos : (0 : ℝ) < 1 / (6 * (n : ℝ) * (3 * (n : ℝ) + 1)) := by
      positivity
    linarith

/-- Stationarity of any finite positive shortcut permutation set bounds its
odd logarithmic multiplier sum by a quarter of the whole reciprocal mass. -/
theorem quarter_log_bound (S : Finset ℕ)
    (hpos : ∀ n ∈ S, 0 < n)
    (hclosed : ∀ n ∈ S, shortcutStep n ∈ S)
    (hinj : Set.InjOn shortcutStep (↑S : Set ℕ)) :
    (∑ n ∈ S, if Odd n then Real.log (1 + 1 / (3 * (n : ℝ))) else 0) ≤
      (∑ n ∈ S, 1 / (n : ℝ)) / 4 := by
  classical
  have himage : S.image shortcutStep = S := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr hclosed
    · rw [Finset.card_image_of_injOn hinj]
  have hstationary : (∑ n ∈ S, (shortcutStep n : ℝ)⁻¹) =
      ∑ n ∈ S, (n : ℝ)⁻¹ := by
    calc
      _ = ∑ n ∈ S.image shortcutStep, (n : ℝ)⁻¹ := by
        symm
        exact Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
      _ = _ := by rw [himage]
  have hs := Finset.sum_le_sum (s := S) (fun n hn => pointwise_coboundary n (hpos n hn))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  rw [hstationary, sub_self, mul_zero, add_zero] at hs
  calc
    _ ≤ (1/4 : ℝ) * ∑ n ∈ S, (n : ℝ)⁻¹ := hs
    _ = _ := by simp only [one_div]; ring


end CollatzConjecture.ShortcutQuarterBudget

namespace CollatzConjecture.PrimitiveShortcutCycle

open scoped BigOperators
open Finset BinaryAlphabet PrimitiveCycleReduction MatchingBlocks

/-- The odd states in the complete shortcut cycle are exactly its original
odd-return phases. No intermediate dyadic lift supplies a new odd state. -/
theorem odd_states_eq (w : List ℕ) (hu : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    (states w).filter Odd = Finset.univ.image (phaseHeight w) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hn,hnodd⟩ := Finset.mem_filter.mp hn
    obtain ⟨i,_,him⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp him
    cases h with
    | zero =>
      exact Finset.mem_image.mpr ⟨finRotate w.length i,Finset.mem_univ _,by simp⟩
    | succ h =>
      have he : Even (2^(h+1)*phaseHeight w (finRotate w.length i)) := by
        refine ⟨2^h*phaseHeight w (finRotate w.length i),?_⟩
        ring
      exact ((Nat.not_even_iff_odd.mpr hnodd) he).elim
  · intro hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨?_,Nat.not_even_iff_odd.mp (phaseHeight_not_even w hu hd hi i)⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(finRotate w.length).symm i,Finset.mem_univ _,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr (phaseExponent_pos w hu _),?_⟩
    simpa only [pow_zero,one_mul] using
      congrArg (phaseHeight w) ((finRotate w.length).apply_symm_apply i)

/-- Primitive odd phases are counted once, so summing an observable over the
odd shortcut states gives exactly its sum over the original phases. -/
theorem sum_odd_states_eq (w : List ℕ) (hu : ∀ a∈w,0<a)
    (hp : PrimitiveRotations w) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (f : ℕ→ℝ) :
    (∑ n∈states w, if Odd n then f n else 0) =
      ∑ i : Fin w.length, f (phaseHeight w i) := by
  classical
  rw [←Finset.sum_filter,odd_states_eq w hu hd hi]
  exact Finset.sum_image (fun i _ j _ hij => phaseHeight_injective w hd hu hp hij)

/-- The logarithmic cycle defect is bounded by a quarter of the reciprocal
mass of its full shortcut orbit, with every state and permutation derived
from the actual exponent word. -/
theorem quarter_defect_bound (w : List ℕ) (hu : ∀ a∈w,0<a)
    (hp : PrimitiveRotations w) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤
      (∑ n∈states w,1/(n:ℝ))/4 := by
  rw [CycleHarmonic.phase_log_identity w hd hi,
    ←sum_odd_states_eq w hu hp hd hi (fun n => Real.log (1+1/(3*(n:ℝ))))]
  exact ShortcutQuarterBudget.quarter_log_bound (states w)
    (fun n hn => states_positive w hd hn)
    (fun n hn => states_closed w hu hd hi hn)
    (states_inj w hu hd hi hp)

/-- An actual primitive positive integral word yields a finite positive
shortcut permutation cycle, inherits every phase floor, and supplies the
quarter-reciprocal estimate needed by cycle-occupation bounds. -/
theorem exists_finite_cycle (w : List ℕ) (hu : ∀ a∈w,0<a)
    (hp : PrimitiveRotations w) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) :
    ∃ S : Finset ℕ,
      (∀ n∈S,0<n) ∧
      (∀ n∈S,shortcutStep n∈S) ∧
      Set.InjOn shortcutStep (S : Set ℕ) ∧
      (∀ B : ℕ,(∀ i : Fin w.length,B≤phaseHeight w i)→∀ n∈S,B≤n) ∧
      (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤
        (∑ n∈S,1/(n:ℝ))/4 := by
  refine ⟨states w,(fun n hn => states_positive w hd hn),
    (fun n hn => states_closed w hu hd hi hn),
    states_inj w hu hd hi hp,?_,quarter_defect_bound w hu hp hd hi⟩
  intro B hB n hn
  exact states_floor w B hB hn


end CollatzConjecture.PrimitiveShortcutCycle
