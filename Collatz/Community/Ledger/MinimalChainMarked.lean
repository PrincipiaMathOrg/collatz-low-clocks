import Collatz.Community.Ledger.MinimalChainSegment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Marked charging delta over `MinimalChainSegment`

Delta version of the marked-charging section of findings
n-e2498cc5ba, for landing after `MinimalChainSegment` lands:
imports that module instead of reproducing it, so no declaration
is duplicated.  Statements are unchanged from the cumulative
`MinimalChainMarked.lean`.  Imported definitions are never
unfolded here (that would realize their generated equation lemmas
in this file and can collide with the copies already realized in
`MinimalChainSegment`, cf. the `ClockRegime` `J.eq_1` failure);
local `rfl` equation lemmas below are rewritten instead.

Neither callback is discharged; the fast-residual bound remains
open and Collatz is not proved.
-/

/-! ## Marked charging decomposition (audit n-1c3f3edd49)

Marked-segment charging at the already-formalized `θ = 0.61`
(segment drop / marked count / charging fiber, `HrestartSegment` /
`HrestartMarked` / `HrestartCharging`), cascade heights
`j > 80 * log₂ k`: every bad row either has a marked strict-record
witness at such a height (the marked union, whose card is
`≤ 200 * 2^k / k^(51/100)` by charging) or its `3n+2` arm reaches
`≤ k^80` within `6k` steps (the fast residual).  Hence a
bad-density-strength bound on the fast residual alone closes both
open steps through `open_steps_of_bad_density` at `δ = 1/100`.

Calibration against n-1c3f3edd49: the audit's residual height
`k^45` used `θ = 5/8` marked count (paper Chernoff) and the
`O(√k log k)` date window (charging power `k^(3/2)`); here
`θ = 0.61` and dates `s ≤ 6k` (charging power `k^2`), so the
residual height is `k^80`, not `k^45`, and the marked density
exponent is `51/100`, not `0.5505`.  Marked is sufficient, not
necessary, for cascade failure; the decomposition is an upper
bound, not a partition.  The residual bound is sufficient for
bad density and necessary for it (`fastResidual ⊆ badRows`), but
not necessary for Collatz through other routes.  Neither callback
is discharged; the residual bound remains open. -/

namespace MarkedCharging

open CollatzConjecture CollatzConjecture.RecordInequality

attribute [local instance] Classical.propDecidable

/-- Local equation lemma for the imported `HrestartGlue.Gstar`
(no unfolding of an imported definition; see file header). -/
lemma Gstar_eq (c M : ℕ → ℕ) (k : ℕ) :
    HrestartGlue.Gstar c M k =
      (HrestartGlue.Cstar c k).filter (fun n => ∃ tB τ,
        HrestartGlue.FirstBelow k (3 * n + 2) tB ∧
        τ ≤ M k / 2 ∧
        shortcutStep^[τ] (shortcutStep^[tB] (3 * n + 2)) ≤ k ^ 100 ∧
        ∀ s < τ, k ^ 100 <
          shortcutStep^[s] (shortcutStep^[tB] (3 * n + 2))) := rfl

/-- Local equation lemma for the imported `HrestartGlue.Cstar`. -/
lemma Cstar_eq (c : ℕ → ℕ) (k : ℕ) :
    HrestartGlue.Cstar c k =
      (HrestartGlue.octave k).filter (fun n =>
        HrestartGlue.ClockOK c k n ∧
        ∀ tA tB, HrestartGlue.FirstBelow k n tA →
          HrestartGlue.FirstBelow k (3 * n + 2) tB →
          shortcutStep^[tA] n ≠ shortcutStep^[tB] (3 * n + 2)) := rfl

/-- Local equation lemma for the imported `HrestartGlue.octave`. -/
lemma octave_eq (k : ℕ) :
    HrestartGlue.octave k = Finset.Ico (2 ^ k) (2 ^ (k + 1)) := rfl

/-- Local equation lemma for the imported
`HrestartGlue.markedBand`. -/
lemma markedBand_eq (j : ℕ) :
    HrestartGlue.markedBand j =
      (Finset.Ico (2 ^ (j - 1)) (2 ^ j)).filter
        (fun y => 61 * j < 100 * J j y) := rfl

/-- Local equation lemma for the imported `HrestartGlue.fiber`. -/
lemma fiber_eq (k s y : ℕ) :
    HrestartGlue.fiber k s y =
      (Finset.range (2 ^ (k + 1))).filter (fun n =>
        3 * 2 ^ k ≤ 3 * n + 2 ∧ shortcutStep^[s] (3 * n + 2) = y ∧
          ∀ i < s, y < shortcutStep^[i] (3 * n + 2)) := rfl

/-- Marked strict-record witness at height `j > T`
(`HrestartGlue.Witness` with the threshold generalized). -/
def WitnessAt (T k j s y B : ℕ) : Prop :=
  T < j ∧ j ≤ HrestartGlue.U k ∧ s ≤ 6 * k ∧
  2 ^ (j - 1) ≤ y ∧ y < 2 ^ j ∧ 61 * j < 100 * J j y ∧
  shortcutStep^[s] B = y ∧ ∀ u < s, y < shortcutStep^[u] B

/-- Cascade construction at a general threshold `T ≥ 200`:
if no marked witness above `T` exists, first entrances below
successive heights exist at controlled dates.  Adapted from
`HrestartGlue.construction` (threshold `100 * log₂ k`). -/
lemma construction_at {T k B tB : ℕ} (hT : 200 ≤ T)
    (hB : 2 ^ (HrestartGlue.U k) ≤ B)
    (hstart : HrestartGlue.FirstPow (HrestartGlue.U k) tB B)
    (hdate : ∀ i, (∀ t < i, T < HrestartGlue.jseq (HrestartGlue.U k) t) →
      tB + ∑ t ∈ Finset.range i, HrestartGlue.jseq (HrestartGlue.U k) t
        ≤ 6 * k)
    (hnomark : ¬ ∃ j s y, WitnessAt T k j s y B) :
    ∀ i, (∀ t < i, T < HrestartGlue.jseq (HrestartGlue.U k) t) →
      ∃ s, s ≤ tB + ∑ t ∈ Finset.range i,
          HrestartGlue.jseq (HrestartGlue.U k) t ∧
        HrestartGlue.FirstPow (HrestartGlue.jseq (HrestartGlue.U k) i)
          s B := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨tB, by simp [HrestartGlue.jseq_zero],
      by simpa [HrestartGlue.jseq_zero] using hstart⟩
  | succ i ih =>
    intro h
    obtain ⟨s, hsle, hsfirst⟩ := ih (fun t ht => h t (by omega))
    set j := HrestartGlue.jseq (HrestartGlue.U k) i with hjdef
    have hjthr : T < j := h i (by omega)
    have hj200 : 200 ≤ j := by omega
    have hjU : j ≤ HrestartGlue.U k := HrestartGlue.jseq_le _ _
    obtain ⟨hylt, hymin⟩ := hsfirst
    set y := shortcutStep^[s] B with hydef
    have hspos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · rw [hydef] at hylt
        simp only [Function.iterate_zero_apply] at hylt
        have : 2 ^ j ≤ 2 ^ (HrestartGlue.U k) :=
          Nat.pow_le_pow_right (by norm_num) hjU
        omega
      · exact hpos
    have hyge : 2 ^ (j - 1) ≤ y :=
      HrestartGlue.entrance_ge (by omega) hspos ⟨hylt, hymin⟩
    by_cases hmark : 61 * j < 100 * J j y
    · exfalso
      apply hnomark
      refine ⟨j, s, y, hjthr, hjU, ?_, hyge, hylt, hmark, rfl, ?_⟩
      · exact le_trans hsle (hdate i (fun t ht => h t (by omega)))
      · intro u hu
        have := hymin u hu
        omega
    · have hdrop : shortcutStep^[j] y
          < 2 ^ (HrestartGlue.jseq (HrestartGlue.U k) (i + 1)) := by
        rw [HrestartGlue.jseq_succ]
        exact lt_of_lt_of_le
          (HrestartSegment.segment_drop hj200 hylt (by omega))
          (Nat.pow_le_pow_right (by norm_num)
            (HrestartGlue.floor_le_hstep j))
      have hex : ∃ u, shortcutStep^[u] B
          < 2 ^ (HrestartGlue.jseq (HrestartGlue.U k) (i + 1)) := by
        refine ⟨j + s, ?_⟩
        rw [Function.iterate_add_apply]
        exact hdrop
      classical
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
      · have hle : Nat.find hex ≤ j + s := Nat.find_le (by
          rw [Function.iterate_add_apply]; exact hdrop)
        rw [Finset.sum_range_succ]
        omega
      · intro u hu
        by_contra hlt
        push Not at hlt
        exact Nat.find_min hex hu hlt

/-- First-entrance dates are unique. -/
lemma firstBelow_unique {k x t₁ t₂ : ℕ}
    (h₁ : HrestartGlue.FirstBelow k x t₁)
    (h₂ : HrestartGlue.FirstBelow k x t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · have hlt := h₁.1
    have hge := h₂.2 t₁ h
    omega
  · exact h
  · have hlt := h₂.1
    have hge := h₁.2 t₂ h
    omega

/-- Marked union at low heights `80 log₂ k < j ≤ 100 log₂ k`. -/
noncomputable def markedUnionLow (k : ℕ) : Finset ℕ :=
  (Finset.Ioc (80 * Nat.log2 k) (100 * Nat.log2 k)).biUnion (fun j =>
    (Finset.range (6 * k + 1)).biUnion (fun s =>
      (HrestartGlue.markedBand j).biUnion (fun y =>
        HrestartGlue.fiber k s y)))

/-- Marked union at high heights `100 log₂ k < j ≤ U k`
(the `hrestart` witness range). -/
noncomputable def markedUnionHigh (k : ℕ) : Finset ℕ :=
  (Finset.Ioc (100 * Nat.log2 k) (HrestartGlue.U k)).biUnion (fun j =>
    (Finset.range (6 * k + 1)).biUnion (fun s =>
      (HrestartGlue.markedBand j).biUnion (fun y =>
        HrestartGlue.fiber k s y)))

/-- Marked union above height `80 * log₂ k`. -/
noncomputable def markedUnion (k : ℕ) : Finset ℕ :=
  markedUnionLow k ∪ markedUnionHigh k

/-- Fast residual: bad rows whose arm reaches `≤ k^80`
within `6k` steps. -/
noncomputable def fastResidual (c M : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (CollatzConjecture.MinimalChainAssembly.badRows c M k).filter
    (fun n => ∃ t ≤ 6 * k, shortcutStep^[t] (3 * n + 2) ≤ k ^ 80)

theorem fastResidual_subset_badRows (c M : ℕ → ℕ) (k : ℕ) :
    fastResidual c M k
      ⊆ CollatzConjecture.MinimalChainAssembly.badRows c M k :=
  Finset.filter_subset _ _

/-- **Decomposition**: for `k ≥ 2^128`, centre bound `hc` and
`k ≤ 8 * (M k)^3`, every bad row is in the marked union above
height `80 * log₂ k` or in the fast residual. -/
theorem badRows_subset_markedUnion_union_fastResidual
    {c M : ℕ → ℕ} {k : ℕ} (hk : 2 ^ 128 ≤ k)
    (hc : c k + HrestartGlue.rad k + M k / 2 ≤ 6 * k)
    (hM : k ≤ 8 * (M k) ^ 3) :
    CollatzConjecture.MinimalChainAssembly.badRows c M k
      ⊆ markedUnion k ∪ fastResidual c M k := by
  intro n hn
  obtain ⟨hnG, -⟩ :=
    CollatzConjecture.MinimalChainAssembly.mem_badRows.mp hn
  rw [MinimalChainMerged.Gstar_eq_hrestart] at hnG
  rw [Gstar_eq] at hnG
  rw [Finset.mem_filter] at hnG
  obtain ⟨hnC, tB, τ, hfirstB, -, -, -⟩ := hnG
  have hnC' := hnC
  rw [Cstar_eq, octave_eq] at hnC'
  rw [Finset.mem_filter, Finset.mem_Ico] at hnC'
  obtain ⟨⟨hnlo, hnhi⟩, hclock, -⟩ := hnC'
  obtain ⟨tA, tB', -, habsB, -, hfirstB'⟩ := hclock
  have htBeq : tB = tB' := firstBelow_unique hfirstB hfirstB'
  have htB : tB ≤ c k + HrestartGlue.rad k := by
    have h := (abs_le.mp habsB).2
    omega
  have h67 : 67 * HrestartGlue.U k ≤ M k / 2 :=
    HrestartGlue.sixtyseven_U_le hk hM
  have hL : 128 ≤ Nat.log2 k := HrestartGlue.log2_ge hk
  by_cases hwit : ∃ j s y,
      WitnessAt (80 * Nat.log2 k) k j s y (3 * n + 2)
  · obtain ⟨j, s, y, hjthr, hjU, hs6k, hyge, hylt, hymark, hyeq,
      hyrec⟩ := hwit
    rw [Finset.mem_union]
    left
    unfold markedUnion
    rw [Finset.mem_union]
    have hmem : n ∈ (Finset.range (6 * k + 1)).biUnion (fun s =>
        (HrestartGlue.markedBand j).biUnion (fun y =>
          HrestartGlue.fiber k s y)) := by
      rw [Finset.mem_biUnion]
      refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨y, ?_, ?_⟩
      · rw [markedBand_eq]
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hyge, hylt⟩, hymark⟩
      · rw [fiber_eq]
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hnhi, ?_, hyeq, hyrec⟩
        have h1 : 3 * 2 ^ k ≤ 3 * n := Nat.mul_le_mul_left 3 hnlo
        omega
    by_cases hj100 : j ≤ 100 * Nat.log2 k
    · left
      unfold markedUnionLow
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_Ioc.mpr ⟨hjthr, hj100⟩, hmem⟩
    · right
      unfold markedUnionHigh
      rw [Finset.mem_biUnion]
      exact ⟨j, Finset.mem_Ioc.mpr ⟨by omega, hjU⟩, hmem⟩
  · rw [Finset.mem_union]
    right
    unfold fastResidual
    rw [Finset.mem_filter]
    refine ⟨hn, ?_⟩
    have hdate : ∀ i,
        (∀ t < i, 80 * Nat.log2 k
          < HrestartGlue.jseq (HrestartGlue.U k) t) →
        tB + ∑ t ∈ Finset.range i,
            HrestartGlue.jseq (HrestartGlue.U k) t ≤ 6 * k := by
      intro i hi
      have hsum := HrestartGlue.sum_jseq_le (u := HrestartGlue.U k)
        (i := i) (fun t ht => by have := hi t ht; omega)
      omega
    have hB : 2 ^ (HrestartGlue.U k) ≤ 3 * n + 2 := by
      calc 2 ^ (HrestartGlue.U k) ≤ 2 ^ k :=
            Nat.pow_le_pow_right (by norm_num)
              (HrestartGlue.U_le k)
        _ ≤ n := hnlo
        _ ≤ 3 * n + 2 := by omega
    classical
    have hexists : ∃ i, HrestartGlue.jseq (HrestartGlue.U k) i
        ≤ 80 * Nat.log2 k :=
      HrestartGlue.exists_jseq_le (by omega)
    set i1 := Nat.find hexists with hi1def
    have hi1 : HrestartGlue.jseq (HrestartGlue.U k) i1
        ≤ 80 * Nat.log2 k := Nat.find_spec hexists
    have hi1min : ∀ t < i1, 80 * Nat.log2 k
        < HrestartGlue.jseq (HrestartGlue.U k) t := by
      intro t ht
      by_contra hle
      push Not at hle
      exact Nat.find_min hexists ht hle
    obtain ⟨s, hsle, hsfirst⟩ := construction_at (by omega) hB
      hfirstB hdate hwit i1 hi1min
    have hsum67 : ∑ t ∈ Finset.range i1,
        HrestartGlue.jseq (HrestartGlue.U k) t
        ≤ 67 * HrestartGlue.U k :=
      HrestartGlue.sum_jseq_le
        (fun t ht => by have := hi1min t ht; omega)
    refine ⟨s, by omega, ?_⟩
    refine le_of_lt (lt_of_lt_of_le hsfirst.1 ?_)
    calc 2 ^ HrestartGlue.jseq (HrestartGlue.U k) i1
        ≤ 2 ^ (80 * Nat.log2 k) :=
          Nat.pow_le_pow_right (by norm_num) hi1
      _ = (2 ^ Nat.log2 k) ^ 80 := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ k ^ 80 :=
          Nat.pow_le_pow_left (HrestartGlue.pow_log2_le hk) 80

/-- Dates `s ≤ 6k` are below entrances at heights `j > 80 log₂ k`. -/
lemma sixk_lt_at {k j : ℕ} (hk : 2 ^ 128 ≤ k)
    (hj : 80 * Nat.log2 k < j) : 6 * k < 2 ^ (j - 1) := by
  set L := Nat.log2 k with hLdef
  have hklt : k < 2 ^ (L + 1) := HrestartGlue.lt_pow_log2_succ hk
  have h1 : 2 ^ (80 * L) ≤ 2 ^ (j - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 12 * 2 ^ L ≤ 2 ^ (80 * L) := by
    have ha : 2 ≤ 2 ^ L := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by
            have := HrestartGlue.log2_ge hk; omega)
    calc 12 * 2 ^ L ≤ 2 ^ 79 * 2 ^ L :=
          Nat.mul_le_mul_right _ (by
            calc (12 : ℕ) ≤ 2 ^ 4 := by norm_num
              _ ≤ 2 ^ 79 := Nat.pow_le_pow_right (by norm_num)
                  (by norm_num))
      _ ≤ (2 ^ L) ^ 79 * 2 ^ L :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 79)
      _ = 2 ^ (80 * L) := by
          rw [← pow_succ, ← pow_mul]
          congr 1
          ring
  have h3 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
  omega

/-- Per-height charging sum bound, dates `s ≤ 6k`. -/
lemma fiber_sum_le {k j : ℕ} (hk : 2 ^ 128 ≤ k)
    (hj : 80 * Nat.log2 k < j) :
    (∑ s ∈ Finset.range (6 * k + 1),
      ∑ y ∈ HrestartGlue.markedBand j,
        ((HrestartGlue.fiber k s y).card : ℝ))
    ≤ 7 * (k : ℝ) * ((HrestartGlue.markedBand j).card : ℝ)
        * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (by omega : 0 < k)
  have hinner : ∀ s ∈ Finset.range (6 * k + 1),
      (∑ y ∈ HrestartGlue.markedBand j,
        ((HrestartGlue.fiber k s y).card : ℝ))
      ≤ ((HrestartGlue.markedBand j).card : ℝ)
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hterm : ∀ y ∈ HrestartGlue.markedBand j,
        ((HrestartGlue.fiber k s y).card : ℝ)
        ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1 := by
      intro y hy
      rw [markedBand_eq] at hy
      rw [Finset.mem_filter, Finset.mem_Ico] at hy
      obtain ⟨⟨hyge, hylt⟩, -⟩ := hy
      have hsy : s < y := by
        have h6 := sixk_lt_at hk hj
        omega
      have hf : ((HrestartGlue.fiber k s y).card : ℝ)
          ≤ 3 * (s : ℝ) * 2 ^ k / 2 ^ j + 1 := by
        have hq := HrestartCharging.charging_fiber_card_le
          (k := k) (j := j) (s := s) (y := y)
          (by omega) hyge hylt hsy
        have hq' := (Rat.cast_le (K := ℝ)).mpr hq
        push_cast at hq'
        rw [fiber_eq]
        exact hq'
      refine le_trans hf ?_
      have hs6 : (s : ℝ) ≤ 6 * k := by
        have : s ≤ 6 * k := by omega
        exact_mod_cast this
      have hle : 3 * (s : ℝ) * 2 ^ k / 2 ^ j
          ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j := by
        rw [div_le_div_iff_of_pos_right (by positivity :
          (0 : ℝ) < 2 ^ j)]
        nlinarith [hs6, show (0 : ℝ) ≤ 2 ^ k by positivity]
      linarith
    calc (∑ y ∈ HrestartGlue.markedBand j,
          ((HrestartGlue.fiber k s y).card : ℝ))
        ≤ ∑ _y ∈ HrestartGlue.markedBand j,
            (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) :=
          Finset.sum_le_sum hterm
      _ = ((HrestartGlue.markedBand j).card : ℝ)
            * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (∑ s ∈ Finset.range (6 * k + 1),
        ∑ y ∈ HrestartGlue.markedBand j,
          ((HrestartGlue.fiber k s y).card : ℝ))
      ≤ ∑ _s ∈ Finset.range (6 * k + 1),
          ((HrestartGlue.markedBand j).card : ℝ)
            * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) :=
        Finset.sum_le_sum hinner
    _ = ((6 * k + 1 : ℕ) : ℝ)
          * (((HrestartGlue.markedBand j).card : ℝ)
            * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 7 * (k : ℝ) * (((HrestartGlue.markedBand j).card : ℝ)
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((6 * k + 1 : ℕ) : ℝ) ≤ 7 * k := by
          have hk1 : (1 : ℝ) ≤ k := by
            exact_mod_cast (by omega : 1 ≤ k)
          push_cast
          linarith
        exact this
    _ = 7 * (k : ℝ) * ((HrestartGlue.markedBand j).card : ℝ)
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by ring

/-- Marked band count in exponential form (stage 2). -/
lemma markedBand_card_le_exp (j : ℕ) :
    ((HrestartGlue.markedBand j).card : ℝ)
      ≤ 2 ^ j * Real.exp (-121 * j / 5000) := by
  classical
  have hsub : HrestartGlue.markedBand j ⊆
      (Finset.range (2 ^ j)).filter (fun y => 61 * j < 100 * J j y) := by
    intro y hy
    rw [markedBand_eq] at hy
    rw [Finset.mem_filter, Finset.mem_Ico] at hy
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hy.1.2, hy.2⟩
  refine le_trans ?_ (HrestartMarked.marked_card_le j)
  exact_mod_cast Finset.card_le_card hsub

/-- At heights `j > 80 log₂ k`, the Chernoff factor beats
`k^(-68/25)` (using `log 2 < 7/10`). -/
lemma exp_le_rpow {k j : ℕ} (hk : 2 ^ 128 ≤ k)
    (hj : 80 * Nat.log2 k < j) :
    Real.exp (-121 * (j : ℝ) / 5000) ≤ (k : ℝ) ^ (-68 / 25 : ℝ) := by
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (by omega : 0 < k)
  have hL : 128 ≤ Nat.log2 k := HrestartGlue.log2_ge hk
  have hlogk : Real.log k
      < (Nat.log2 k + 1 : ℝ) * Real.log 2 := by
    have h := HrestartGlue.lt_pow_log2_succ hk
    have h' : (k : ℝ) < 2 ^ (Nat.log2 k + 1) := by exact_mod_cast h
    have h'' := Real.log_lt_log hkpos h'
    rw [Real.log_pow] at h''
    push_cast at h''
    linarith
  rw [Real.rpow_def_of_pos hkpos]
  apply Real.exp_le_exp.mpr
  have hj' : (80 : ℝ) * Nat.log2 k < j := by exact_mod_cast hj
  have hlog2 := HrestartMarked.log_two_lt
  have hL' : (128 : ℝ) ≤ Nat.log2 k := by exact_mod_cast hL
  nlinarith [hlogk, hlog2, hj', hL',
    Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- `(20L)^5 ≤ 2^L` for `L ≥ 128` (height-count absorption). -/
lemma pow_five_le_two_pow {L : ℕ} (hL : 128 ≤ L) :
    (20 * L) ^ 5 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have hstep : (20 * (L + 1)) ^ 5 ≤ 2 * (20 * L) ^ 5 := by
      have h1 : 128 * L ^ 4 ≤ L ^ 5 := by
        calc 128 * L ^ 4 ≤ L * L ^ 4 := Nat.mul_le_mul_right _ hL
          _ = L ^ 5 := by ring
      nlinarith [h1, Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 2)]
    calc (20 * (L + 1)) ^ 5 ≤ 2 * (20 * L) ^ 5 := hstep
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (L + 1) := by ring

/-- Polynomial absorption: `k^103 ≤ 2^k` for `k ≥ 2^128`. -/
lemma poly_le_two_pow {k : ℕ} (hk : 2 ^ 128 ≤ k) :
    (k : ℝ) ^ 103 ≤ 2 ^ k := by
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (by omega : 0 < k)
  have hsqrt : (2 : ℝ) ^ 64 ≤ Real.sqrt k := by
    apply Real.le_sqrt_of_sq_le
    have h : ((2 : ℝ) ^ 64) ^ 2 = 2 ^ 128 := by ring
    rw [h]
    exact_mod_cast hk
  have hlog : Real.log k ≤ 2 * Real.sqrt k := by
    have h1 : Real.log k = 2 * Real.log (Real.sqrt k) := by
      conv_lhs => rw [← Real.sq_sqrt hkpos.le]
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt k) ≤ Real.sqrt k - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hkpos)
    linarith
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ) ^ 103),
      ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow, Real.log_pow]
  push_cast
  have hsqrtpos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hksqrt : (k : ℝ) = Real.sqrt k * Real.sqrt k :=
    (Real.mul_self_sqrt hkpos.le).symm
  have hA : 103 * Real.log k ≤ 206 * Real.sqrt k := by
    linarith [hlog]
  have hB : 206 * Real.sqrt k ≤ k * Real.log 2 := by
    conv_lhs => rw [show (206 : ℝ) * Real.sqrt k
      = Real.sqrt k * 206 by ring]
    have h1 : (206 : ℝ) ≤ Real.sqrt k * Real.log 2 := by
      calc (206 : ℝ) ≤ 2 ^ 64 * (69 / 100) := by norm_num
        _ ≤ Real.sqrt k * Real.log 2 :=
            mul_le_mul hsqrt hlog2.le (by norm_num) (by positivity)
    calc Real.sqrt k * 206
        ≤ Real.sqrt k * (Real.sqrt k * Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 hsqrtpos.le
      _ = k * Real.log 2 := by
          rw [← mul_assoc, ← hksqrt]
  linarith

/-- Low marked union card bound. -/
lemma markedUnionLow_card_le {k : ℕ} (hk : 2 ^ 128 ≤ k) :
    ((markedUnionLow k).card : ℝ)
      ≤ 133 * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
  classical
  set L := Nat.log2 k with hLdef
  have hL : 128 ≤ L := HrestartGlue.log2_ge hk
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by
    exact_mod_cast (by omega : 1 ≤ k)
  have hcardnat : (markedUnionLow k).card ≤
      ∑ j ∈ Finset.Ioc (80 * L) (100 * L),
        ∑ s ∈ Finset.range (6 * k + 1),
          ∑ y ∈ HrestartGlue.markedBand j,
            (HrestartGlue.fiber k s y).card :=
    le_trans Finset.card_biUnion_le
      (Finset.sum_le_sum fun j _ =>
        le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum fun s _ => Finset.card_biUnion_le))
  have hperj : ∀ j ∈ Finset.Ioc (80 * L) (100 * L),
      (∑ s ∈ Finset.range (6 * k + 1),
        ∑ y ∈ HrestartGlue.markedBand j,
          ((HrestartGlue.fiber k s y).card : ℝ))
      ≤ 126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-18 / 25 : ℝ)
        + 7 * (k : ℝ) ^ 101 := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    obtain ⟨hjlo, hjhi⟩ := hj
    refine le_trans (fiber_sum_le hk hjlo) ?_
    have hmarked := markedBand_card_le_exp j
    have hexp := exp_le_rpow hk hjlo
    have hfact : (0 : ℝ) ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1 := by
      positivity
    have hstep : 7 * (k : ℝ) * ((HrestartGlue.markedBand j).card : ℝ)
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)
        ≤ 7 * (k : ℝ) * ((2 : ℝ) ^ j
            * Real.exp (-121 * (j : ℝ) / 5000))
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
      apply mul_le_mul_of_nonneg_right _ hfact
      exact mul_le_mul_of_nonneg_left hmarked (by positivity)
    refine le_trans hstep ?_
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have heq : 7 * (k : ℝ) * ((2 : ℝ) ^ j
          * Real.exp (-121 * (j : ℝ) / 5000))
        * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)
        = 126 * (k : ℝ) ^ 2 * 2 ^ k
            * Real.exp (-121 * (j : ℝ) / 5000)
          + 7 * (k : ℝ) * 2 ^ j
            * Real.exp (-121 * (j : ℝ) / 5000) := by
      field_simp
      ring
    rw [heq]
    have hterm1 : 126 * (k : ℝ) ^ 2 * 2 ^ k
          * Real.exp (-121 * (j : ℝ) / 5000)
        ≤ 126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-18 / 25 : ℝ) := by
      have h1 : 126 * (k : ℝ) ^ 2 * 2 ^ k
            * Real.exp (-121 * (j : ℝ) / 5000)
          ≤ 126 * (k : ℝ) ^ 2 * 2 ^ k * (k : ℝ) ^ (-68 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      calc 126 * (k : ℝ) ^ 2 * 2 ^ k * (k : ℝ) ^ (-68 / 25 : ℝ)
          = 126 * (2 : ℝ) ^ k
              * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-68 / 25 : ℝ)) := by
            rw [Real.rpow_two]
            ring
        _ = 126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-18 / 25 : ℝ) := by
            rw [← Real.rpow_add hkpos]
            norm_num
    have hterm2 : 7 * (k : ℝ) * 2 ^ j
          * Real.exp (-121 * (j : ℝ) / 5000)
        ≤ 7 * (k : ℝ) ^ 101 := by
      have hexp1 : Real.exp (-121 * (j : ℝ) / 5000) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hjnn : (0 : ℝ) ≤ j := by positivity
        linarith
      have h2jle : (2 : ℝ) ^ j ≤ (k : ℝ) ^ 100 := by
        calc (2 : ℝ) ^ j ≤ 2 ^ (100 * L) :=
              pow_le_pow_right₀ (by norm_num) hjhi
          _ = ((2 : ℝ) ^ L) ^ 100 := by
              rw [← pow_mul]; congr 1; ring
          _ ≤ (k : ℝ) ^ 100 := by
              apply pow_le_pow_left₀ (by positivity) _ 100
              exact_mod_cast HrestartGlue.pow_log2_le hk
      calc 7 * (k : ℝ) * 2 ^ j * Real.exp (-121 * (j : ℝ) / 5000)
          ≤ 7 * (k : ℝ) * (k : ℝ) ^ 100 * 1 := by
            apply mul_le_mul _ hexp1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_left h2jle (by positivity)
        _ = 7 * (k : ℝ) ^ 101 := by ring
    linarith
  have htotal : ((markedUnionLow k).card : ℝ)
      ≤ (20 * L : ℝ) * (126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-18 / 25 : ℝ)
          + 7 * (k : ℝ) ^ 101) := by
    refine le_trans (b := ∑ _j ∈ Finset.Ioc (80 * L) (100 * L),
      (126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-18 / 25 : ℝ)
        + 7 * (k : ℝ) ^ 101)) ?_ ?_
    · have hcast : ((markedUnionLow k).card : ℝ) ≤
          ∑ j ∈ Finset.Ioc (80 * L) (100 * L),
            ∑ s ∈ Finset.range (6 * k + 1),
              ∑ y ∈ HrestartGlue.markedBand j,
                ((HrestartGlue.fiber k s y).card : ℝ) := by
        exact_mod_cast hcardnat
      exact le_trans hcast (Finset.sum_le_sum hperj)
    · rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : (Finset.Ioc (80 * L) (100 * L)).card ≤ 20 * L := by
        rw [Nat.card_Ioc]
        omega
      exact_mod_cast hcard
  refine le_trans htotal ?_
  have h20L : (20 * L : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ)⁻¹) := by
    have h5 : ((20 * L : ℕ) : ℝ) ^ 5 ≤ k := by
      have h := le_trans (pow_five_le_two_pow hL)
        (HrestartGlue.pow_log2_le hk)
      exact_mod_cast h
    have h := (Real.le_rpow_inv_iff_of_pos
      (x := (20 * L : ℝ)) (y := (k : ℝ)) (z := 5) (by positivity)
      hkpos.le (by norm_num)).mpr ?_
    · exact h
    · rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      push_cast
      push_cast at h5
      exact h5
  have hA : (20 * L : ℝ) * (126 * (2 : ℝ) ^ k
        * (k : ℝ) ^ (-18 / 25 : ℝ))
      ≤ 126 * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
    have h1 : (20 * L : ℝ) * (126 * (2 : ℝ) ^ k
          * (k : ℝ) ^ (-18 / 25 : ℝ))
        ≤ (k : ℝ) ^ ((5 : ℝ)⁻¹) * (126 * (2 : ℝ) ^ k
          * (k : ℝ) ^ (-18 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_right h20L (by positivity)
    refine le_trans h1 ?_
    have hrhs : 126 * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)
        = 126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-51 / 100 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hkpos.le]
      norm_num
    rw [hrhs]
    have heq : (k : ℝ) ^ ((5 : ℝ)⁻¹) * (126 * (2 : ℝ) ^ k
          * (k : ℝ) ^ (-18 / 25 : ℝ))
        = 126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-13 / 25 : ℝ) := by
      calc (k : ℝ) ^ ((5 : ℝ)⁻¹) * (126 * (2 : ℝ) ^ k
            * (k : ℝ) ^ (-18 / 25 : ℝ))
          = 126 * (2 : ℝ) ^ k
              * ((k : ℝ) ^ ((5 : ℝ)⁻¹)
                * (k : ℝ) ^ (-18 / 25 : ℝ)) := by ring
        _ = 126 * (2 : ℝ) ^ k * (k : ℝ) ^ (-13 / 25 : ℝ) := by
            rw [← Real.rpow_add hkpos]
            norm_num
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hk1
    norm_num
  have hB : (20 * L : ℝ) * (7 * (k : ℝ) ^ 101)
      ≤ 7 * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
    have h1 : (20 * L : ℝ) * (7 * (k : ℝ) ^ 101)
        ≤ (k : ℝ) ^ ((5 : ℝ)⁻¹) * (7 * (k : ℝ) ^ 101) :=
      mul_le_mul_of_nonneg_right h20L (by positivity)
    refine le_trans h1 ?_
    have h2 : (k : ℝ) ^ ((5 : ℝ)⁻¹) * (7 * (k : ℝ) ^ 101)
        ≤ 7 * (k : ℝ) ^ 102 := by
      have hkle : (k : ℝ) ^ ((5 : ℝ)⁻¹) ≤ k := by
        calc (k : ℝ) ^ ((5 : ℝ)⁻¹) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
          _ = k := Real.rpow_one k
      calc (k : ℝ) ^ ((5 : ℝ)⁻¹) * (7 * (k : ℝ) ^ 101)
          ≤ k * (7 * (k : ℝ) ^ 101) :=
            mul_le_mul_of_nonneg_right hkle (by positivity)
        _ = 7 * (k : ℝ) ^ 102 := by ring
    refine le_trans h2 ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ)
      < (k : ℝ) ^ (51 / 100 : ℝ))]
    have h3 : (k : ℝ) ^ (51 / 100 : ℝ) ≤ k := by
      calc (k : ℝ) ^ (51 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
        _ = k := Real.rpow_one k
    calc 7 * (k : ℝ) ^ 102 * (k : ℝ) ^ (51 / 100 : ℝ)
        ≤ 7 * (k : ℝ) ^ 102 * k :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 7 * (k : ℝ) ^ 103 := by ring
      _ ≤ 7 * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (poly_le_two_pow hk) (by norm_num)
  have hexpand : (20 * L : ℝ) * (126 * (2 : ℝ) ^ k
        * (k : ℝ) ^ (-18 / 25 : ℝ) + 7 * (k : ℝ) ^ 101)
      = (20 * L : ℝ) * (126 * (2 : ℝ) ^ k
          * (k : ℝ) ^ (-18 / 25 : ℝ))
        + (20 * L : ℝ) * (7 * (k : ℝ) ^ 101) := by ring
  rw [hexpand]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
    positivity
  have hA' : (20 * L : ℝ) * (126 * (2 : ℝ) ^ k
        * (k : ℝ) ^ (-18 / 25 : ℝ))
      ≤ 126 * ((2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)) := by
    convert hA using 1
    ring
  have hB' : (20 * L : ℝ) * (7 * (k : ℝ) ^ 101)
      ≤ 7 * ((2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)) := by
    convert hB using 1
    ring
  have hgoal : (133 : ℝ) * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)
      = 133 * ((2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)) := by ring
  rw [hgoal]
  linarith

/-- High marked union card bound (the `hrestart` range arithmetic). -/
lemma markedUnionHigh_card_le {k : ℕ} (hk : 2 ^ 128 ≤ k) :
    ((markedUnionHigh k).card : ℝ)
      ≤ (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
  classical
  set L := Nat.log2 k with hLdef
  have hkpos : (0 : ℝ) < k := by
    exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by
    exact_mod_cast (by omega : 1 ≤ k)
  have hUpos : (0 : ℝ) < HrestartGlue.U k := by
    have h := HrestartGlue.U_ge hk
    exact_mod_cast (by omega : 0 < HrestartGlue.U k)
  have hcardnat : (markedUnionHigh k).card ≤
      ∑ j ∈ Finset.Ioc (100 * L) (HrestartGlue.U k),
        ∑ s ∈ Finset.range (6 * k + 1),
          ∑ y ∈ HrestartGlue.markedBand j,
            (HrestartGlue.fiber k s y).card :=
    le_trans Finset.card_biUnion_le
      (Finset.sum_le_sum fun j _ =>
        le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum fun s _ => Finset.card_biUnion_le))
  have hperj : ∀ j ∈ Finset.Ioc (100 * L) (HrestartGlue.U k),
      (∑ s ∈ Finset.range (6 * k + 1),
        ∑ y ∈ HrestartGlue.markedBand j,
          ((HrestartGlue.fiber k s y).card : ℝ))
      ≤ (63 : ℝ) * 2 ^ k / (100 * (HrestartGlue.U k : ℝ) * k)
        + 7 * 2 ^ k / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    obtain ⟨hjthr, hjU⟩ := hj
    have hmarked := HrestartGlue.marked_band_card_le hk hjthr
    refine le_trans (fiber_sum_le hk (by omega)) ?_
    have hfact : (0 : ℝ) ≤ 18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1 := by
      positivity
    have hstep : 7 * (k : ℝ) * ((HrestartGlue.markedBand j).card : ℝ)
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)
        ≤ 7 * (k : ℝ) * ((2 : ℝ) ^ j
            / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 3))
          * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1) := by
      apply mul_le_mul_of_nonneg_right _ hfact
      exact mul_le_mul_of_nonneg_left hmarked (by positivity)
    refine le_trans hstep ?_
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hU0 : (HrestartGlue.U k : ℝ) ≠ 0 := ne_of_gt hUpos
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have heq : 7 * (k : ℝ) * ((2 : ℝ) ^ j
          / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 3))
        * (18 * (k : ℝ) * 2 ^ k / 2 ^ j + 1)
        = 63 * 2 ^ k / (100 * (HrestartGlue.U k : ℝ) * k)
          + 7 * (2 : ℝ) ^ j
            / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2) := by
      field_simp
      ring
    rw [heq]
    have h2jk : (2 : ℝ) ^ j ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num)
        (le_trans hjU (HrestartGlue.U_le k))
    have hterm2 : 7 * (2 : ℝ) ^ j
          / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2)
        ≤ 7 * (2 : ℝ) ^ k
          / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h2jk (by norm_num)
    linarith
  have htotal : ((markedUnionHigh k).card : ℝ)
      ≤ (2 : ℝ) ^ k / k := by
    refine le_trans (b := ∑ j ∈ Finset.Ioc (100 * L)
      (HrestartGlue.U k),
        ((63 : ℝ) * 2 ^ k / (100 * (HrestartGlue.U k : ℝ) * k)
          + 7 * 2 ^ k
            / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2))) ?_ ?_
    · have hcast : ((markedUnionHigh k).card : ℝ) ≤
          ∑ j ∈ Finset.Ioc (100 * L) (HrestartGlue.U k),
            ∑ s ∈ Finset.range (6 * k + 1),
              ∑ y ∈ HrestartGlue.markedBand j,
                ((HrestartGlue.fiber k s y).card : ℝ) := by
        exact_mod_cast hcardnat
      exact le_trans hcast (Finset.sum_le_sum hperj)
    · have hcardIoc : (Finset.Ioc (100 * L)
          (HrestartGlue.U k)).card ≤ HrestartGlue.U k := by
        rw [Nat.card_Ioc]
        omega
      have hconst : (0 : ℝ) ≤ 63 * 2 ^ k
            / (100 * (HrestartGlue.U k : ℝ) * k)
          + 7 * (2 : ℝ) ^ k
            / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2) := by
        positivity
      calc (∑ _j ∈ Finset.Ioc (100 * L) (HrestartGlue.U k),
            ((63 : ℝ) * 2 ^ k / (100 * (HrestartGlue.U k : ℝ) * k)
              + 7 * 2 ^ k
                / (200 * (HrestartGlue.U k : ℝ) * (k : ℝ) ^ 2)))
          = ((Finset.Ioc (100 * L) (HrestartGlue.U k)).card : ℝ)
              * ((63 : ℝ) * 2 ^ k
                  / (100 * (HrestartGlue.U k : ℝ) * k)
                + 7 * 2 ^ k
                  / (200 * (HrestartGlue.U k : ℝ)
                    * (k : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (HrestartGlue.U k : ℝ)
              * ((63 : ℝ) * 2 ^ k
                  / (100 * (HrestartGlue.U k : ℝ) * k)
                + 7 * 2 ^ k
                  / (200 * (HrestartGlue.U k : ℝ)
                    * (k : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ hconst
            exact_mod_cast hcardIoc
        _ = (63 : ℝ) * 2 ^ k / (100 * k)
              + 7 * 2 ^ k / (200 * (k : ℝ) ^ 2) := by
            field_simp
        _ ≤ 2 ^ k / k := by
            have h2k : (0 : ℝ) < 2 ^ k := by positivity
            have hle : (2 : ℝ) ^ k ≤ k * 2 ^ k :=
              le_mul_of_one_le_left h2k.le hk1
            field_simp
            nlinarith [hle, h2k, hkpos]
  refine le_trans htotal ?_
  apply div_le_div_of_nonneg_left (by positivity)
    (by positivity : (0 : ℝ) < (k : ℝ) ^ (51 / 100 : ℝ))
  calc (k : ℝ) ^ (51 / 100 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    _ = k := Real.rpow_one k

/-- **Marked union bound**: `|markedUnion k| ≤ 200 * 2^k /
k^(51/100)` for `k ≥ 2^128`. -/
theorem markedUnion_card_le {k : ℕ} (hk : 2 ^ 128 ≤ k) :
    ((markedUnion k).card : ℝ)
      ≤ 200 * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
  have hcard : ((markedUnion k).card : ℝ)
      ≤ ((markedUnionLow k).card : ℝ)
        + ((markedUnionHigh k).card : ℝ) := by
    have h := Finset.card_union_le (markedUnionLow k)
      (markedUnionHigh k)
    exact_mod_cast h
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ) := by
    positivity
  have hlow := markedUnionLow_card_le hk
  have hhigh := markedUnionHigh_card_le hk
  have hlow' : ((markedUnionLow k).card : ℝ)
      ≤ 133 * ((2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)) := by
    convert hlow using 1
    ring
  have hgoal : (200 : ℝ) * (2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)
      = 200 * ((2 : ℝ) ^ k / (k : ℝ) ^ (51 / 100 : ℝ)) := by ring
  rw [hgoal]
  linarith

end MarkedCharging

namespace MinimalChainMerged

open CollatzConjecture.MinimalChainAssembly

/-- **Residual consumer**: both open steps from an eventual
bad-density-strength bound on the fast residual alone
(arm reaches `≤ k^80` within `6k` steps), via the marked
charging decomposition and `open_steps_of_bad_density`
at `δ = 1/100`.  The residual bound remains open. -/
theorem open_steps_of_fastResidual {Cb : ℝ}
    (hres : ∃ K₁, ∀ k ≥ K₁,
      ((MarkedCharging.fastResidual MinimalChainGlue.c
          MinimalChainGlue.M k).card : ℝ)
        ≤ Cb * (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ (51 / 100 : ℝ)) :
    CollatzConjecture.NoNontrivialCycle
      ∧ CollatzConjecture.NoDivergentOrbit := by
  obtain ⟨K₁, hres⟩ := hres
  refine open_steps_of_bad_density (delta := 1 / 100)
    (Cb := Cb + 200) (by norm_num) ⟨max K₁ (2 ^ 128), fun k hk => ?_⟩
  have hkK : k ≥ K₁ := le_trans (le_max_left K₁ (2 ^ 128)) hk
  have hk128 : k ≥ 2 ^ 128 := le_trans (le_max_right K₁ (2 ^ 128)) hk
  have hsub := MarkedCharging.badRows_subset_markedUnion_union_fastResidual hk128
    (hc_witness k hk128)
    (MinimalChainGlue.le_eight_mul_M_cube k)
  have hcard : ((badRows MinimalChainGlue.c MinimalChainGlue.M
        k).card : ℝ)
      ≤ ((MarkedCharging.markedUnion k).card : ℝ)
        + ((MarkedCharging.fastResidual MinimalChainGlue.c
            MinimalChainGlue.M k).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (MarkedCharging.markedUnion k)
      (MarkedCharging.fastResidual MinimalChainGlue.c
        MinimalChainGlue.M k)
    exact_mod_cast le_trans h1 h2
  have hmarked := MarkedCharging.markedUnion_card_le hk128
  have hlog1 : (1 : ℝ) ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < k))]
    calc Real.exp 1 ≤ 3 := by
          have h := Real.exp_one_lt_d9
          norm_num at h ⊢
          linarith
      _ ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
  have hmarked' : ((MarkedCharging.markedUnion k).card : ℝ)
      ≤ 200 * (2 : ℝ) ^ k * Real.log k
        / (k : ℝ) ^ (51 / 100 : ℝ) := by
    refine le_trans hmarked ?_
    rw [div_le_div_iff_of_pos_right (by positivity :
      (0 : ℝ) < (k : ℝ) ^ (51 / 100 : ℝ))]
    have h2k : (0 : ℝ) ≤ 200 * (2 : ℝ) ^ k := by positivity
    calc 200 * (2 : ℝ) ^ k
        = 200 * (2 : ℝ) ^ k * 1 := by ring
      _ ≤ 200 * (2 : ℝ) ^ k * Real.log k :=
          mul_le_mul_of_nonneg_left hlog1 h2k
  have hexp : (1 : ℝ) / 2 + 1 / 100 = 51 / 100 := by norm_num
  rw [hexp]
  have heq : (Cb + 200) * (2 : ℝ) ^ k * Real.log k
        / (k : ℝ) ^ (51 / 100 : ℝ)
      = Cb * (2 : ℝ) ^ k * Real.log k / (k : ℝ) ^ (51 / 100 : ℝ)
        + 200 * (2 : ℝ) ^ k * Real.log k
          / (k : ℝ) ^ (51 / 100 : ℝ) := by ring
  rw [heq]
  linarith [hres k hkK]

end MinimalChainMerged
