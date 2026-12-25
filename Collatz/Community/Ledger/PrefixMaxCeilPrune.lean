import Mathlib

/-!
Abstract prune-soundness lemmas (part lean-3f2740deba24, 74af):
prefix-max storage, ceil quantization with an explicit cap hypothesis,
the prune inequality, and the step-count window. Census/shard data are
external hypotheses only; nothing about a concrete table is asserted.
-/

namespace PrefixMaxCeilPrune

open Finset

/-- Stored prefix maximum, in `WithBot ℝ` so "no value yet" is `⊥`. -/
noncomputable def stored (H : ℕ → WithBot ℝ) (t : ℕ) : WithBot ℝ :=
  (Finset.range (t + 1)).sup H

/-- A value seen at an earlier-or-equal time is dominated by the stored
prefix maximum. -/
theorem le_stored {H : ℕ → WithBot ℝ} {t' t : ℕ} (h : t' ≤ t) :
    H t' ≤ stored H t := by
  unfold stored
  exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- Real-valued form: if `H t' = h` then the stored value is `some s`
with `h ≤ s`. -/
theorem exists_stored_ge {H : ℕ → WithBot ℝ} {t' t : ℕ} {h : ℝ}
    (ht : t' ≤ t) (hH : H t' = (h : WithBot ℝ)) :
    ∃ s : ℝ, stored H t = (s : WithBot ℝ) ∧ h ≤ s := by
  have hle : (h : WithBot ℝ) ≤ stored H t := hH ▸ le_stored ht
  cases hs : stored H t with
  | bot =>
      rw [hs] at hle
      exact absurd hle (WithBot.not_coe_le_bot h)
  | coe s =>
      refine ⟨s, rfl, ?_⟩
      rw [hs] at hle
      exact WithBot.coe_le_coe.mp hle

/-- The stored value is `⊥` (none) iff every earlier-or-equal value is. -/
theorem stored_eq_bot_iff {H : ℕ → WithBot ℝ} {t : ℕ} :
    stored H t = ⊥ ↔ ∀ t' ≤ t, H t' = ⊥ := by
  unfold stored
  rw [Finset.sup_eq_bot_iff]
  constructor
  · intro h t' ht'
    exact h t' (Finset.mem_range.mpr (Nat.lt_succ_of_le ht'))
  · intro h t' ht'
    exact h t' (Nat.le_of_lt_succ (Finset.mem_range.mp ht'))

/-- Ceil-quantized stored integer at scale 1400, capped at 65534. -/
noncomputable def storedInt (best : ℝ) : ℤ :=
  min 65534 ⌈best * 1400⌉

/-- Quantization dominates `best`, provided the cap hypothesis
`best ≤ 65534 / 1400` holds. The hypothesis is essential: above the cap
the stored integer saturates at 65534. -/
theorem le_storedInt_div {best : ℝ} (hcap : best ≤ 65534 / 1400) :
    best ≤ (storedInt best : ℝ) / 1400 := by
  unfold storedInt
  rcases le_total ⌈best * 1400⌉ 65534 with h | h
  · rw [min_eq_right h]
    have hceil : best * 1400 ≤ (⌈best * 1400⌉ : ℝ) := Int.le_ceil _
    linarith
  · rw [min_eq_left h]
    norm_num
    linarith

/-- The cap hypothesis cannot be dropped: at `best = 100` the stored
integer saturates and no longer dominates. -/
theorem cap_hypothesis_essential :
    ¬ (100 : ℝ) ≤ (storedInt 100 : ℝ) / 1400 := by
  unfold storedInt
  norm_num

/-- Prune: a stored bound `s` dominating the true future `h`, with
`C + s` clearing `creq` by the margin `1 / 10000`, gives
`C + trueFuture < creq`. -/
theorem prune {C s h trueFuture creq : ℝ}
    (hmargin : C + s ≤ creq - 1 / 10000)
    (hfuture : trueFuture ≤ h) (hdom : h ≤ s) :
    C + trueFuture < creq := by
  linarith

/-- Step-count window: if each of `t` steps contributes `d ∈ [1, 4]`
and the contributions sum to `Drem`, then `ceil (Drem / 4) ≤ t ≤ Drem`. -/
theorem step_window {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 1 ≤ d i ∧ d i ≤ 4) :
    ⌈(∑ i ∈ s, d i : ℚ) / 4⌉₊ ≤ s.card ∧ s.card ≤ ∑ i ∈ s, d i := by
  have hsum_le : (∑ i ∈ s, d i) ≤ s.card * 4 := by
    calc (∑ i ∈ s, d i) ≤ ∑ _i ∈ s, 4 :=
          Finset.sum_le_sum (fun i hi => (hd i hi).2)
      _ = s.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_le : s.card ≤ ∑ i ∈ s, d i := by
    calc s.card = ∑ _i ∈ s, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ s, d i :=
          Finset.sum_le_sum (fun i hi => (hd i hi).1)
  refine ⟨?_, hcard_le⟩
  rw [Nat.ceil_le]
  have h : ((∑ i ∈ s, d i : ℕ) : ℚ) ≤ s.card * 4 := by exact_mod_cast hsum_le
  push_cast at h ⊢
  linarith

/-- Depth window: with `dep + t ≤ 60` and the window bound `t ≤ Drem`,
`t ≤ min (60 - dep) (min 60 Drem)`. -/
theorem depth_window {dep t Drem : ℕ}
    (hdep : dep + t ≤ 60) (hD : t ≤ Drem) :
    t ≤ min (60 - dep) (min 60 Drem) := by
  omega

#print axioms le_stored
#print axioms exists_stored_ge
#print axioms stored_eq_bot_iff
#print axioms le_storedInt_div
#print axioms cap_hypothesis_essential
#print axioms prune
#print axioms step_window
#print axioms depth_window

end PrefixMaxCeilPrune
