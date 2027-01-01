import Mathlib.Tactic
import Collatz.Community.Ledger.MergedOrbitCount

/-!
# Finite-T + TAIL reduction to `C_merge` (conditional)

Formalizes the conditional analytic reduction of notes n-71fda147a1
and n-8050016fd1: given the first-merge decomposition
(n-0dbb45ad69: `J_H = Σ_{t,o} F_{t,o} E_{H-t}(t,o) + N_H`), TAIL
(n-860bd6c8b4: the merged tail beyond any fixed `T` is uniformly
small in `H`, after dividing by `W_H`), never-merged negligibility
`N_H/W_H → 0` (n-8050016fd1), and the per-`(t,o)` extension limits
`E_L(t,o)/W_{L+t} → a(t,o)` (n-71fda147a1), all as explicit
hypotheses, the ratio `J_H/W_H` converges to `Σ'_{t,o} F_{t,o} a(t,o)`.

The local extension limit, TAIL, the decomposition, and
`N_H/W_H → 0` are NOT proved here; they are hypotheses. No `S`
cover, StepOnS, Root, or row-314 callback claim is made.

Components: `tendsto_of_uniform` (the 3ε finite-approximation
closure: uniform-in-`H` approximation by finite-T partial ratios
whose limits converge), `tendsto_partial_sums` (summable series over
an exhausting monotone sequence of finsets), `Wcount_pos`, and the
specialized `merge_tendsto` using the landed
`Collatz.Community.Ledger.MergedOrbitCount` counts.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.FiniteTailReduction

open Filter
open scoped Topology

/-- **3ε closure.** If `S T ·` approximates `x ·` uniformly in the
second variable as `T → ∞` (`hypU`, the TAIL input), each `S T ·`
converges to `p T` (`hypS`, the finite-T input), and `p T → C`, then
`x → C`. -/
theorem tendsto_of_uniform {S : ℕ → ℕ → ℝ} {p : ℕ → ℝ} {x : ℕ → ℝ} {C : ℝ}
    (hypS : ∀ T, Tendsto (fun H => S T H) atTop (𝓝 (p T)))
    (hypP : Tendsto p atTop (𝓝 C))
    (hypU : ∀ ε > 0, ∃ T0, ∀ T ≥ T0, ∀ H, dist (x H) (S T H) ≤ ε) :
    Tendsto x atTop (𝓝 C) := by
  rw [Metric.tendsto_atTop] at hypP ⊢
  intro ε hε
  obtain ⟨T0, hT0⟩ := hypU (ε / 3) (by positivity)
  obtain ⟨T1, hT1⟩ := hypP (ε / 3) (by positivity)
  set T := max T0 T1 with hTdef
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hypS T)) (ε / 3) (by positivity)
  refine ⟨N, fun H hH => ?_⟩
  have ha := hT0 T (le_max_left T0 T1) H
  have hb := hN H hH
  have hc := hT1 T (le_max_right T0 T1)
  have htri1 := dist_triangle (x H) (S T H) C
  have htri2 := dist_triangle (S T H) (p T) C
  linarith

set_option maxHeartbeats 1600000 in
/-- Partial sums over a monotone exhausting sequence of finsets
converge to the `tsum` of a summable family. -/
theorem tendsto_partial_sums {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hsum : Summable f)
    {s : ℕ → Finset ι} (hmono : Monotone s) (hex : ∀ i, ∃ T, i ∈ s T) :
    Tendsto (fun T => ∑ i ∈ s T, f i) atTop (𝓝 (∑' i, f i)) := by
  have key : ∀ t : Finset ι, ∃ T, t ⊆ s T := by
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert a t ha ih =>
      obtain ⟨T1, hT1⟩ := ih
      obtain ⟨T2, hT2⟩ := hex a
      refine ⟨max T1 T2, ?_⟩
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact hmono (le_max_right T1 T2) hT2
      · exact hmono (le_max_left T1 T2) (hT1 hi)
  have hHas : Tendsto (fun t : Finset ι => ∑ i ∈ t, f i) atTop
      (𝓝 (∑' i, f i)) := hsum.hasSum
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s0, hs0⟩ := (Metric.tendsto_atTop.mp hHas) ε hε
  obtain ⟨T0, hT0⟩ := key s0
  refine ⟨T0, fun T hT => hs0 (s T) ?_⟩
  exact Finset.Subset.trans hT0 (hmono hT)

/-- The all-`true` word has odd count `j` among its first `j`
positions (for `j ≤ H`). -/
lemma oddsUpTo_const_true {H j : ℕ} (hj : j ≤ H) :
    MergedOrbitCount.oddsUpTo (fun _ : Fin H => true) j = j := by
  rw [MergedOrbitCount.oddsUpTo_eq_sum]
  have h1 : (∑ i : Fin H,
        if (i : ℕ) < j ∧ (fun _ : Fin H => true) i = true then 1 else 0)
      = ∑ i : Fin H, if (i : ℕ) < j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (i : ℕ) < j <;> simp [h]
  rw [h1, ← Finset.card_filter]
  have h2 : Finset.univ.filter (fun i : Fin H => (i : ℕ) < j)
      = Finset.univ.map (Fin.castLEEmb hj) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      true_and]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hk]
      exact k.isLt
  rw [h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `W_H ≥ 1`: the all-`true` word survives. -/
lemma Wcount_pos (H : ℕ) : 0 < MergedOrbitCount.Wcount H := by
  unfold MergedOrbitCount.Wcount MergedOrbitCount.Ecount
  rw [Finset.card_pos]
  refine ⟨fun _ => true, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro j hj1
  rw [oddsUpTo_const_true (Nat.lt_succ_iff.mp j.isLt)]
  simp only [Nat.zero_add]
  exact pow_lt_pow_left₀ (by norm_num) (Nat.zero_le _) (by omega)

set_option maxHeartbeats 1600000 in
/-- **Conditional C_merge reduction.** With the landed
`MergedOrbitCount` counts `E_L(t,o) = Ecount L t o` and
`W_H = Wcount H`: given the first-merge decomposition at every
finite cutoff `T` (`hdecomp`: `J_H` is the finite partial sum plus
the tail `R T H` plus the never-merged count `N H`), the extension
limits `E_{H-t}(t,o)/W_H → a(t,o)` (`hlim`, i.e.
`E_L(t,o)/W_{L+t} → a(t,o)` at `L = H - t`), never-merged
negligibility `N_H/W_H → 0` (`hN`), TAIL (`hTAIL`: past some cutoff
the tail ratio is `< ε` uniformly in `H`), and summability of
`F_{t,o} a(t,o)` (`hsum`), the ratio `J_H/W_H` converges to
`Σ'_{t,o} F_{t,o} a(t,o)`. The local limit, TAIL, decomposition,
and `N_H/W_H → 0` are hypotheses, not proved here. -/
theorem merge_tendsto {F a : ℕ × ℕ → ℝ} {J N : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hdecomp : ∀ T H,
      J H = (∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
          F i * (MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ))
        + R T H + N H)
    (hlim : ∀ i, Tendsto
      (fun H : ℕ => (MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
        / (MergedOrbitCount.Wcount H : ℝ)) atTop (𝓝 (a i)))
    (hN : Tendsto (fun H : ℕ => N H / (MergedOrbitCount.Wcount H : ℝ))
      atTop (𝓝 0))
    (hTAIL : ∀ ε > 0, ∃ T0, ∀ T ≥ T0, ∀ H,
      |R T H / (MergedOrbitCount.Wcount H : ℝ)| < ε)
    (hsum : Summable fun i => F i * a i) :
    Tendsto (fun H : ℕ => J H / (MergedOrbitCount.Wcount H : ℝ)) atTop
      (𝓝 (∑' i, F i * a i)) := by
  have hsumT : ∀ s : Finset (ℕ × ℕ), Tendsto
      (fun H : ℕ => ∑ i ∈ s, F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
        / (MergedOrbitCount.Wcount H : ℝ))) atTop
      (𝓝 (∑ i ∈ s, F i * a i)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hlim a).const_mul (F a)).add ih
  refine tendsto_of_uniform
    (S := fun (T H : ℕ) => (∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
        F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
          / (MergedOrbitCount.Wcount H : ℝ)))
      + N H / (MergedOrbitCount.Wcount H : ℝ))
    (p := fun T : ℕ => ∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
      F i * a i)
    (C := ∑' i, F i * a i) ?_ ?_ ?_
  · intro T
    show Tendsto (fun H => (∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
        F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
          / (MergedOrbitCount.Wcount H : ℝ)))
      + N H / (MergedOrbitCount.Wcount H : ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1), F i * a i))
    have h1 := hsumT (Finset.range (T + 1) ×ˢ Finset.range (T + 1))
    have h2 := h1.add hN
    simpa using h2
  · have hmono : Monotone (fun T : ℕ =>
        Finset.range (T + 1) ×ˢ Finset.range (T + 1)) := by
      intro x y hxy
      exact Finset.product_subset_product
        (Finset.range_subset.mpr (fun z hz => Finset.mem_range.mpr
          (Nat.lt_of_lt_of_le hz (Nat.add_le_add_right hxy 1))))
        (Finset.range_subset.mpr (fun z hz => Finset.mem_range.mpr
          (Nat.lt_of_lt_of_le hz (Nat.add_le_add_right hxy 1))))
    have hex : ∀ i : ℕ × ℕ, ∃ T, i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1) := by
      rintro ⟨t, o⟩
      refine ⟨max t o, ?_⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (le_max_left t o),
        Nat.lt_succ_of_le (le_max_right t o)⟩
    exact tendsto_partial_sums hsum hmono hex
  · intro ε hε
    obtain ⟨T0, hT0⟩ := hTAIL ε hε
    refine ⟨T0, fun T hT H => ?_⟩
    show dist (J H / (MergedOrbitCount.Wcount H : ℝ))
      ((∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
          F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
            / (MergedOrbitCount.Wcount H : ℝ)))
        + N H / (MergedOrbitCount.Wcount H : ℝ)) ≤ ε
    have hr : J H / (MergedOrbitCount.Wcount H : ℝ)
        = ((∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
            F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
              / (MergedOrbitCount.Wcount H : ℝ)))
          + N H / (MergedOrbitCount.Wcount H : ℝ))
          + R T H / (MergedOrbitCount.Wcount H : ℝ) := by
      calc J H / (MergedOrbitCount.Wcount H : ℝ)
          = ((∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
              F i * (MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ))
            + R T H + N H) / (MergedOrbitCount.Wcount H : ℝ) := by
            rw [hdecomp T H]
        _ = (∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
              F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
                / (MergedOrbitCount.Wcount H : ℝ)))
            + R T H / (MergedOrbitCount.Wcount H : ℝ)
            + N H / (MergedOrbitCount.Wcount H : ℝ) := by
            rw [add_div, add_div, Finset.sum_div]
            simp only [mul_div_assoc]
        _ = ((∑ i ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1),
              F i * ((MergedOrbitCount.Ecount (H - i.1) i.1 i.2 : ℝ)
                / (MergedOrbitCount.Wcount H : ℝ)))
            + N H / (MergedOrbitCount.Wcount H : ℝ))
            + R T H / (MergedOrbitCount.Wcount H : ℝ) := by ring
    rw [hr, Real.dist_eq, add_sub_cancel_left]
    exact (hT0 T hT H).le

end CollatzConjecture.FiniteTailReduction
