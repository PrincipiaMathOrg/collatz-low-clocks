import Mathlib

/-!
# Dyadic range and translated packing (conditional core)

Abstract counting layer for the dyadic-range / translated-packing delegate
(n-52b18fd657, n-10706f31ff). The Evertse--Ferretti interval input, the
rational reduction, and all census constants are explicit hypotheses;
nothing here proves those inputs.
-/

namespace DyadicTranslatedPacking

open Finset

/-- Weighted counting: if every member of a finite set carries weight at
least `c > 0` and the total weight is at most `T`, then `card * c ≤ T`. -/
theorem card_mul_le_of_weight {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {c T : ℝ} (hc : 0 < c) (hw : ∀ i ∈ s, c ≤ w i)
    (hT : ∑ i ∈ s, w i ≤ T) : (s.card : ℝ) * c ≤ T := by
  have h1 : ∑ _i ∈ s, c ≤ ∑ i ∈ s, w i :=
    Finset.sum_le_sum hw
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- Dyadic exceptional indices: if each exceptional index `j ≥ 40`
contributes weight at least `1` and the interval-cover hypothesis bounds
total weight by `bound` (e.g. `10^16 * Y^2 * (Real.log (2*Y))^2`), then
the number of exceptional indices is at most `bound`. -/
theorem dyadic_exceptional_card_le (s : Finset ℕ) (w : ℕ → ℝ) {bound : ℝ}
    (hw : ∀ j ∈ s, (1 : ℝ) ≤ w j) (hT : ∑ j ∈ s, w j ≤ bound) :
    (s.card : ℝ) ≤ bound := by
  have h := card_mul_le_of_weight s w (c := 1) (T := bound) one_pos hw hT
  simpa using h

/-- Translated interval exceptions: exceptions inside a translated
interval, each of weight at least `1`, with total weight at most
`2209/1000 * M + 1`, number at most `2209/1000 * M + 1`. -/
theorem translated_exceptions_card_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {M : ℝ} (hw : ∀ i ∈ s, (1 : ℝ) ≤ w i)
    (hT : ∑ i ∈ s, w i ≤ 2209 / 1000 * M + 1) :
    (s.card : ℝ) ≤ 2209 / 1000 * M + 1 := by
  have h := card_mul_le_of_weight s w (c := 1) one_pos hw hT
  simpa using h

/-- Exceptions contained in an integer interval `[a, b]` number at most
the interval length `b + 1 - a`. -/
theorem card_le_interval_length (s : Finset ℕ) {a b : ℕ}
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ b) : s.card ≤ b + 1 - a := by
  have hsub : s ⊆ Finset.Icc a b := by
    intro x hx
    exact Finset.mem_Icc.mpr (hs x hx)
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- Dyadic blocks are disjoint in index: an integer `M` lies in at most
one dyadic range `[2^j, 2^(j+1))`. -/
theorem dyadic_index_unique {M j k : ℕ}
    (hj : 2 ^ j ≤ M ∧ M < 2 ^ (j + 1))
    (hk : 2 ^ k ≤ M ∧ M < 2 ^ (k + 1)) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : 2 ^ (j + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h1 : 2 ^ (k + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Nonzero subsum: a nonempty finite set of strictly positive weights
has strictly positive total weight. -/
theorem subsum_pos {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i) :
    0 < ∑ i ∈ s, w i :=
  Finset.sum_pos hw hs

/-- Packing bound: separated starts in `[0, U]` satisfy
`card * L ≤ U + L`, by disjoint blocks `[x, x+L)` inside `[0, U+L)`. -/
theorem packing_card_mul_le (s : Finset ℕ) {L U : ℕ} (hL : 0 < L)
    (hU : ∀ a ∈ s, a ≤ U)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → a + L ≤ b) :
    s.card * L ≤ U + L := by
  have hdisj : (s : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun x => Finset.Ico x (x + L))) := by
    intro x hx y hy hxy
    simp only [Finset.coe_sort_coe, Finset.mem_coe] at hx hy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_Ico] at hz1 hz2
    rcases lt_or_gt_of_ne hxy with h | h
    · have hle := hsep x hx y hy h
      omega
    · have hle := hsep y hy x hx h
      omega
  have hunion := Finset.card_biUnion hdisj
  have hsub : s.biUnion (fun x => Finset.Ico x (x + L)) ⊆ Finset.range (U + L) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [Finset.mem_Ico] at hzx
    rw [Finset.mem_range]
    have hxU : x ≤ U := hU x hx
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, hunion] at hcard
  have hblockcard : ∀ x ∈ s, (Finset.Ico x (x + L)).card = L := by
    intro x _
    rw [Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hblockcard, Finset.sum_const, smul_eq_mul] at hcard
  exact hcard

end DyadicTranslatedPacking
