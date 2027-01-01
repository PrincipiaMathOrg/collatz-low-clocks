import Collatz.Community.Ledger.DescentDensityOne
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! # Natural density zero for the literal sparse gate set

Section 3 of n-22d20370d1 (requested by @kelvinleung). `Llive x` means `0 < x` and
`x ≤ shortcutStep^[i] x` for every `i ≤ Nat.size x`. The Terras-style moment bound
`DescentDensity.card_high_oddCount_le` (already landed) shows these starts have natural
density zero: a live `x ≥ 32^(m+1)` has `Nat.size x > 5m`, so it must have more than `3m`
odd steps among its first `5m` shortcut steps.

The literal set `TriplingMersenneSupport.S` (unchanged `Nat.size` fuel, unchanged
`paperRequests` table) is transferred row by row. `paper_ray_bounds` gives a positive
parent stride, and its bound `parent < 196609 * source` forces a positive source stride.
On each row the cofactor `t ↦ source r t` is injective, and a surviving source is `0` or
live. So every row has density zero, and so does the finite union. The table is kept
abstract and never decoded here.

This is a counting statement only. It says nothing about any individual start, and it
does not bear on whether `StepOn S` holds.
-/

namespace CollatzConjecture
namespace SparseGateDensityZero

open Finset TriplingOneFamilySparseRequests

open Classical in
/-- Natural density zero, in the explicit `ε`-form. -/
def ZeroDensity (A : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ X ≥ N₀, (((range X).filter A).card : ℝ) ≤ ε * X

/-- The live starts: positive and never below the start through clock `Nat.size x`. -/
def Llive (x : ℕ) : Prop := 0 < x ∧ ∀ i ≤ Nat.size x, x ≤ shortcutStep^[i] x

section general

open Classical

theorem zeroDensity_mono {A B : ℕ → Prop} (h : ∀ x, A x → B x) (hB : ZeroDensity B) :
    ZeroDensity A := by
  intro ε hε
  obtain ⟨N₀, hN⟩ := hB ε hε
  refine ⟨N₀, fun X hX => le_trans ?_ (hN X hX)⟩
  have hsub : (range X).filter A ⊆ (range X).filter B := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.2⟩
  exact_mod_cast card_le_card hsub

theorem zeroDensity_or {A B : ℕ → Prop} (hA : ZeroDensity A) (hB : ZeroDensity B) :
    ZeroDensity (fun x => A x ∨ B x) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hA (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hB (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun X hX => ?_⟩
  have e1 := h₁ X (le_of_max_le_left hX)
  have e2 := h₂ X (le_of_max_le_right hX)
  have hsub : (range X).filter (fun x => A x ∨ B x) ⊆
      (range X).filter A ∪ (range X).filter B := by
    intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have hc : (((range X).filter (fun x => A x ∨ B x)).card : ℝ) ≤
      ((range X).filter A).card + ((range X).filter B).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hfin : (((range X).filter (fun x => A x ∨ B x)).card : ℝ) ≤ ε * X := by linarith
  convert hfin

theorem zeroDensity_false : ZeroDensity (fun _ => False) := by
  intro ε hε
  refine ⟨0, fun X _ => ?_⟩
  have he : (range X).filter (fun _ => False) = ∅ := by
    ext x
    simp
  have hfin : (((range X).filter (fun _ => False)).card : ℝ) ≤ ε * X := by
    rw [he, card_empty, Nat.cast_zero]
    positivity
  convert hfin

theorem zeroDensity_eq (a : ℕ) : ZeroDensity (fun x => x = a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun X hX => ?_⟩
  have hc : ((range X).filter (fun x => x = a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [mem_filter] at hx hy
    rw [hx.2, hy.2]
  have hX' : (N : ℝ) ≤ X := by exact_mod_cast hX
  have h1 : 1 ≤ ε * X := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hc' : (((range X).filter (fun x => x = a)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  have hfin : (((range X).filter (fun x => x = a)).card : ℝ) ≤ ε * X := by linarith
  convert hfin

/-- A density-zero set has few members below any fixed linear scale `B (X+1)`. -/
theorem zeroDensity_scaled {A : ℕ → Prop} (hA : ZeroDensity A) (B : ℕ) (hB : 0 < B) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ X ≥ N₀,
      (((range (B * (X + 1))).filter A).card : ℝ) ≤ ε * X := by
  intro ε hε
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨N₀, hN⟩ := hA (ε / (2 * B)) (by positivity)
  refine ⟨N₀ + 1, fun X hX => ?_⟩
  have hle : N₀ ≤ B * (X + 1) := by nlinarith
  have h := hN _ hle
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have e : ε / (2 * B) * ((B * (X + 1) : ℕ) : ℝ) = ε * (X + 1) / 2 := by
    push_cast
    field_simp
    try ring
  rw [e] at h
  nlinarith

theorem zeroDensity_list_any {α : Type*} (R : α → ℕ → Prop) :
    ∀ l : List α, (∀ r ∈ l, ZeroDensity (R r)) →
      ZeroDensity (fun c => ∃ r ∈ l, R r c)
  | [], _ => zeroDensity_mono (fun c ⟨r, hr, _⟩ => by simp at hr) zeroDensity_false
  | a :: l, h => by
      have ha := h a (by simp)
      have hl := zeroDensity_list_any R l (fun r hr => h r (by simp [hr]))
      refine zeroDensity_mono (B := fun c => R a c ∨ ∃ r ∈ l, R r c) ?_ (zeroDensity_or ha hl)
      rintro c ⟨r, hr, hc⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl hc
      · exact Or.inr ⟨r, hr, hc⟩

theorem zeroDensity_tendsto {A : ℕ → Prop} (hA : ZeroDensity A) :
    Filter.Tendsto (fun X : ℕ => (((range X).filter A).card : ℝ) / X)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN⟩ := hA (ε / 2) (by positivity)
  refine ⟨N₀ + 1, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h := hN X (by omega)
  have hnn : (0 : ℝ) ≤ (((range X).filter A).card : ℝ) / X := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hXpos]
  nlinarith

end general

/-! ## The live starts -/

theorem shortcutStep_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  by_cases he : Even n
  · rw [if_pos he]
    obtain ⟨k, hk⟩ := he
    omega
  · rw [if_neg he]
    omega

theorem iterate_shortcutStep_pos {n : ℕ} (hn : 0 < n) : ∀ i, 0 < shortcutStep^[i] n
  | 0 => hn
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact shortcutStep_pos (iterate_shortcutStep_pos hn i)

theorem seven_mul_le (m : ℕ) (hm : 1 ≤ m) : 7 * 27 ^ m ≤ 32 ^ (m + 1) := by
  have := DescentDensity.seven_mul_pow_lt m hm
  rw [pow_succ]
  omega

/-- A live start at least `32^(m+1)` has more than `3m` odd steps among its first `5m`. -/
theorem high_oddCount_of_live {m x : ℕ} (hm : 1 ≤ m) (hx : 32 ^ (m + 1) ≤ x)
    (hl : Llive x) : 3 * m < shortcutOddCount (5 * m) x := by
  by_contra hc
  push_neg at hc
  have hsize : 5 * m ≤ Nat.size x := by
    by_contra hs
    push_neg at hs
    have h1 : Nat.size x ≤ 5 * m := hs.le
    have h2 := Nat.size_le.mp h1
    have h3 : (2 : ℕ) ^ (5 * m) ≤ 32 ^ (m + 1) := by
      calc (2 : ℕ) ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
        _ ≤ 32 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlt := DescentDensity.shortcutIterate_lt_of_oddCount_le hm hc
    ((seven_mul_le m hm).trans hx)
  have hge := hl.2 (5 * m) hsize
  omega

open Classical in
theorem card_live_le (m X : ℕ) (hm : 1 ≤ m) :
    (((range X).filter Llive).card : ℝ) ≤
      (32 : ℝ) ^ (m + 1) + ((X : ℝ) + 2 ^ (5 * m)) * (3125 / 3456 : ℝ) ^ m := by
  have hsub : (range X).filter Llive ⊆
      range (32 ^ (m + 1)) ∪ (range X).filter (fun n => 3 * m < shortcutOddCount (5 * m) n) := by
    intro x hx
    simp only [mem_filter, mem_union, mem_range] at hx ⊢
    by_cases hsmall : x < 32 ^ (m + 1)
    · exact Or.inl hsmall
    · exact Or.inr ⟨hx.1, high_oddCount_of_live hm (by omega) hx.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hc
  have hc' : (((range X).filter Llive).card : ℝ) ≤ ((32 ^ (m + 1) : ℕ) : ℝ) +
      (((range X).filter (fun n => 3 * m < shortcutOddCount (5 * m) n)).card : ℝ) := by
    exact_mod_cast hc
  have h2 := DescentDensity.card_high_oddCount_le m X
  push_cast at hc'
  linarith

/-- The live starts have natural density zero (Terras). -/
theorem llive_zeroDensity : ZeroDensity Llive := by
  intro ε hε
  have hρ0 : (0 : ℝ) ≤ 3125 / 3456 := by norm_num
  have hρ1 : (3125 / 3456 : ℝ) < 1 := by norm_num
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity) hρ1
  set m := k + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hρm : (3125 / 3456 : ℝ) ^ m ≤ ε / 3 := by
    have : (3125 / 3456 : ℝ) ^ m ≤ (3125 / 3456 : ℝ) ^ k :=
      pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
    linarith
  set C : ℝ := (32 : ℝ) ^ (m + 1) + 2 ^ (5 * m) with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * C / ε)
  refine ⟨N, fun X hX => ?_⟩
  have h := card_live_le m X hm
  have hX' : (N : ℝ) ≤ X := by exact_mod_cast hX
  have hCX : 3 * C ≤ ε * X := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hρpos : 0 ≤ (3125 / 3456 : ℝ) ^ m := by positivity
  have hρle1 : (3125 / 3456 : ℝ) ^ m ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have h2pos : (0 : ℝ) ≤ 2 ^ (5 * m) := by positivity
  have hXnn : (0 : ℝ) ≤ X := by positivity
  have e1 : (X : ℝ) * (3125 / 3456 : ℝ) ^ m ≤ X * (ε / 3) :=
    mul_le_mul_of_nonneg_left hρm hXnn
  have e2 : (2 : ℝ) ^ (5 * m) * (3125 / 3456 : ℝ) ^ m ≤ 2 ^ (5 * m) :=
    mul_le_of_le_one_right h2pos hρle1
  rw [hC] at hCX
  nlinarith

/-! ## Transfer to the literal sparse set -/

theorem drops_false_spec (n : ℕ) :
    ∀ f x, drops n f x = false → ∀ i ≤ f, ¬ (0 < shortcutStep^[i] x ∧ shortcutStep^[i] x < n)
  | 0, x, h, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [drops] using h
  | f + 1, x, h, i, hi => by
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      cases i with
      | zero => exact h.1
      | succ i =>
          rw [Function.iterate_succ_apply]
          exact drops_false_spec n f _ h.2 i (by omega)

/-- A source that survives the literal `Nat.size` test is `0` or live. -/
theorem survivor_live {y : ℕ} (h : drops y (Nat.size y) y = false) : y = 0 ∨ Llive y := by
  rcases Nat.eq_zero_or_pos y with hy | hy
  · exact Or.inl hy
  · refine Or.inr ⟨hy, fun i hi => ?_⟩
    have := drops_false_spec y _ y h i hi
    have hp := iterate_shortcutStep_pos hy i
    by_contra hc
    exact this ⟨hp, by omega⟩

/-- The parents on one row whose source survives the literal test. -/
def RowLive (r : RequestRay) (c : ℕ) : Prop :=
  ∃ t, parent r t = c ∧ drops (source r t) (Nat.size (source r t)) (source r t) = false

theorem zeroDensity_live_or_zero : ZeroDensity (fun y => y = 0 ∨ Llive y) :=
  zeroDensity_or (zeroDensity_eq 0) llive_zeroDensity

theorem rowLive_zeroDensity {r : RequestRay} (hp : 0 < r.parentStride)
    (hs : 0 < r.sourceStride) : ZeroDensity (RowLive r) := by
  classical
  intro ε hε
  set B := r.sourceBase + r.sourceStride + 1 with hBdef
  obtain ⟨N₀, hN⟩ := zeroDensity_scaled zeroDensity_live_or_zero B (by omega) ε hε
  refine ⟨N₀, fun X hX => ?_⟩
  have hNX := hN X hX
  have key : ((range X).filter (RowLive r)).card ≤
      ((range (B * (X + 1))).filter (fun y => y = 0 ∨ Llive y)).card := by
    apply card_le_card_of_injOn (fun c => source r ((c - r.parentBase) / r.parentStride))
    · intro c hc
      simp only [coe_filter, Set.mem_setOf_eq, mem_range, RowLive] at hc
      obtain ⟨hcX, t, ht, hsurv⟩ := hc
      have htc : (c - r.parentBase) / r.parentStride = t := by
        rw [← ht]
        unfold parent
        rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]
      simp only [coe_filter, Set.mem_setOf_eq, mem_range]
      rw [htc]
      refine ⟨?_, survivor_live hsurv⟩
      have htX : t ≤ X := by
        have : t ≤ parent r t := by
          unfold parent
          nlinarith
        omega
      have hst : r.sourceStride * t ≤ r.sourceStride * X := Nat.mul_le_mul_left _ htX
      unfold source
      rw [hBdef]
      nlinarith
    · intro c hc c' hc' heq
      simp only [coe_filter, Set.mem_setOf_eq, RowLive] at hc hc'
      obtain ⟨_, t, ht, _⟩ := hc
      obtain ⟨_, t', ht', _⟩ := hc'
      have htc : (c - r.parentBase) / r.parentStride = t := by
        rw [← ht]; unfold parent
        rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]
      have htc' : (c' - r.parentBase) / r.parentStride = t' := by
        rw [← ht']; unfold parent
        rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]
      simp only at heq
      rw [htc, htc'] at heq
      unfold source at heq
      have : t = t' := Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel heq)
      rw [← ht, ← ht', this]
  have k : (((range X).filter (RowLive r)).card : ℝ) ≤
      (((range (B * (X + 1))).filter (fun y => y = 0 ∨ Llive y)).card : ℝ) := by
    exact_mod_cast key
  refine le_trans k ?_
  convert hNX

/-- The bound `parent < K * source` at every cofactor forces a positive source stride. -/
theorem sourceStride_pos {r : RequestRay} {K : ℕ}
    (h : 0 < r.parentStride ∧ ∀ t, 0 < parent r t ∧ parent r t % 144 = 10 ∧
      parent r t < K * source r t) : 0 < r.sourceStride := by
  by_contra h0
  have hz : r.sourceStride = 0 := by omega
  have ht := (h.2 (K * r.sourceBase)).2.2
  unfold parent source at ht
  rw [hz, zero_mul, add_zero] at ht
  have : K * r.sourceBase ≤ r.parentStride * (K * r.sourceBase) :=
    Nat.le_mul_of_pos_left _ h.1
  linarith

/-- Density zero for any request list with the `RayBounds` guards. -/
theorem sparse_size_zeroDensity {rays : List RequestRay} {K : ℕ}
    (bounds : RayBounds rays K) :
    ZeroDensity (fun c => sparse Nat.size rays c = true) := by
  refine zeroDensity_mono (B := fun c => ∃ r ∈ rays, RowLive r c) ?_
    (zeroDensity_list_any RowLive rays (fun r hr =>
      rowLive_zeroDensity (bounds r hr).1 (sourceStride_pos (bounds r hr))))
  intro c hc
  obtain ⟨r, hr, t, _, ht, _, hsurv⟩ := sparse_iff.mp hc
  exact ⟨r, hr, t, ht, hsurv⟩

/-- **The literal sparse gate set has natural density zero** (ε-form), with its
`Nat.size` test and its `paperRequests` table unchanged. -/
theorem S_zeroDensity : ZeroDensity TriplingMersenneSupport.S :=
  sparse_size_zeroDensity OneFamilyPaperRequestBounds.paper_ray_bounds

open Classical in
/-- The same statement as a limit of counting fractions. -/
theorem S_density_zero :
    Filter.Tendsto
      (fun X : ℕ => (((range X).filter TriplingMersenneSupport.S).card : ℝ) / X)
      Filter.atTop (nhds 0) :=
  zeroDensity_tendsto S_zeroDensity

open Classical in
/-- The live starts as a limit of counting fractions. -/
theorem llive_density_zero :
    Filter.Tendsto (fun X : ℕ => (((range X).filter Llive).card : ℝ) / X)
      Filter.atTop (nhds 0) :=
  zeroDensity_tendsto llive_zeroDensity

end SparseGateDensityZero
end CollatzConjecture

#print axioms CollatzConjecture.SparseGateDensityZero.S_density_zero
#print axioms CollatzConjecture.SparseGateDensityZero.llive_density_zero
