import Mathlib
import Collatz.Community.Ledger.TwoLevelWindow
import Collatz.Community.Ledger.TwoLevelStar

/-!
# Two-level cycles: the window count (*) as one counting theorem (part 29, §3)

Abstract form of the count in n-87a4d9ef0f, §3. Ranks `0 ≤ e < K`, a vector `D` nondecreasing on
`[0, K]` (convexity, `TwoLevelOneSign.two_level_convexity`), retained endpoints `R`, and cut points
`0 = p_0 ≤ p_1 ≤ … ≤ p_r = K` (the points `ℓS mod K`, `ℓ ≤ n`). Each retained endpoint carries a
key (its digit list, from a set of `N` lists) and, within one interval `[p_i, p_{i+1})`, equal keys
force `D ≡ D' (mod m)` (`m = 3^n`, `TwoLevelWindow.endpoint_residue`). Then
`|R| ≤ N (W/m + r) + Z` (`window_count`), where `D_K - D_0 ≤ W` and `Z` counts the ranks
with `D_{j+1} = D_j` (zeros of `E`). With `W = D_0`, `r = n + 1`, `|R| ≥ K - n` and `Z ≤ 2L`
this is (*): `K - 2L - n ≤ N (D_0/3^n + n + 1)`.

* `values_le`: `|R| ≤ |D(R)| + Z` (equal values of a monotone `D` need zero steps).
* `class_count`: one interval holds at most `N (w/m + 1)` values.
-/

namespace CollatzConjecture.TwoLevelCount

open Finset

/-- `e` has an earlier member of `R` with the same `D` value. -/
def HasEarlier (R : Finset ℕ) (D : ℕ → ℤ) (e : ℕ) : Prop := ∃ e' ∈ R, e' < e ∧ D e' = D e

theorem values_le {K : ℕ} (R : Finset ℕ) (D : ℕ → ℤ)
    (hmono : ∀ i j, i ≤ j → j ≤ K → D i ≤ D j) (hR : ∀ e ∈ R, e < K) :
    R.card ≤ (R.image D).card + ((range K).filter (fun j => D (j + 1) = D j)).card := by
  classical
  have hsplit := card_union_le (R.filter (HasEarlier R D)) (R.filter (fun e => ¬ HasEarlier R D e))
  have hu : R.filter (HasEarlier R D) ∪ R.filter (fun e => ¬ HasEarlier R D e) = R := by
    ext e; by_cases hq : HasEarlier R D e <;> simp [hq]
  rw [hu] at hsplit
  have h1 : (R.filter (fun e => ¬ HasEarlier R D e)).card ≤ (R.image D).card := by
    apply card_le_card_of_injOn D
    · intro e he
      rw [Finset.mem_coe, mem_filter] at he
      exact mem_image_of_mem D he.1
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe, mem_filter] at he1 he2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact he2.2 ⟨e1, he1.1, hlt, heq⟩
      · exact he1.2 ⟨e2, he2.1, hlt, heq.symm⟩
  have h2 : (R.filter (HasEarlier R D)).card ≤
      ((range K).filter (fun j => D (j + 1) = D j)).card := by
    apply card_le_card_of_injOn (fun e => e - 1)
    · intro e he
      rw [Finset.mem_coe, mem_filter] at he
      obtain ⟨heR, e', he'R, hlt, heq⟩ := he
      have heK := hR e heR
      rw [Finset.mem_coe, mem_filter, mem_range]
      dsimp only
      refine ⟨by omega, ?_⟩
      have a1 := hmono e' (e - 1) (by omega) (by omega)
      have a2 := hmono (e - 1) e (by omega) (by omega)
      rw [show e - 1 + 1 = e by omega]
      linarith
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe, mem_filter] at he1 he2
      obtain ⟨_, a, _, ha, _⟩ := he1
      obtain ⟨_, b, _, hb, _⟩ := he2
      dsimp only at heq
      omega
  omega

theorem class_count {α : Type*} [DecidableEq α] (s : Finset ℕ) (D : ℕ → ℤ) (key : ℕ → α)
    (P : Finset α) (hP : ∀ e ∈ s, key e ∈ P) {m a w : ℤ} (hm : 0 < m) (hw : 0 ≤ w)
    (hs : ∀ e ∈ s, a ≤ D e ∧ D e ≤ a + w)
    (hr : ∀ e ∈ s, ∀ e' ∈ s, key e = key e' → D e ≡ D e' [ZMOD m]) :
    ((s.image D).card : ℤ) ≤ P.card * (w / m + 1) := by
  have hsub : s.image D ⊆ P.biUnion (fun p => (s.filter (fun e => key e = p)).image D) := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    exact mem_biUnion.2 ⟨key e, hP e he, mem_image.2 ⟨e, mem_filter.2 ⟨he, rfl⟩, rfl⟩⟩
  have h1 := le_trans (card_le_card hsub) card_biUnion_le
  have h2 : ∀ p ∈ P, (((s.filter (fun e => key e = p)).image D).card : ℤ) ≤ w / m + 1 := by
    intro p _
    apply TwoLevelWindow.count_le (a := a) hm hw
    · intro v hv
      obtain ⟨e, he, rfl⟩ := mem_image.1 hv
      exact hs e (mem_filter.1 he).1
    · intro v hv v' hv'
      obtain ⟨e, he, rfl⟩ := mem_image.1 hv
      obtain ⟨e', he', rfl⟩ := mem_image.1 hv'
      exact hr e (mem_filter.1 he).1 e' (mem_filter.1 he').1
        (by rw [(mem_filter.1 he).2, (mem_filter.1 he').2])
  have h3 : ((s.image D).card : ℤ) ≤ ∑ p ∈ P, (((s.filter (fun e => key e = p)).image D).card : ℤ) := by
    exact_mod_cast h1
  have h4 : ∑ p ∈ P, (((s.filter (fun e => key e = p)).image D).card : ℤ) ≤ P.card • (w / m + 1) :=
    sum_le_card_nsmul _ _ _ h2
  rw [nsmul_eq_mul] at h4
  linarith

theorem cover {K r : ℕ} {p : ℕ → ℕ} (hp0 : p 0 = 0) (hpr : p r = K) {e : ℕ} (he : e < K) :
    ∃ i < r, p i ≤ e ∧ e < p (i + 1) := by
  classical
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, hp0] at hpr; omega
    · exact h
  have hex : ∃ i, e < p (i + 1) := ⟨r - 1, by rw [Nat.sub_add_cancel hr, hpr]; exact he⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show e < p (r - 1 + 1) by rw [Nat.sub_add_cancel hr, hpr]; exact he)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, hp0]; exact Nat.zero_le e
    · have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h] at hm
      omega

/-- **The window count (*)** of part 29, §3, in abstract form. -/
theorem window_count {α : Type*} [DecidableEq α] {K r : ℕ} (R : Finset ℕ) (D : ℕ → ℤ)
    (key : ℕ → α) (P : Finset α) (p : ℕ → ℕ) {m W : ℤ} (hm : 0 < m)
    (hmono : ∀ i j, i ≤ j → j ≤ K → D i ≤ D j) (hR : ∀ e ∈ R, e < K)
    (hP : ∀ e ∈ R, key e ∈ P) (hp0 : p 0 = 0) (hpr : p r = K)
    (hpm : ∀ i < r, p i ≤ p (i + 1)) (hpK : ∀ i ≤ r, p i ≤ K) (hW : D K - D 0 ≤ W)
    (hcls : ∀ i < r, ∀ e ∈ R, ∀ e' ∈ R, p i ≤ e → e < p (i + 1) → p i ≤ e' → e' < p (i + 1) →
      key e = key e' → D e ≡ D e' [ZMOD m]) :
    (R.card : ℤ) ≤ P.card * (W / m + r) +
      ((range K).filter (fun j => D (j + 1) = D j)).card := by
  classical
  set Ri : ℕ → Finset ℕ := fun i => R.filter (fun e => p i ≤ e ∧ e < p (i + 1)) with hRi
  have hsub : R.image D ⊆ (range r).biUnion (fun i => (Ri i).image D) := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨i, hi, h1, h2⟩ := cover hp0 hpr (hR e he)
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_image.2 ⟨e, mem_filter.2 ⟨he, h1, h2⟩, rfl⟩⟩
  have hV : ((R.image D).card : ℤ) ≤ ∑ i ∈ range r, (((Ri i).image D).card : ℤ) := by
    exact_mod_cast le_trans (card_le_card hsub) card_biUnion_le
  have hci : ∀ i < r, (((Ri i).image D).card : ℤ) ≤
      P.card * ((D (p (i + 1)) - D (p i)) / m + 1) := by
    intro i hi
    apply class_count (Ri i) D key P (fun e he => hP e (mem_filter.1 he).1) (a := D (p i)) hm
    · have := hmono (p i) (p (i + 1)) (hpm i hi) (hpK (i + 1) (by omega)); linarith
    · intro e he
      obtain ⟨heR, h1, h2⟩ := mem_filter.1 he
      have a1 := hmono (p i) e h1 (le_of_lt (hR e heR))
      have a2 := hmono e (p (i + 1)) h2.le (hpK (i + 1) (by omega))
      constructor <;> linarith
    · intro e he e' he' hk
      obtain ⟨heR, h1, h2⟩ := mem_filter.1 he
      obtain ⟨he'R, h1', h2'⟩ := mem_filter.1 he'
      exact hcls i hi e heR e' he'R h1 h2 h1' h2' hk
  have hsumw : ∑ i ∈ range r, (D (p (i + 1)) - D (p i)) ≤ W := by
    rw [sum_range_sub (fun i => D (p i)) r, hpr, hp0]; exact hW
  have hstar := TwoLevelStar.sum_count (N := (P.card : ℤ)) (by positivity) hm
    (fun i => D (p (i + 1)) - D (p i)) (fun i => (((Ri i).image D).card : ℤ)) hsumw hci
  have hval := values_le R D hmono hR
  have hval' : (R.card : ℤ) ≤ ((R.image D).card : ℤ) +
      (((range K).filter (fun j => D (j + 1) = D j)).card : ℤ) := by exact_mod_cast hval
  linarith

end CollatzConjecture.TwoLevelCount
