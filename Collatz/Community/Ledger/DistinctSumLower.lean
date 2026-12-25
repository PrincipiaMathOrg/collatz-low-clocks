import Mathlib

/-!
# `K` distinct naturals sum to at least `K(K-1)/2`

Used in Rossi n-981bf06d26 §5: `K` distinct positive first differences give
`K(K-1)/2 ≤ Σ D_j = 16 m`. Stated without division as `K (K - 1) ≤ 2 Σ`, and with a scale `q`
(distinct multiples of `q`, as the `D_j/4` there).
-/

namespace CollatzConjecture.DistinctSumLower

open Finset

theorem card_le_of_lt {s : Finset ℕ} {a : ℕ} (h : ∀ x ∈ s, x < a) : s.card ≤ a := by
  have : s ⊆ range a := fun x hx => mem_range.2 (h x hx)
  simpa using card_le_card this

theorem two_sum_ge (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem hnot, sum_insert hnot]
    have hc := card_le_of_lt hlt
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · rw [h0]; simp
    · have : (s.card + 1) * s.card = s.card * (s.card - 1) + 2 * s.card := by
        obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
        rw [hk]; simp; ring
      rw [this]
      nlinarith

/-- Scaled version: `K` distinct naturals, all divisible by `q`, have
`q K (K-1) ≤ 2 Σ`. -/
theorem two_sum_ge_scaled {s : Finset ℕ} {q : ℕ} (hq : 0 < q) (hdiv : ∀ x ∈ s, q ∣ x) :
    q * (s.card * (s.card - 1)) ≤ 2 * ∑ x ∈ s, x := by
  have hinj : Set.InjOn (fun x => x / q) s := by
    intro x hx y hy h
    simp only at h
    rw [← Nat.div_mul_cancel (hdiv x hx), ← Nat.div_mul_cancel (hdiv y hy), h]
  have h1 := two_sum_ge (s.image (fun x => x / q))
  rw [card_image_of_injOn hinj, sum_image hinj] at h1
  have h2 : ∑ x ∈ s, x = q * ∑ x ∈ s, x / q := by
    rw [mul_sum]
    exact sum_congr rfl (fun x hx => (Nat.mul_div_cancel' (hdiv x hx)).symm)
  rw [h2]
  calc q * (s.card * (s.card - 1)) ≤ q * (2 * ∑ x ∈ s, x / q) := Nat.mul_le_mul_left _ h1
    _ = 2 * (q * ∑ x ∈ s, x / q) := by ring

end CollatzConjecture.DistinctSumLower
