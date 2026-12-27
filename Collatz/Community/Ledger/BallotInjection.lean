import Mathlib.Tactic

namespace CollatzConjecture.BallotInjection

/-- Injection bound: if live hits inject into a ballot set of size
    `64 * B`, the hit count is at most `64 * B`. -/
theorem hits_le_of_injection {α β : Type*} [Fintype α] [Fintype β]
    {B : ℕ} (hβ : Fintype.card β = 64 * B)
    (f : α → β) (hf : Function.Injective f) :
    Fintype.card α ≤ 64 * B := by
  have h := Fintype.card_le_of_injective f hf
  rw [hβ] at h
  exact h

/-- Finset form: an injection from a hit set into `range (64*B)`
    bounds its cardinality. -/
theorem card_le_of_injOn {hits : Finset ℕ} {B : ℕ}
    (f : ℕ → ℕ) (hf : Set.InjOn f hits)
    (hmaps : ∀ x ∈ hits, f x < 64 * B) :
    hits.card ≤ 64 * B := by
  have h := Finset.card_le_card_of_injOn f
    (fun x hx => Finset.mem_range.mpr (hmaps x hx)) hf
  simpa using h

/-- Ratio consequence: if `oor ≥ c0 * S` with `c0 = 227 / 2^33`
    (ray0 lower bound, explicit hypothesis) and `S ≤ 64 * B` with
    `B ≤ oor` scale... stated in clean conditional form: from
    `oor ≥ (227/2^33) * X` and `S ≤ 64 * X` with `X > 0`, the ratio
    `oor / S ≥ 227 / (64 * 2^33)` whenever `S > 0`. -/
theorem ratio_lower {oor S X : ℚ} (hX : 0 < X) (hS : 0 < S)
    (hoor : (227 / 2 ^ 33) * X ≤ oor) (hSle : S ≤ 64 * X) :
    227 / (64 * 2 ^ 33) ≤ oor / S := by
  rw [le_div_iff₀ hS]
  have h1 : (227 / (64 * 2 ^ 33 : ℚ)) * S
      ≤ (227 / (64 * 2 ^ 33 : ℚ)) * (64 * X) := by
    apply mul_le_mul_of_nonneg_left hSle
    positivity
  refine (h1.trans_eq ?_).trans hoor
  field_simp

/-- The numerical constant exceeds `4 * 10^(-10)`, exact check. -/
theorem constant_bound : (4 : ℚ) / 10 ^ 10 < 227 / (64 * 2 ^ 33) := by
  norm_num

end CollatzConjecture.BallotInjection
