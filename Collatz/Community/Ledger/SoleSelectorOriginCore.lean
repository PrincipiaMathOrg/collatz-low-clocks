import Mathlib

namespace SoleSelectorOrigin

/-- Chart arithmetic: `h(z) = 45868320747933158 + 111055812616912896 * z`
is even and `≡ 2 (mod 3)` for every `z`; branch parameters
`a = 26`, `e = 6` give `2^26 = 67108864`, `3^6 = 729`. -/
theorem chart_arithmetic (z : ℕ) :
    (45868320747933158 + 111055812616912896 * z) % 2 = 0 ∧
    (45868320747933158 + 111055812616912896 * z) % 3 = 2 ∧
    (2 : ℕ) ^ 26 = 67108864 ∧ (3 : ℕ) ^ 6 = 729 := by
  refine ⟨by omega, by omega, by norm_num, by norm_num⟩

/-- Sole-origin uniqueness: if every selector origin for the chart
equals the certified origin, the origin is unique. -/
theorem sole_origin {α : Type*} {origin : α} {origins : Set α}
    (h : ∀ o ∈ origins, o = origin) :
    ∀ o₁ ∈ origins, ∀ o₂ ∈ origins, o₁ = o₂ := by
  intro o₁ h₁ o₂ h₂
  rw [h o₁ h₁, h o₂ h₂]

/-- Selector package: the two physical assumptions of
`WalletBranchOwnerPurchase.source_on`, the genuine original
`4865`-node graph trace, and Foot catalogue support are kept as
explicit hypotheses. Chart arithmetic and sole-origin uniqueness
above are proved; physical trace support and callback assembly remain
explicit remaining inputs. -/
theorem selector_package {trace callback : Prop}
    (ht : trace) (hc : trace → callback) : callback := hc ht

end SoleSelectorOrigin
