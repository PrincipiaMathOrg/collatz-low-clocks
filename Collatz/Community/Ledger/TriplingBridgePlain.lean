import Mathlib
import Collatz.Community.Ledger.TriplingTowerForkRoute

namespace CollatzConjecture.TriplingBridgePlain

open TriplingTowerForkRoute

/-- Bridge data from two plain affine certificates: one for the chart
`B = a + s*k`, one for `9*B - 1 = (9*a - 1) + (9*s)*k` (needs `a ≥ 1`).
`follow_label` itself is private in `TriplingTowerForkRoute`; this uses its
public consequence `plain_sound`. Equal endpoints then give
`P B ↔ P (9*B - 1)` by transitivity. -/
theorem bridge_endpoints {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B a s F den k : ℕ} {w₁ w₂ : List ℕ} (ha : 1 ≤ a)
    (h₁ : checkPlain a s F den w₁ = true)
    (budget₁ : F * (a + s * k) ≤ W B)
    (h₂ : checkPlain (9 * a - 1) (9 * s) F den w₂ = true)
    (budget₂ : F * ((9 * a - 1) + 9 * s * k) ≤ W B)
    (below : TriplingAgreementBelowWith W P B) :
    ∃ y₁ y₂ : ℕ, 0 < y₁ ∧ 0 < y₂ ∧
      den * y₁ < F * (a + s * k) ∧
      den * y₂ < F * ((9 * a - 1) + 9 * s * k) ∧
      (P (a + s * k) ↔ P y₁) ∧
      (P (9 * (a + s * k) - 1) ↔ P y₂) := by
  obtain ⟨y₁, hy₁, hfee₁, hiff₁⟩ := plain_sound hp hw h₁ budget₁ below
  obtain ⟨y₂, hy₂, hfee₂, hiff₂⟩ := plain_sound hp hw h₂ budget₂ below
  have hrw : (9 * a - 1) + 9 * s * k = 9 * (a + s * k) - 1 := by
    have hsk : 9 * s * k = 9 * (s * k) := by ring
    omega
  rw [hrw] at hiff₂
  exact ⟨y₁, y₂, hy₁, hy₂, hfee₁, hfee₂, hiff₁, hiff₂⟩

/-- Equal bridge endpoints give the gate equivalence `P B ↔ P (9*B - 1)`. -/
theorem bridge_of_equal_endpoints {P : ℕ → Prop} {B y : ℕ}
    (h₁ : P B ↔ P y) (h₂ : P (9 * B - 1) ↔ P y) :
    P B ↔ P (9 * B - 1) :=
  h₁.trans h₂.symm

end CollatzConjecture.TriplingBridgePlain
