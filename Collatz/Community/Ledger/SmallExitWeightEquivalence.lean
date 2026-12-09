import Collatz.Ledger.LastExit

/-! # The small-exit-weight statement is equivalent to the absence of divergent orbits

`noDivergentOrbit_of_smallExitWeights` derives `NoDivergentOrbit` from a monotone weight
that is eventually positive on unbounded orbits and small on exit candidates along
unbounded cutoffs. The converse holds for a trivial reason: if no positive orbit is
unbounded, the zero weight satisfies all three requirements, the second one vacuously.
So the open step `Routes.LastExit.exists_smallExitWeight` is logically equivalent to
`NoDivergentOrbit`, for every horizon function. The statement does not become easier by
choosing the weight; all content lies in the smallness of a weight that is known to be
positive on unbounded orbits.
-/

namespace CollatzConjecture
namespace SmallExitWeight

/-- The statement of `Routes.LastExit.exists_smallExitWeight`. -/
def Statement : Prop :=
  ∃ (w : ℕ → ℝ) (H : ℕ → ℕ),
    (∀ x, w x ≤ w (collatzStep x)) ∧
    (∀ n, 0 < n → (∀ B, ∃ m, B < collatzStep^[m] n) →
      ∃ i, 0 < w (collatzStep^[i] n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ x, ExitCandidate X (H X) x → w x < ε)

/-- Without divergent orbits the zero weight works with any horizon function. -/
theorem statement_of_noDivergentOrbit (h : NoDivergentOrbit) (H : ℕ → ℕ) :
    (∀ x, (fun _ : ℕ => (0 : ℝ)) x ≤ (fun _ : ℕ => (0 : ℝ)) (collatzStep x)) ∧
    (∀ n, 0 < n → (∀ B, ∃ m, B < collatzStep^[m] n) →
      ∃ i, 0 < (fun _ : ℕ => (0 : ℝ)) (collatzStep^[i] n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ x, ExitCandidate X (H X) x → (fun _ : ℕ => (0 : ℝ)) x < ε) := by
  refine ⟨fun _ => le_refl _, ?_, ?_⟩
  · intro n hn hu
    obtain ⟨B, hB⟩ := h n hn
    obtain ⟨m, hm⟩ := hu B
    exact absurd (hB m) (not_le.mpr hm)
  · intro ε hε R
    exact ⟨R, le_refl R, fun _ _ => hε⟩

theorem statement_iff_noDivergentOrbit : Statement ↔ NoDivergentOrbit := by
  constructor
  · rintro ⟨w, H, hmono, hpositive, hsmall⟩
    exact noDivergentOrbit_of_smallExitWeights w H hmono hpositive hsmall
  · intro h
    exact ⟨fun _ => 0, fun _ => 0, statement_of_noDivergentOrbit h (fun _ => 0)⟩

/-- A weight that is positive somewhere on an unbounded orbit of a positive start cannot
be monotone and small on the exit candidates: the three requirements are jointly
inconsistent with the existence of such an orbit, whatever the weight. -/
theorem no_unbounded_orbit_of_weight (w : ℕ → ℝ) (H : ℕ → ℕ)
    (hmono : ∀ x, w x ≤ w (collatzStep x))
    (hpositive : ∀ n, 0 < n → (∀ B, ∃ m, B < collatzStep^[m] n) →
      ∃ i, 0 < w (collatzStep^[i] n))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ x, ExitCandidate X (H X) x → w x < ε)
    (n : ℕ) (hn : 0 < n) : ¬ ∀ B, ∃ m, B < collatzStep^[m] n := by
  intro hu
  obtain ⟨B, hB⟩ := noDivergentOrbit_of_smallExitWeights w H hmono hpositive hsmall n hn
  obtain ⟨m, hm⟩ := hu B
  exact absurd (hB m) (not_le.mpr hm)

end SmallExitWeight
end CollatzConjecture
