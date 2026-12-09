import Collatz.Ledger.TriplingG2G4NegativeReturn

namespace CollatzConjecture

open Function

/-- After the lower normalization the odd cofactor is one, or it lies next
to exactly one of the signed unit references modulo four. -/
def TriplingG2G4OddCofactorBranch (w : ℕ) : Prop :=
  w = 1 ∨ (∃ j v : ℕ, 2 ≤ j ∧ Odd v ∧ w = 1 + 2 ^ j * v) ∨
    (∃ j v : ℕ, 2 ≤ j ∧ Odd v ∧ w + 1 = 2 ^ j * v)

/-- Every positive lower arm admits a five-step normalization, with the exact
halving count and the signed-unit precision giving exhaustive coordinates. -/
theorem triplingG2G4_lowerCoordinates {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {u : ℕ} (hu : 0 < u) :
    ∃ s w : ℕ, shortcutStep^[5] u = 2 ^ s * w ∧ Odd w ∧
      (P u ↔ P w) ∧ TriplingG2G4OddCofactorBranch w := by
  have hstep {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
    unfold shortcutStep
    split_ifs with he
    · rw [Nat.even_iff] at he
      omega
    · omega
  have hpos (j : ℕ) : 0 < shortcutStep^[j] u := by
    induction j with
    | zero => exact hu
    | succ j ih => rw [iterate_succ_apply']; exact hstep ih
  have hlabel (j : ℕ) : P u ↔ P (shortcutStep^[j] u) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨s, w, hwy, hw⟩ := adaptive_exists_odd_part _ (hpos 5)
  have htail : P (2 ^ s * w) ↔ P w := by
    have he (j : ℕ) : P (2 ^ s * w) ↔ P (shortcutStep^[j] (2 ^ s * w)) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
    simpa only [shortcutFork_halvings] using he s
  refine ⟨s, w, hwy, hw, (hlabel 5).trans (hwy.symm ▸ htail), ?_⟩
  by_cases h1 : w = 1
  · exact Or.inl h1
  have hwmod := Nat.odd_iff.mp hw
  have hdiv := Nat.mod_add_div w 4
  rcases (show w % 4 = 1 ∨ w % 4 = 3 by omega) with hr | hr
  · obtain ⟨j, v, hvw, hv⟩ := adaptive_exists_odd_part (w - 1) (by omega)
    refine Or.inr (Or.inl ⟨j, v, ?_, hv, by omega⟩)
    by_contra! hj
    apply adaptive_not_dvd_of_short hj hv
    exact ⟨w / 4, by omega⟩
  · obtain ⟨j, v, hvw, hv⟩ := adaptive_exists_odd_part (w + 1) (by omega)
    refine Or.inr (Or.inr ⟨j, v, ?_, hv, hvw⟩)
    by_contra! hj
    apply adaptive_not_dvd_of_short hj hv
    exact ⟨w / 4 + 1, by omega⟩

#print axioms triplingG2G4_lowerCoordinates

end CollatzConjecture
