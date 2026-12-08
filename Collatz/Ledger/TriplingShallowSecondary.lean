import Collatz.Ledger.TriplingDeepAdaptiveReturns

namespace CollatzConjecture

open Function

/-- The depth-zero blocked branch becomes an adjacent pair at the negative fixed point. -/
theorem triplingComparison_iff_shallowSecondary {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {k h u : ℕ}
    (hu : 0 < u) (hshape : 42 + 81 * k = 2 ^ h * u) :
    (P (73 + 144 * k) ↔ P (9 * (73 + 144 * k) - 1)) ↔
      (P (3 ^ h * u - 1) ↔ P (3 ^ h * (3 * u) - 1)) := by
  have hleft : shortcutStep^[4] (73 + 144 * k) = 125 + 243 * k := by
    rw [show 144 * k = 2 ^ 4 * (9 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 73 = 125 by decide, show shortcutSlope 4 73 = 27 by decide]
    ring
  have hright : shortcutStep^[4] (9 * (73 + 144 * k) - 1) = 41 + 81 * k := by
    rw [show 9 * (73 + 144 * k) - 1 = 656 + 2 ^ 4 * (81 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[4] 656 = 41 by decide,
      show shortcutSlope 4 656 = 1 by decide]
    ring
  have hlabel (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  have hY : 41 + 81 * k = 2 ^ h * u - 1 := by omega
  have hZ : 125 + 243 * k = 2 ^ h * (3 * u) - 1 := by
    calc
      _ = 3 * (42 + 81 * k) - 1 := by omega
      _ = _ := congrArg (· - 1) (by rw [hshape]; ring)
  have h₁ : P (73 + 144 * k) ↔ P (3 ^ h * (3 * u) - 1) := by
    exact (by simpa only [hleft, hZ] using hlabel 4 (73 + 144 * k) :
      P (73 + 144 * k) ↔ P (2 ^ h * (3 * u) - 1)).trans
      (by simpa only [adaptive_odd_shift h (3 * u) (by omega)] using
        hlabel h (2 ^ h * (3 * u) - 1))
  have h₂ : P (9 * (73 + 144 * k) - 1) ↔ P (3 ^ h * u - 1) := by
    exact (by simpa only [hright, hY] using hlabel 4 (9 * (73 + 144 * k) - 1) :
      P (9 * (73 + 144 * k) - 1) ↔ P (2 ^ h * u - 1)).trans
      (by simpa only [adaptive_odd_shift h u hu] using hlabel h (2 ^ h * u - 1))
  exact (iff_congr h₁ h₂).trans ⟨Iff.symm, Iff.symm⟩

/-- The secondary odd run sometimes ends in an ordinary merger. -/
def TriplingShallowSecondaryFree (b : ℕ) : Prop :=
  ∃ k h u : ℕ, b = 73 + 144 * k ∧ 42 + 81 * k = 2 ^ h * u ∧
    Odd u ∧ (3 ^ h * u) % 4 = 3

theorem triplingAgreement_of_shallowSecondaryFree {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (h : TriplingShallowSecondaryFree b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨k, n, u, rfl, hshape, hu, hphase⟩ := h
  apply (triplingComparison_iff_shallowSecondary hp hu.pos hshape).mpr
  rw [show (3 : ℕ) ^ n * (3 * u) = 3 * (3 ^ n * u) by ring]
  exact adaptive_free_phase hp hphase

/-- Depth-zero blocked inputs with a secondary odd run of at least 37 steps. -/
def TriplingShallowSecondaryLong (b : ℕ) : Prop :=
  ∃ k h u : ℕ, b = 73 + 144 * k ∧ 42 + 81 * k = 2 ^ (h + 37) * u ∧ Odd u

/-- The uncovered part of the depth-zero split has a short blocked secondary return. -/
theorem triplingShallowSecondary_residual {b : ℕ} (hb : b % 144 = 73)
    (hfree : ¬ TriplingShallowSecondaryFree b) (hlong : ¬ TriplingShallowSecondaryLong b) :
    ∃ k h u : ℕ, b = 73 + 144 * k ∧ 42 + 81 * k = 2 ^ h * u ∧
      Odd u ∧ h < 37 ∧ (3 ^ h * u) % 4 = 1 := by
  let k := b / 144
  have he : b = 73 + 144 * k := by
    rw [← hb]
    exact (Nat.mod_add_div b 144).symm
  obtain ⟨h, u, hshape, hu⟩ := adaptive_exists_odd_part (42 + 81 * k) (by positivity)
  have hh : h < 37 := by
    by_contra! hle
    exact hlong ⟨k, h - 37, u, he, by rw [show h - 37 + 37 = h by omega]; exact hshape, hu⟩
  have hn : (3 ^ h * u) % 4 ≠ 3 := fun hp => hfree ⟨k, h, u, he, hshape, hu, hp⟩
  have ho := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul hu :
    Odd ((3 : ℕ) ^ h * u))
  exact ⟨k, h, u, he, hshape, hu, hh, by omega⟩

/-- The depth-zero blocked class can receive the full budget under any compatible weight. -/
theorem triplingShallowReturn_weight_compatible {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) :
    TriplingRaisedWeightCompatible (fun b => if b % 16 = 9 then 1048576 * b else W b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    dsimp only
    split_ifs
    · exact (hw.1 b).trans (hw.2.1 b)
    · exact hw.1 b
  · intro b
    dsimp only
    split_ifs
    · exact le_rfl
    · exact hw.2.1 b
  · intro b hb hguard hexit
    have hnot : b % 16 ≠ 9 := by
      intro h
      rcases hguard with hmod | hmod
      · omega
      · omega
    dsimp only
    simp only [hnot, ite_false]
    exact hw.2.2 b hb hguard hexit

#print axioms triplingComparison_iff_shallowSecondary
#print axioms triplingAgreement_of_shallowSecondaryFree
#print axioms triplingShallowSecondary_residual
#print axioms triplingShallowReturn_weight_compatible

end CollatzConjecture
