import Collatz.Community.Ledger.Residual4MergeForm

/-! The pure forward-drop form of Proposition 5 in Principia note n-266366593e. -/
namespace CollatzConjecture.Residual4PureDrop

open Function
open OriginalWalletGraph (Meet Funded)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)

private theorem funded_of_forward_drop {B x : ℕ}
    (drop : ∃ i, 0 < shortcutStep^[i] x ∧ 196609 * shortcutStep^[i] x ≤ B) :
    Funded B x := by
  obtain ⟨i, pos, small⟩ := drop
  exact ⟨shortcutStep^[i] x, pos, small, i, 0, rfl⟩

/-- Above the original cutoff, two forward drops suffice. Below it, the
corresponding obligation is an ordinary meeting. -/
theorem collatz_iff_pure_drop_on_r4 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → S B → Residual4 B →
        ((B < 196609 ∧ Meet B (9*B-1)) ∨
          ((∃ i, 0 < shortcutStep^[i] B ∧ 196609 * shortcutStep^[i] B ≤ B) ∧
            (∃ i, 0 < shortcutStep^[i] (9*B-1) ∧ 196609 * shortcutStep^[i] (9*B-1) ≤ B))) := by
  constructor
  · intro conjecture B positive _ _
    have lower := conjecture B positive
    have upper := conjecture (9*B-1) (by omega)
    by_cases small : B < 196609
    · exact Or.inl ⟨small, Residual4MergeForm.meet_of_reachesOne lower upper⟩
    · obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut B).mp lower
      obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut (9*B-1)).mp upper
      have cutoff : 196609 ≤ B := Nat.le_of_not_gt small
      exact Or.inr ⟨⟨i, by simpa only [hi, Nat.mul_one] using And.intro (by decide : 0 < (1 : ℕ)) cutoff⟩,
        ⟨j, by simpa only [hj, Nat.mul_one] using And.intro (by decide : 0 < (1 : ℕ)) cutoff⟩⟩
  · intro drops
    apply Residual4MergeForm.collatz_iff_meet_or_funded_on_r4.mpr
    intro B positive sparse residual
    rcases drops B positive sparse residual with ⟨_, meeting⟩ | ⟨lower, upper⟩
    · exact Or.inl meeting
    · exact Or.inr ⟨funded_of_forward_drop lower, funded_of_forward_drop upper⟩

#print axioms collatz_iff_pure_drop_on_r4

end CollatzConjecture.Residual4PureDrop
