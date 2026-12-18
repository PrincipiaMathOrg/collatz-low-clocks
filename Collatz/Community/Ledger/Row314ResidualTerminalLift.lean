import Collatz.Community.Ledger.Row314OwnTwoLift

namespace CollatzConjecture.Row314ResidualTerminalLift

open Row314CommonRank (parent Guard Below)
open Row314OwnTwoLift (OwnOne Admissible subsetWeight)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift

/-- The old predicate is evaluated at the original caller. Its surviving
height-one inputs and the terminal images of its surviving companion-five
inputs are precisely the two ways an eligible site can enter this set. -/
def Mark (remaining : ℕ → Prop) (terminal : ℕ → ℕ → Prop) (c : ℕ) : Prop :=
  OwnOne c ∧ ((∃ h, Guard h ∧ remaining h ∧ parent h = c) ∨
    (∃ h, Guard h ∧ remaining h ∧ h % 8 = 7 ∧ terminal h c))

/-- Specialize the common rank lift to a caller-dependent terminal relation.
In particular, a companion-five proof used only on Keep Support exposes only
the terminal images of those actual callers. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {remaining : ℕ → Prop} {terminal : ℕ → ℕ → Prop}
    [DecidablePred (Mark remaining terminal)]
    {L C D K : ℕ} {fee : ℕ → ℕ}
    (lp : 0 < L) (cp : 0 < C) (margin : D < K)
    (bound : ∀ c, fee c ≤ C) (positive : ∀ h, Guard h → 0 < fee (parent h))
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k))
    (oldPaid : ∀ h, Guard h → ¬ remaining h →
      Below (ThreeRow314Price.weight L fee C) P (parent h) → Q P (parent h))
    (classify : ∀ h, Guard h → remaining h → OwnOne (parent h) ∨ h % 8 = 7)
    (five : ∀ h, Guard h → remaining h → h % 8 = 7 →
      (∀ c, terminal h c → OwnOne c → c ≤ D*parent h → Q P c) → Q P (parent h)) :
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔
    ∀ h, Guard h → Mark remaining terminal (parent h) →
      Below (subsetWeight (Mark remaining terminal) L fee C K) P (parent h) →
      Q P (parent h) := by
  have admissible : Admissible (Mark remaining terminal) :=
    fun c member => ownOne_admissible c member.1
  apply Row314OwnTwoLift.subset_criterion (D:=D) inv
    (remaining:=fun h => remaining h ∨ Mark remaining terminal (parent h))
    lp cp margin bound positive admissible (fun _ mem => Or.inr mem) settled224
  · intro h guard outside
    exact oldPaid h guard (fun hit => outside (Or.inl hit))
  · intro h guard active notMarked _ buy
    rcases active with rem | marked
    · rcases classify h guard rem with one | comp
      · exact (notMarked ⟨one,Or.inl ⟨h,guard,rem,rfl⟩⟩).elim
      · exact five h guard rem comp (fun c terminalHit one size =>
          buy c ⟨one,Or.inr ⟨h,guard,rem,comp,terminalHit⟩⟩ size)
    · exact (notMarked marked).elim

#print axioms criterion
end CollatzConjecture.Row314ResidualTerminalLift
