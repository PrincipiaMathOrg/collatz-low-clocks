import Collatz.Community.Ledger.HeightOneOrdinaryBuyerMeeting
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.HeightOneAffineOriginalComparison
open HeightOneOrdinaryBuyerMeeting (HasMeeting)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev head (z : ℕ) := 4+27*z
abbrev AffineQ (P : ℕ → Prop) (z : ℕ) := P (head z) ↔ P (27*head z-7)

private theorem words (z : ℕ) :
    shortcutStep^[3] (10+72*z)=head z ∧
    shortcutStep^[3] (9*(10+72*z)-1)=27*head z-7 := by
  have low := Row314AffineWordReplay.sound 3 10 72 4 27 (by decide +kernel) z
  have high := Row314AffineWordReplay.sound 3 89 648 101 729 (by decide +kernel) z
  have a : 9*(10+72*z)-1=89+648*z := by omega
  have b : 27*head z-7=101+729*z := by dsimp [head]; omega
  refine ⟨low,?_⟩
  rw [a,b]
  exact high

private theorem invariant_three {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (b : ℕ) : P b ↔ P (shortcutStep^[3] b) :=
  (hp b).trans ((hp _).trans (hp _))

theorem buyer_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (z : ℕ) :
    (P (10+72*z) ↔ P (9*(10+72*z)-1)) ↔ AffineQ P z := by
  obtain ⟨lo,hi⟩ := words z
  have l := invariant_three hp (10+72*z)
  have u := invariant_three hp (9*(10+72*z)-1)
  rw [lo] at l
  rw [hi] at u
  exact ⟨fun h => l.symm.trans (h.trans u),fun h => l.trans (h.trans u.symm)⟩

/-- Retain every original Three Rows hypothesis, including its strict price. -/
abbrev Three (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
    AffineQ P (1+4*h)

/-- The Sparse caller and its strict Below premise remain at the original buyer. -/
abbrev Sparse : Prop :=
  ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ b : ℕ, 0<b → TriplingMersenneSupport.S b → TriplingFullHorizonResidual.Residual4 b →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b → AffineQ P (2*(b/144))

private theorem at_three (h : ℕ) : Row314CommonRank.parent h=10+72*(1+4*h) := by
  change 82+288*h=10+72*(1+4*h)
  omega

private theorem at_sparse {b : ℕ} (live : TriplingMersenneSupport.S b) : b=10+72*(2*(b/144)) := by
  have r := TriplingOneFamilySparseRequests.sparse_profile
    (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) live
  omega

theorem three_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ Three P := by
  constructor
  · intro original h g c np nc under
    apply (buyer_iff hp _).mp
    simpa only [←at_three] using original h g c np nc under
  · intro reduced h g c np nc under
    have q := (buyer_iff hp _).mpr (reduced h g c np nc under)
    simpa only [←at_three] using q

theorem sparse_iff : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔ Sparse := by
  constructor
  · intro actual P hp b pos live res under
    have q := actual P hp b pos live res under
    apply (buyer_iff hp _).mp
    change P (10+72*(2*(b/144))) ↔ P (9*(10+72*(2*(b/144)))-1)
    rw [←at_sparse live]
    exact q
  · intro reduced P hp b pos live res under
    have q := (buyer_iff hp _).mpr (reduced P hp b pos live res under)
    change P b ↔ P (9*b-1)
    rwa [←at_sparse live] at q

theorem both_iff :
    (Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4) ↔ (Three ReachesOne ∧ Sparse) := by
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  exact and_congr (three_iff inv) sparse_iff

#print axioms buyer_iff
#print axioms three_iff
#print axioms sparse_iff
#print axioms both_iff
end CollatzConjecture.HeightOneAffineOriginalComparison
