import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314OriginalWallet

namespace CollatzConjecture.Row314AnchorAsymmetry
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (Live Source Purchased rank)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- At the retained original budget, cheaper original requests are all
    authorized by the unchanged induction hypothesis. -/
theorem anchor_iff_reaches {b x : ℕ} (live : Live b) (same : previous b = old b)
    (below : Below rank ReachesOne b) : Path old (old b) x 1 ↔ ReachesOne x := by
  have reachOne : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
  have ready : ∀ c, 0 < c → c % 9 = 1 → old c < old b → Q ReachesOne c := by
    intro c cp cu charge
    have earlier : previous c < previous b := by
      rw [same]
      exact (Row314PrepaidRank.le_old old c).trans_lt charge
    exact below c cp cu ((Row314BudgetRankFusion.edge (not_not_intro live)).mpr (.inl earlier))
  constructor
  · intro path
    exact (Row314FundedBasin.label invariant ready path).mpr reachOne
  · intro reached
    obtain ⟨j,hit⟩ := (reachesOne_iff_shortcut x).mp reached
    exact Row314FundedBasin.of_meets ⟨j,0,hit⟩

/-- The two ordinary labels disagree exactly when precisely one arm reaches
    the anchor in the original funded graph, at a retained live caller. -/
theorem anchor_disagreement {b : ℕ} (live : Live b) (below : Below rank ReachesOne b)
    (bad : ¬Q ReachesOne b) : previous b = old b ∧
      ((Path old (old b) b 1 ∧ ¬Path old (old b) (9*b-1) 1) ∨
       (¬Path old (old b) b 1 ∧ Path old (old b) (9*b-1) 1)) := by
  classical
  have same := Row314OriginalWallet.failed_retains invariant below bad
  have lo := anchor_iff_reaches (x:=b) live same below
  have hi := anchor_iff_reaches (x:=9*b-1) live same below
  refine ⟨same,?_⟩
  by_cases left : Path old (old b) b 1 <;> by_cases right : Path old (old b) (9*b-1) 1
  · exact (bad ⟨fun _ => hi.mp right,fun _ => lo.mp left⟩).elim
  · exact Or.inl ⟨left,right⟩
  · exact Or.inr ⟨left,right⟩
  · exact (bad ⟨fun reaches => (left (lo.mpr reaches)).elim,
      fun reaches => (right (hi.mpr reaches)).elim⟩).elim

/-- It suffices to rule out asymmetric membership of the component of 1,
    under the original source, induction and external predicates. -/
def Balanced : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    Below rank ReachesOne (parent h) → previous (parent h) = old (parent h) →
    (Path old (old (parent h)) (parent h) 1 ↔
      Path old (old (parent h)) (9*parent h-1) 1)

theorem open_steps_iff_balanced : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Balanced := by
  constructor
  · intro done h src _ _ below same
    have live : Live (parent h) := ⟨h,rfl,src⟩
    have all := collatz_of_open_steps done.1 done.2
    have pos : 0 < parent h := by unfold parent; omega
    have upper : 0 < 9*parent h-1 := by omega
    exact ⟨fun _ => (anchor_iff_reaches live same below).mpr (all _ upper),
      fun _ => (anchor_iff_reaches live same below).mpr (all _ pos)⟩
  · intro balanced
    apply Row314Ray40ThreeGates.open_steps_iff.mpr
    intro h src miss three below
    by_contra bad
    have live : Live (parent h) := ⟨h,rfl,src⟩
    have same := Row314OriginalWallet.failed_retains invariant below bad
    have lo := anchor_iff_reaches (x:=parent h) live same below
    have hi := anchor_iff_reaches (x:=9*parent h-1) live same below
    exact bad (lo.symm.trans ((balanced h src miss three below same).trans hi))

#print axioms anchor_iff_reaches
#print axioms anchor_disagreement
#print axioms open_steps_iff_balanced
end CollatzConjecture.Row314AnchorAsymmetry
