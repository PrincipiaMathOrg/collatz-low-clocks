import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.WalletSourceGraph
open Row314CommonRank (parent Below)
open ThreeLowPairRank (Q)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314CertifiedBudgetRank (Supports)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private purchases remaining_iff from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem base {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Row314CrossedFloorBatchCriterion.Remaining P :=
  (Row314CostedPointed.criterion inv tariff positive (purchases inv)).trans (remaining_iff inv)

private theorem floorray16 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Row314BatchFloorRay16.Remaining P :=by
  rw [base inv]
  constructor
  · exact fun old h g cb np ns _ below => old h g cb np ns below
  intro rest h g cb np ns below
  by_cases hit : Row314BatchFloorRay16.Cut (parent h)
  · exact Row314BatchFloorRay16.successor_pay inv hit below
  exact rest h g cb np ns hit below

private theorem floorallscales {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Row314BatchFloorAllScales.Remaining P :=by
  rw [floorray16 inv]
  constructor
  · exact fun old h g cb np ns prev _ below => old h g cb np ns prev below
  intro rest h g cb np ns prev below
  by_cases hit : (parent h)%576=82 ∧ Row314BatchFloorAllScales.Covered (parent h) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ parent h%m=r
  · obtain ⟨one,paid,m,r,reg,addr⟩ := hit
    exact Row314BatchFloorAllScales.pay inv reg addr one paid below
  exact rest h g cb np ns prev hit below

private theorem mixedprice {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Row314BatchMixedPrice.Remaining P :=by
  rw [floorallscales inv]
  constructor
  · exact fun old h g cb np ns prev scale _ below => old h g cb np ns prev scale below
  intro rest h g cb np ns prev scale below
  by_cases hit : (parent h)%576=82 ∧ Row314BatchMixedPrice.Covered (parent h)
  · exact Row314BatchMixedPrice.pay inv hit.1 hit.2 below
  exact rest h g cb np ns prev scale hit below

/-- All canonical remaining callbacks are sufficient for every invariant labelling. -/
theorem agreement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Row314ResidualBuyerRank.Remaining P :=
  (mixedprice inv)
    |>.trans (Row314BatchJointFrontier.remaining_iff inv)
    |>.trans (Row314PrimitiveJointFrontier.remaining_iff inv)
    |>.trans (Row314FloorSourceJointFrontier.remaining_iff inv)
    |>.trans (Row314FloorSquareFrontier.remaining_iff inv)
    |>.trans (Row314PrepaidFrontier.remaining_iff inv)
    |>.trans (Row314ExternalFrontier.remaining_iff inv)
    |>.trans (Row314ResidualBuyerRank.remaining_iff inv)
theorem constant {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : Row314ResidualBuyerRank.Remaining P) {n : ℕ} (np : 0<n) : P n ↔ P 1 :=
  EvenCoverCert.invariant_of_low0 inv (fun k => (agreement inv).mpr h (10+288*k) (by omega) (by omega)) n np

def Essential (h : ℕ) : Prop :=
  Source h ∧ ¬Purchased (parent h) ∧ ¬Supports rank (parent h) (rank (parent h))

/-- A nonconstant orbit colouring changes across a genuinely essential source.
All cheaper comparisons already agree for this same colouring. -/
theorem separates {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (np : 0<n) (diff : ¬(P n ↔ P 1)) :
    ∃ h, Essential h ∧ Below rank P (parent h) ∧ ¬Q P (parent h) :=by
  classical
  by_contra none
  apply diff
  apply constant inv _ np
  intro h src npur below
  by_contra bad
  have nonsupport : ¬Supports rank (parent h) (rank (parent h)) :=
    fun sup=>bad (sup P inv below)
  exact none ⟨h,⟨src,npur,nonsupport⟩,below,bad⟩

/-- A finite undirected path using physical shortcut steps and genuine
essential source comparisons (no other donor edges). -/
inductive Walk : ℕ → ℕ → Prop
  | refl (n : ℕ) : Walk n n
  | step (n : ℕ) : Walk n (shortcutStep n)
  | source (h : ℕ) (edge : Essential h) : Walk (parent h) (9*parent h-1)
  | symm {a b : ℕ} : Walk a b → Walk b a
  | trans {a b c : ℕ} : Walk a b → Walk b c → Walk a c

theorem connected (n : ℕ) (np : 0<n) : Walk 1 n :=by
  have inv (x : ℕ) : Walk 1 x ↔ Walk 1 (shortcutStep x) :=
    ⟨fun path=>.trans path (.step x),fun path=>.trans path (.symm (.step x))⟩
  by_contra off
  obtain ⟨h,eh,_,bad⟩ := separates inv np (fun eq=>off (eq.mpr (.refl 1)))
  exact bad ⟨fun path=>.trans path (.source h eh),fun path=>.trans path (.symm (.source h eh))⟩

theorem nontermination_boundary {n : ℕ} (np : 0<n) (bad : ¬ReachesOne n) :
    ∃ h, Essential h ∧ Below rank ReachesOne (parent h) ∧
      ¬(ReachesOne (parent h) ↔ ReachesOne (9*parent h-1)) :=by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
    (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
  exact separates inv np (fun eq=>bad (eq.mpr ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)))

#print axioms agreement
#print axioms constant
#print axioms separates
#print axioms connected
#print axioms nontermination_boundary
end CollatzConjecture.WalletSourceGraph
