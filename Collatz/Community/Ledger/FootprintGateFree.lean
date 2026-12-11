import Collatz.Community.Ledger.CollatzArbitraryDepthFootprint
import Collatz.Community.Ledger.CollatzFootprintTowerUnified
import Collatz.Community.Ledger.SingleHeightGateFreeCells

/-!
Apply the landed height-three gate-free cells at every depth of deusalter's donor footprint
(Principia part `lean-b848723210ef`), preserving the rank `weight D L`.
-/

namespace CollatzConjecture.FootprintGateFree

open CollatzArbitraryDepthFootprint (FootRemaining InFootH3 inFootH3_mod weight)
open CollatzFootprintTowerUnified (FootOffTowers InAnchorTowerD)
open SingleHeightGateFreeCells (gateFree q_of_gateFree)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem q_of_inFoot_gateFree {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D b : ℕ} (hb : InFootH3 D b) (hfree : gateFree (b / 576) = true) : Q P b := by
  have hmod := inFootH3_mod D b hb
  have hrepr : 244 + 576 * (b / 576) = b := by
    simpa only [hmod] using Nat.mod_add_div b 576
  exact hrepr ▸ q_of_gateFree inv hfree

/-- Any extra guard on the footprint may be kept when adding the gate-free filter. -/
theorem guarded_iff_off_gateFree {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (D L : ℕ) (guard : ℕ → Prop) :
    (∀ b, InFootH3 D b → guard b → TriplingAgreementBelowWith (weight D L) P b → Q P b) ↔
    (∀ b, InFootH3 D b → guard b → gateFree (b / 576) = false →
      TriplingAgreementBelowWith (weight D L) P b → Q P b) := by
  constructor
  · exact fun all b hb hguard _ => all b hb hguard
  · intro off b hb hguard below
    cases h : gateFree (b / 576) with
    | false => exact off b hb hguard h below
    | true => exact q_of_inFoot_gateFree inv hb h

def FootRemainingOffGateFree (D L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ b, InFootH3 D b → gateFree (b / 576) = false →
    TriplingAgreementBelowWith (weight D L) P b → Q P b

theorem open_steps_iff_off_gateFree (D : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootRemainingOffGateFree D L ReachesOne := by
  refine (CollatzArbitraryDepthFootprint.open_steps_iff_foot D big).trans ?_
  simpa only [FootRemaining, FootRemainingOffGateFree, true_implies] using
    guarded_iff_off_gateFree invariant D L (fun _ => True)

def FootOffTowersAndGateFree (D L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, InFootH3 D (244 + 576 * t) → ¬ InAnchorTowerD D L t → gateFree t = false →
    TriplingAgreementBelowWith (weight D L) P (244 + 576 * t) → Q P (244 + 576 * t)

theorem footOffTowers_iff_gateFree {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (D L : ℕ) : FootOffTowers D L P ↔ FootOffTowersAndGateFree D L P := by
  constructor
  · exact fun all t hfoot htower _ => all t hfoot htower
  · intro off t hfoot htower below
    cases h : gateFree t with
    | false => exact off t hfoot htower h below
    | true => exact q_of_gateFree inv h

/-- The residual callback at the same rank, after the tower and gate-free cuts. -/
theorem open_steps_iff_off_towers_and_gateFree (D : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootOffTowersAndGateFree D L ReachesOne :=
  (CollatzFootprintTowerUnified.open_steps_iff_foot_off_towers D big).trans
    (footOffTowers_iff_gateFree invariant D L)

#print axioms q_of_inFoot_gateFree
#print axioms open_steps_iff_off_gateFree
#print axioms open_steps_iff_off_towers_and_gateFree

end CollatzConjecture.FootprintGateFree
