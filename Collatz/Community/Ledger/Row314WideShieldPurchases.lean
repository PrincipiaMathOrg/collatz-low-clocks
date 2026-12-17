import Collatz.Community.Ledger.Row314BatchBinaryCrossedPurchases
import Collatz.Community.Ledger.Row314BatchQuarterTransport
import Collatz.Community.Ledger.Row314CrossedH1Circuits
import Collatz.Community.Ledger.Row314WideCarryTransfer
import Collatz.Community.Ledger.Row314WideShieldGeometry

namespace CollatzConjecture.Row314WideShieldPurchases

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

open Row314CrossedBinaryBook (buyer helper p Covered)
open Row314WideCarryTransfer (Risk)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchPointed (Callback Discounted weight)
open Row314CommonRank (parent Below)
open Row314BatchBinaryCrossedPurchases (index physical)
open Original54CrossedRank (Swapped)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed
open private admissible from Collatz.Community.Ledger.Row314BatchQuarterTransport
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

private noncomputable local instance : DecidablePred Discounted := fun b => Classical.propDecidable (Discounted b)

private theorem baddr (t : ℕ) : buyer t=Row314WideCarryTransfer.buyer t := by
  simp only [buyer,p,Row314WideCarryTransfer.buyer]; omega
private theorem caddr (t : ℕ) : helper t=Row314WideCarryTransfer.helper t := by
  simp only [helper,p,Row314WideCarryTransfer.helper]; omega

private theorem from_source {x : ℕ} (sh : Shield x) :
    ∀ t, buyer t=x → ¬Risk t → Shield (helper t) := by
  cases sh with
  | seed prior reason =>
    intro t eq safe
    rcases reason with direct|⟨b,price,edge⟩
    · rw [←eq,baddr] at direct
      rw [caddr]
      exact Row314CarrySixShield.direct (Row314WideShieldGeometry.direct_transfer direct)
    · rw [←eq,baddr] at edge
      rw [caddr]
      exact Row314WideCarryTransfer.carry price edge safe
  | next prior transition =>
    intro t eq _
    rw [←eq,baddr] at transition
    exact (Row314WideShieldGeometry.buyer_no_transition transition).elim

theorem shield_transfer {t} (sh : Shield (buyer t)) (safe : ¬Risk t) : Shield (helper t) :=
  from_source sh t rfl safe

private theorem live_at {b : ℕ} (phase : b%576=82) : Live b := by
  have eq : b=parent (2*(b/576)) := by unfold parent; omega
  rw [eq]; exact Row314OwnOneTwinVariableClock.own1_live (by omega)

/-- The original Buyer price inequality holds independently of the clocks. -/
theorem promoted_order {t} (sh : Shield (buyer t)) (safe : ¬Risk t) (E : ℕ → Prop) (L : ℕ) :
    Row314MiddleRaise.weight E L (helper t) < Row314MiddleRaise.weight E L (buyer t) := by
  have bp : buyer t%576=82 := by simp only [buyer,p]; omega
  have cp : helper t%576=82 := by simp only [helper,p]; omega
  exact Row314CrossedH1Circuits.ownOne_shield_weight_lt E L
    bp cp (live_at bp) (live_at cp) (shield_transfer sh safe) (by simp only [buyer,helper,p]; omega)

theorem order {t} (sh : Shield (buyer t)) (safe : ¬Risk t)
    (unmarked : ¬Discounted (buyer t)) : weight (helper t)<weight (buyer t) := by
  have old := promoted_order sh safe (fun _ => False) scale
  rw [empty_promotion] at old
  exact Row314UnmarkedPurchases.strict_at_unmarked admissible (Nat.succ_pos _)
    (fun h _ => positive (parent h)) unmarked _ old

theorem callback_order {t} (cb : Callback (index t)) (safe : ¬Risk t)
    (unmarked : ¬Discounted (buyer t)) : weight (helper t)<weight (buyer t) := by
  rcases cb with ⟨res,_⟩|mark
  · rcases res.1 with ⟨_,sh⟩|⟨five,_⟩
    · change Shield (parent (index t)) at sh
      rw [physical] at sh; exact order sh safe unmarked
    · unfold index at five; omega
  · rw [physical] at mark; exact (unmarked mark).elim

def Crossed (t : ℕ) : Prop :=
  Row314SmallerTransfers.Meets (9*buyer t-1) (helper t) ∧
  Row314SmallerTransfers.Meets (buyer t) (9*helper t-1)

theorem crossed_of_book {t} (cell : Covered t) : Crossed t := by
  obtain ⟨j,hi,lo⟩ := Row314CrossedBinaryBook.contacts cell
  exact ⟨⟨j,j+1,hi⟩,j,j+1,lo⟩

/-- Clocks found by any method can use the same price proof. -/
theorem callback_purchase {t} (cb : Callback (index t)) (hit : Crossed t) (safe : ¬Risk t)
    (unmarked : ¬Discounted (buyer t)) : Swapped weight (buyer t) := by
  obtain ⟨⟨i,j,hi⟩,k,l,lo⟩ := hit
  refine ⟨helper t,i,j,k,l,?_,?_,callback_order cb safe unmarked,hi,lo⟩ <;> simp only [helper,p] <;> omega

#print axioms shield_transfer
#print axioms promoted_order
#print axioms callback_purchase
end CollatzConjecture.Row314WideShieldPurchases
