import Collatz.Community.Ledger.TriplingClockSixOneThreeIntervalReplay
import Collatz.Community.Ledger.TriplingJoinReceiver

namespace CollatzConjecture.TriplingSevenRouteSixtyRepair
open TriplingAffinePriceBank (Prices)
open TriplingAffineRoute (Form value)
open TriplingClockSixOneThreeIntervalReplay (referenceRule replayRule prices_after_amendment)
open TriplingJoinReceiver (acceptsJoin join_sound)

def parent : Form := (65839651012,173946175488)
def upper : Form := (592556859107,1565515579392)
def lowerDonor : Form := (1173127479,3099363912)
def upperDonor : Form := (347593327,918330048)

private def word (w : String) : List ℕ := w.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

def lowerWord := word "HHOHOHHHOODDDGOOOHHOHOOHHOHHOHHOHHHHI"
def upperWord := word "OOHHHHHHHOOHOHHOOHHOOHHOHHI"

set_option maxRecDepth 16000 in
theorem walks :
    acceptsJoin replayRule lowerWord [] parent parent lowerDonor = true ∧
    acceptsJoin replayRule upperWord [] parent upper upperDonor = true := by decide +kernel

theorem agreement {U V : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Prices referenceRule U)
    (off : ∀ n, n%2304 ≠ 1702 → V n = U n) (j : ℕ)
    (budget : value parent j ≤ V (value parent j))
    (below : TriplingAgreementBelowWith V P (value parent j))
    (receive : ∀ n, 0<n → 36*n+19 ≤ V (value parent j) → (P n ↔ P 1)) :
    P (value parent j) ↔ P (9*value parent j-1) := by
  have prices := prices_after_amendment prior off
  have left := join_sound hp prices below lowerWord [] parent parent lowerDonor j budget walks.1
  have right := join_sound hp prices below upperWord [] parent upper upperDonor j budget walks.2
  have lo : 36*value lowerDonor j+19 ≤ value parent j := by unfold lowerDonor parent value; omega
  have hi : 36*value upperDonor j+19 ≤ value parent j := by unfold upperDonor parent value; omega
  have paidL := receive (value lowerDonor j) (by unfold lowerDonor value; omega) (lo.trans budget)
  have paidR := receive (value upperDonor j) (by unfold upperDonor value; omega) (hi.trans budget)
  rw [show 9*value parent j-1=value upper j by unfold parent upper value; omega]
  exact (left.trans paidL).trans (right.trans paidR).symm

#print axioms agreement
end CollatzConjecture.TriplingSevenRouteSixtyRepair
