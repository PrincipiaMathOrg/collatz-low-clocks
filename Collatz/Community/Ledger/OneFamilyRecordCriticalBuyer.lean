import Collatz.Community.Ledger.OneFamilySparseSecondRate
import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.OneFamilyRecordCriticalBuyer

open TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open OriginalSparseSourceWallet (SourceWallet label_of_sourceWallet sourceWallet_of_fee)
open OneFamilySparseSecondRate (topA topB second_rate)

def lowerRep (n : ℕ) := 7 + 72*n
def lowerPrice (n : ℕ) := 1514602 + 14155776*n
def buyer (t : ℕ) := 18496801938538 + 29686813949952*t
def upperRep (t : ℕ) := 80462660 + 129140163*t

/-- On the two record rows the last possible source is at least one unit
below the candidate, by the source residue modulo nine. -/
private theorem record_cost {m c n : ℕ} (bound : m ≤ lowerRep n)
    (trit : m%9 = 1) (cost : c = 196608*m+212362) : c < lowerPrice n := by
  have phase : lowerRep n % 9 = 7 := by unfold lowerRep; omega
  have ne : m ≠ lowerRep n := fun h => by omega
  unfold lowerRep lowerPrice at *
  omega

/-- Every original registration at a positive source through lowerRep n has
physical parent strictly below this price. -/
theorem wallet (n : ℕ) : SourceWallet (lowerPrice n) (lowerRep n) := by
  intro m _ bound unpaid
  obtain ⟨r,mem,t,issued,price,_⟩ := unpaid
  by_cases a : r = topA
  · subst r
    have trit : m%9 = 1 := by rw [← issued]; dsimp [source,topA]; omega
    have cost : parent topA t = 196608*m+212362 := by
      rw [← issued]; dsimp [parent,source,topA]; omega
    exact (not_lt_of_ge price) (record_cost bound trit cost)
  by_cases a : r = topB
  · subst r
    have trit : m%9 = 1 := by rw [← issued]; dsimp [source,topB]; omega
    have cost : parent topB t = 196608*m+212362 := by
      rw [← issued]; dsimp [parent,source,topB]; omega
    exact (not_lt_of_ge price) (record_cost bound trit cost)
  · have rate := second_rate mem ‹r ≠ topA› a t
    rw [issued] at rate
    unfold lowerPrice lowerRep at *
    omega

private theorem label_iter {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ i x : ℕ, P x ↔ P (shortcutStep^[i] x)
  | 0, _ => Iff.rfl
  | i+1, x => (inv x).trans (label_iter inv i (shortcutStep x))

/-- The 19/3 meeting roots the physical lower arm at every live lowerPrice. -/
theorem lower {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (hit : S (lowerPrice n)) (below : TriplingAgreementBelowWith V P (lowerPrice n)) :
    P (lowerPrice n) ↔ P 1 := by
  have left := label_iter inv 19 (lowerPrice n)
  have right := label_iter inv 3 (lowerRep n)
  rw [show shortcutStep^[19] (lowerPrice n) = 26+243*n from
    Row314AffineWordReplay.sound 19 1514602 14155776 26 243 (by decide) n] at left
  rw [show shortcutStep^[3] (lowerRep n) = 26+243*n from
    Row314AffineWordReplay.sound 3 7 72 26 243 (by decide) n] at right
  exact (left.trans right.symm).trans
    (label_of_sourceWallet inv hit below (by unfold lowerRep; omega) (wallet n))

/-- Both physical arms are funded at the original Sparse price. -/
theorem supported {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (hit : S (buyer t)) (below : TriplingAgreementBelowWith V P (buyer t)) :
    Q P (buyer t) := by
  let n := 1306661+2097152*t
  have same : lowerPrice n = buyer t := by dsimp [n,lowerPrice,buyer]; omega
  have low : P (buyer t) ↔ P 1 := by
    rw [← same] at hit below ⊢
    exact lower inv n hit below
  have startUpper : 9*buyer t-1 = 166471217446841+267181325549568*t := by
    unfold buyer; omega
  have path := Row314AffineWordReplay.sound 40 166471217446841 267181325549568
    80462660 129140163 (by decide) t
  have high := label_iter inv 40 (9*buyer t-1)
  rw [startUpper, path] at high
  have price : 196609*upperRep t ≤ buyer t := by unfold upperRep buyer; omega
  have root := label_of_sourceWallet inv hit below (show 0 < upperRep t by unfold upperRep; omega)
    (sourceWallet_of_fee price)
  rw [← startUpper] at high
  exact low.trans (high.trans root).symm

/-- Original pointwise callback at every natural lift. -/
theorem original (t : ℕ) : OriginalSparseFirstFailure.Callback (buyer t) := by
  intro P inv below
  cases h : sparse Nat.size TriplingMersenneSupport.paperRequests (buyer t) with
  | true => exact supported inv t h below
  | false =>
    exact TriplingOneFamilySparseRequests.outside OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv (by unfold buyer; omega) h below

#print axioms wallet
#print axioms lower
#print axioms supported
#print axioms original

end CollatzConjecture.OneFamilyRecordCriticalBuyer
