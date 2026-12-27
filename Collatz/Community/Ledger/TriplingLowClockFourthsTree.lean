import Collatz.Community.Ledger.TriplingLowClockFourthsPatches

/-! The original 31-class tree, with both depth-four profiles of clock two
added to the charge. All gates in the complete tree are checked against all
33 classes. The induction and the 38-to-152 argument are Sven's. -/
namespace CollatzConjecture.TriplingLowClockFourthsTree
open TriplingLowClockListRank (NCover nSafe)
open private repaired from Collatz.Community.Ledger.TriplingLowClockEighthTree
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev banned : TriplingLowClockListRank.Classes :=
  (1152,208)::(1152,496)::TriplingLowClockFifthsTree.banned
abbrev Free := TriplingLowClockListRank.Free banned
abbrev rank := TriplingLowClockListRank.rank banned

theorem free_iff {n : ℕ} : Free n ↔
    TriplingLowClockFifthsTree.Free n ∧ n%1152≠208 ∧ n%1152≠496 := by
  change (∀ c ∈ (1152,208)::(1152,496)::TriplingLowClockFifthsTree.banned,n%c.1≠c.2) ↔ _
  simp [TriplingLowClockFifthsTree.Free,TriplingLowClockListRank.Free,and_comm,and_left_comm,and_assoc]

private abbrev Checked (c : NCover) (a s : ℕ) := nSafe banned 38 38 (refresh (TriplingLowClockFifthsTree.refresh (repaired c a s) a s) a s) a s=true

private theorem pair {x y : NCover} {a s : ℕ} (l : Checked x a (2*s))
    (r : Checked y (a+s) (2*s)) : Checked (.two x y) a s := Bool.and_eq_true_iff.mpr ⟨l,r⟩

private theorem triple {x y z : NCover} {a s : ℕ} (l : Checked x a (3*s))
    (m : Checked y (a+s) (3*s)) (r : Checked z (a+2*s) (3*s)) : Checked (.three x y z) a s :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,m⟩,r⟩

private theorem h2 : Checked TriplingLowClockNinthTree.c2 2 2 := by decide +kernel
private theorem h6 : Checked TriplingLowClockNinthTree.c6 3 16 := by decide +kernel
private theorem h8 : Checked TriplingLowClockNinthTree.c8 11 48 := by decide +kernel
private theorem h10 : Checked TriplingLowClockNinthTree.c10 27 144 := by decide +kernel
private theorem h22 : Checked TriplingLowClockNinthTree.c22 75 144 := by decide +kernel
private theorem h31 : Checked TriplingLowClockNinthTree.c31 123 144 := by decide +kernel
private theorem h9 : Checked TriplingLowClockNinthTree.c9 27 48 := triple h10 h22 h31
private theorem h46 : Checked TriplingLowClockNinthTree.c46 43 48 := by decide +kernel
private theorem h7 : Checked TriplingLowClockNinthTree.c7 11 16 := triple h8 h9 h46
private theorem h5 : Checked TriplingLowClockNinthTree.c5 3 8 := pair h6 h7
private theorem h59 : Checked TriplingLowClockNinthTree.c59 7 16 := by decide +kernel
private theorem h85 : Checked TriplingLowClockNinthTree.c85 15 288 := by decide +kernel
private theorem h98 : Checked TriplingLowClockNinthTree.c98 159 864 := by decide +kernel
private theorem h104 : Checked TriplingLowClockNinthTree.c104 447 864 := by decide +kernel
private theorem h146 : Checked TriplingLowClockNinthTree.c146 735 864 := by decide +kernel
private theorem h97 : Checked TriplingLowClockNinthTree.c97 159 288 := triple h98 h104 h146
private theorem h84 : Checked TriplingLowClockNinthTree.c84 15 144 := pair h85 h97
private theorem h205 : Checked TriplingLowClockNinthTree.c205 63 432 := by decide +kernel
private theorem h217 : Checked TriplingLowClockNinthTree.c217 207 432 := by decide +kernel
private theorem h231 : Checked TriplingLowClockNinthTree.c231 351 864 := by decide +kernel
private theorem h257 : Checked TriplingLowClockNinthTree.c257 783 864 := by decide +kernel
private theorem h230 : Checked TriplingLowClockNinthTree.c230 351 432 := pair h231 h257
private theorem h204 : Checked TriplingLowClockNinthTree.c204 63 144 := triple h205 h217 h230
private theorem h261 : Checked TriplingLowClockNinthTree.c261 111 144 := by decide +kernel
private theorem h83 : Checked TriplingLowClockNinthTree.c83 15 48 := triple h84 h204 h261
private theorem h280 : Checked TriplingLowClockNinthTree.c280 31 144 := by decide +kernel
private theorem h283 : Checked TriplingLowClockNinthTree.c283 79 1296 := by decide +kernel
private theorem h311 : Checked TriplingLowClockNinthTree.c311 511 1296 := by decide +kernel
private theorem h312 : Checked TriplingLowClockNinthTree.c312 943 1296 := by decide +kernel
private theorem h282 : Checked TriplingLowClockNinthTree.c282 79 432 := triple h283 h311 h312
private theorem h319 : Checked TriplingLowClockNinthTree.c319 223 432 := by decide +kernel
private theorem h346 : Checked TriplingLowClockNinthTree.c346 367 1296 := by decide +kernel
private theorem h358 : Checked TriplingLowClockNinthTree.c358 799 1296 := by decide +kernel
private theorem h385 : Checked TriplingLowClockNinthTree.c385 1231 2592 := by decide +kernel
private theorem h394 : Checked TriplingLowClockNinthTree.c394 2527 5184 := by decide +kernel
private theorem h403 : Checked TriplingLowClockNinthTree.c403 5119 5184 := by decide +kernel
private theorem h393 : Checked TriplingLowClockNinthTree.c393 2527 2592 := pair h394 h403
private theorem h384 : Checked TriplingLowClockNinthTree.c384 1231 1296 := pair h385 h393
private theorem h345 : Checked TriplingLowClockNinthTree.c345 367 432 := triple h346 h358 h384
private theorem h281 : Checked TriplingLowClockNinthTree.c281 79 144 := triple h282 h319 h345
private theorem h446 : Checked TriplingLowClockNinthTree.c446 127 144 := by decide +kernel
private theorem h279 : Checked TriplingLowClockNinthTree.c279 31 48 := triple h280 h281 h446
private theorem h460 : Checked TriplingLowClockNinthTree.c460 47 48 := by decide +kernel
private theorem h82 : Checked TriplingLowClockNinthTree.c82 15 16 := triple h83 h279 h460
private theorem h58 : Checked TriplingLowClockNinthTree.c58 7 8 := pair h59 h82
private theorem h4 : Checked TriplingLowClockNinthTree.c4 3 4 := pair h5 h58
private theorem h461 : Checked TriplingLowClockNinthTree.c461 5 4 := by decide +kernel
private theorem h3 : Checked TriplingLowClockNinthTree.c3 3 2 := pair h4 h461
private theorem h1 : Checked TriplingLowClockNinthTree.c1 2 1 := pair h2 h3

def cover : NCover := refresh TriplingLowClockFifthsTree.cover 2 1

theorem certificate : nSafe banned 38 38 cover 2 1=true := h1

theorem interval {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (price : TriplingLowClockListRank.Prices banned V) {B n : ℕ}
    (below : TriplingAgreementBelowWith V P B) (pos : 0<n) (fee : 38*n<V B) : P n↔P 1 :=
  TriplingLowClockListRank.interval_of certificate hp price below pos fee

theorem collatz
    (callback : ∀ b, 0<b → b%9=1 → Free b →
      TriplingAgreementBelowWith rank ReachesOne b → (ReachesOne b↔ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n :=
  TriplingLowClockListRank.collatz_of certificate callback n pos

#print axioms free_iff
#print axioms certificate
#print axioms interval
#print axioms collatz
end CollatzConjecture.TriplingLowClockFourthsTree
