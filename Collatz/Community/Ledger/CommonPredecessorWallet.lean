import Collatz.Community.Ledger.CommonPositivePredecessors
import Collatz.Community.Ledger.ExactEvenGatePrice
import Collatz.Community.Ledger.ScaledOuterWallet

namespace CollatzConjecture.CommonPredecessorWallet
open Function EvenCoverActualParent TriplingNineStackedThree ExactEvenGatePrice
abbrev endpointPrice := rate*196609

private theorem orbit {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (i x : ℕ) :
    P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {B k v : ℕ}
    (below : TriplingAgreementBelowWith W P B) (eq : 32*B=3^(k+1)*v+5)
    (large : 1<2^k*v) (cash : endpointPrice*(2^(k+2)*v-1)≤W B) : P B ↔ P (9*B-1) := by
  have pv : 0<v := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at large;omega
  have scale : 2^(k+2)*v=4*(2^k*v) := by rw [pow_add];ring
  obtain ⟨lo,hi⟩:=CommonPositivePredecessors.returns eq pv
  have bought (x : ℕ) (pos : 0<x) (bound : x≤2^(k+2)*v-1) : P x ↔ P 1 := by
    apply wallet inv below pos
    intro j inside
    rw [ExactEvenGatePrice.price j]
    calc
      rate*(10+288*j)<rate*(196609*x) := Nat.mul_lt_mul_of_pos_left inside (by decide +kernel)
      _ = endpointPrice*x := by unfold endpointPrice;ring
      _ ≤ _ := (Nat.mul_le_mul_left endpointPrice bound).trans cash
  have left:=bought (2^k*v-1) (by omega) (by omega)
  have right:=bought (2^(k+2)*v-1) (by omega) le_rfl
  have ol:=orbit inv (k+5) (2^k*v-1)
  have oh:=orbit inv (k+2+5) (2^(k+2)*v-1)
  rw [lo] at ol
  rw [hi] at oh
  exact (ol.symm.trans left).trans (oh.symm.trans right).symm

/-- This single ternary class buys both actual arms on every bottom row
from the unchanged W, without a recursive comparison at the source. -/
theorem bottom {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {B : ℕ}
    (bot : Bottom B) (below : TriplingAgreementBelowWith W P B)
    (hit : 3^171 ∣ 32*B-5) : P B ↔ P (9*B-1) := by
  have pos : 0<B := by rcases bot with h|h|h <;> omega
  obtain ⟨v,hv⟩:=hit
  have eq : 32*B=3^(170+1)*v+5 := by
    calc 32*B=(32*B-5)+5 := (Nat.sub_add_cancel (by omega)).symm
         _ = _ := by rw [hv]
  have pv : 0<v := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at eq
    omega
  have high : 1<(2:ℕ)^170*v := (by decide +kernel : 1<(2:ℕ)^170).trans_le
    (Nat.le_mul_of_pos_right _ pv)
  apply pay inv below eq high
  have num : 32*(endpointPrice*2^172)≤60831*3^171 := by decide +kernel
  have part : 3^171*v ≤ 32*B := by rw [eq];apply Nat.le_add_right
  have both : 32*(endpointPrice*(2^172*v)) ≤ 32*(60831*B) := by
    calc
      _ = (32*(endpointPrice*2^172))*v := by simp only [Nat.mul_assoc]
      _ ≤ (60831*3^171)*v := Nat.mul_le_mul_right v num
      _ = 60831*(3^171*v) := Nat.mul_assoc ..
      _ ≤ 60831*(32*B) := Nat.mul_le_mul_left _ part
      _ = _ := by ring
  exact ((Nat.mul_le_mul_left endpointPrice (Nat.sub_le _ 1)).trans
    (Nat.le_of_mul_le_mul_left both (by decide : 0<(32:ℕ)))).trans (ScaledOuterWallet.floor bot)

def hit (B : ℕ) : Bool := decide (3^171 ∣ 32*B-5)

theorem sound {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {B : ℕ}
    (bot : Bottom B) (below : TriplingAgreementBelowWith W P B) (yes : hit B=true) :
    P B ↔ P (9*B-1) := bottom inv bot below (of_decide_eq_true yes)

#print axioms pay
#print axioms bottom
#print axioms sound
end CollatzConjecture.CommonPredecessorWallet
