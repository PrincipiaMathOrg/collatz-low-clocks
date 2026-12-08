import Collatz.Community.Ledger.TriplingLongEvenReset

namespace CollatzConjecture.TriplingLowerFirstCommonPlusFive
open private light from Collatz.Community.Ledger.TriplingLongEvenReset

private theorem prices (j : ℕ) :
    3*38*3^(7+j)+8<8*2^(15+2*j) ∧
    3*(19+8192*3^(4+j))+8<8*2^(18+2*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 7+(j+1)=7+j+1 by omega,show 4+(j+1)=4+j+1 by omega,
        show 15+2*(j+1)=(15+2*j)+2 by omega,
        show 18+2*(j+1)=(18+2*j)+2 by omega]
    simp only [pow_succ,show (2:ℕ)^2=4 by decide,pow_add _ _ 2] at *
    omega

/-- A single positive return at the original rank pays every height at least
seventeen, and also height fifteen. -/
theorem odd_tail {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {B n h u : ℕ} (room : 8*n<3*B)
    (fac : n+1=2^h*u) (ou : Odd u) (threshold : h=15 ∨ 17≤h)
    (below : TriplingAgreementBelowWith W P B) : P (3*n+5)↔P 1 := by
  have start : P (3*n+5)↔P (1+2^(h+1)*u) := by
    have oddStep : shortcutStep (2*n+3)=3*n+5 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
      omega
    have eqn : 2*n+3=1+2^(h+1)*u := by rw [pow_succ];linarith only [fac]
    have first:=hp (2*n+3)
    rw [oddStep] at first
    exact first.symm.trans (congrArg P eqn).to_iff
  have rank: B≤W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have scale (a : ℕ) (fee : 3*a+8<8*2^h) : a*u<B := by
    have scaled := Nat.mul_lt_mul_of_pos_right fee ou.pos
    nlinarith only [scaled,fac,room,ou.pos]
  by_cases odd : h%2=1
  · let j:=(h-15)/2
    have clock : h=15+2*j := by dsimp [j];omega
    have price : 38*(3^(7+j)*u)<B := by
      rw [←Nat.mul_assoc];apply scale;rw [clock];simpa only [Nat.mul_assoc] using (prices j).1
    have move:=triplingRationalBridgePhase hp (n:=h+1) (E:=0) (i:=7+j) ou (by omega)
    simp only [pow_zero,one_mul,show (h+1)%2=0 by omega,triplingMixedPhaseLabel,ite_true] at move
    exact start.trans (move.trans (TriplingInitialInterval38.initial_interval hp hw below
      (Nat.mul_pos (by positivity) ou.pos) (price.trans_le rank)))
  · let j:=(h-18)/2
    have clock : h=18+2*j := by dsimp [j];omega
    have maxfee := scale (19+8192*3^(4+j)) (by rw [clock];exact (prices j).2)
    have raw:19+8192*(3^(4+j)*u)<B := by nlinarith only [maxfee,ou.pos]
    have move:=triplingRationalBridgePhase hp (n:=h+1) (E:=0) (i:=8+j) ou (by omega)
    simp only [pow_zero,one_mul,show (h+1)%2=1 by omega,triplingMixedPhaseLabel,one_ne_zero,ite_false] at move
    have edge := triplingPositive_nineteenShortBridge hp (m:=4+j) (v:=u) (by omega) ou
      ((light hw (4+j) u (by omega)).trans_lt (raw.trans_le rank)) below
    rw [show 4+j+4=8+j by omega,show 4+j+6=8+j+2 by omega] at edge
    have price : 38*(3^(8+j)*u)<B := by
      rw [show 3^(8+j)=81*3^(4+j) by rw [show 8+j=4+(4+j) by omega,pow_add];rfl]
      linarith only [raw,Nat.zero_le (3^(4+j)*u)]
    exact start.trans (move.trans (edge.symm.trans (TriplingInitialInterval38.initial_interval hp hw below
        (Nat.mul_pos (by positivity) ou.pos) (price.trans_le rank))))

#print axioms odd_tail
end CollatzConjecture.TriplingLowerFirstCommonPlusFive
