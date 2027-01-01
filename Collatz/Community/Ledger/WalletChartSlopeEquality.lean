import Collatz.Community.Ledger.WalletChartAllMembers
namespace CollatzConjecture.WalletChartSlopeEquality
open WalletChartNaturalPorts (slope owner intercept)
open WalletChartNaturalPrice (W D Match start)
open WalletChartSurplus (Strict factor)
open WalletCriticalSampleCheck (Row axis A S)
open WalletPositiveFareFloor (Path)
open WalletLadderWords (C)

def power : Row→Bool→ℕ
  | .r29,false=>25 | .r29,true=>19 | .r40,false=>22 | .r40,true=>23
  | .k24,false=>26 | .k24,true=>33
theorem slope_pow (z b):slope z b=3^(power z b):=by cases z <;> cases b <;> decide

theorem narrow {z side arm R j h u g} (p:Path j h ((start arm u:ℤ)+1) ((owner z side R:ℤ)+1))
    (no:W*axis z R≤2^g*C u):W*S z*factor arm*3^h<2*(2^g*D*slope z side*2^j):=by
  have nr:factor arm*C u<D*(start arm u+1):=by
    cases arm <;> unfold factor C D start <;> simp <;> omega
  have aff:3^h*(start arm u+1)≤2^j*(owner z side R+1):=by exact_mod_cast WalletPositiveFareFloor.numer p
  have localcap:S z*(owner z side R+1)≤2*slope z side*axis z R:=by
    have init:S z*(intercept z side+1)≤2*slope z side*A z:=by cases z <;> cases side <;> decide
    have extra:=Nat.le_add_right (S z*slope z side*R) (S z*slope z side*R)
    unfold owner axis
    linear_combination init+extra
  have paid:(W*S z*factor arm*3^h)*axis z R<2*(2^g*D*slope z side*2^j)*axis z R:=by
    calc
      _=(S z*3^h*factor arm)*(W*axis z R):=by ring
      _≤(S z*3^h*factor arm)*(2^g*C u):=Nat.mul_le_mul_left _ no
      _=(2^g*S z*3^h)*(factor arm*C u):=by ring
      _<(2^g*S z*3^h)*(D*(start arm u+1)):=by
        apply Nat.mul_lt_mul_of_pos_left nr
        have sp:0<S z:=by cases z <;> decide
        positivity
      _=(2^g*S z*D)*(3^h*(start arm u+1)):=by ring
      _≤(2^g*S z*D)*(2^j*(owner z side R+1)):=Nat.mul_le_mul_left _ aff
      _=(2^g*D*2^j)*(S z*(owner z side R+1)):=by ring
      _≤(2^g*D*2^j)*(2*slope z side*axis z R):=Nat.mul_le_mul_left _ localcap
      _=_:=by ring
  exact Nat.lt_of_mul_lt_mul_right paid

theorem cross {P Q X Y F G:ℕ} (l:P*X<Q*F) (la:Q*F<2*(P*X))
    (h:P*Y<Q*G) (ha:Q*G<2*(P*Y)):
    X*G<2*(Y*F) ∧ Y*F<2*(X*G):=by
  constructor
  · have lc:=Nat.mul_lt_mul_of_pos_right l (show 0<Q*G by omega)
    have hc:=Nat.mul_lt_mul_of_pos_left ha (show 0<Q*F by omega)
    have result:(P*Q)*(X*G)<(P*Q)*(2*(Y*F)):=by linear_combination lc+hc
    exact Nat.lt_of_mul_lt_mul_left result
  · have lc:=Nat.mul_lt_mul_of_pos_right h (show 0<Q*F by omega)
    have hc:=Nat.mul_lt_mul_of_pos_left la (show 0<Q*G by omega)
    have result:(P*Q)*(Y*F)<(P*Q)*(2*(X*G)):=by linear_combination lc+hc
    exact Nat.lt_of_mul_lt_mul_left result

theorem equal_powers {x y:ℕ} (a:3^x<2*3^y) (b:3^y<2*3^x):x=y:=by
  have le (m n:ℕ) (test:3^m<2*3^n):m≤n:=by
    by_contra! gt
    have pow:=Nat.pow_le_pow_right (by decide:0<3) (show n+1 ≤ m by omega)
    rw [pow_succ] at pow
    omega
  exact Nat.le_antisymm (le _ _ a) (le _ _ b)

theorem balance {z b R j h k u g} (p:Match z b R j h k (u:ℕ))
    (fit:WalletChartAllMembers.Funded z b j h k g) (debt:W*axis z R≤2^g*C u):
    power z b+25+k=power z (!b)+19+h:=by
  have lo:Path j h ((start false u:ℤ)+1) ((owner z b R:ℤ)+1):=by
    rw [show (start false u:ℤ)+1=3199029554+3^19*(u:ℤ) by simp [start];ring];exact p.1
  have hi:Path j k ((start true u:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
    rw [show (start true u:ℤ)+1=2332092543642+3^25*(u:ℤ) by simp [start];ring];exact p.2
  let P:=2^g*D*2^j
  let Q:=W*S z
  have l:P*slope z b<Q*(3^19*3^h):=by simpa [P,Q,Strict,factor,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fit.1
  have h':P*slope z (!b)<Q*(3^25*3^k):=by simpa [P,Q,Strict,factor,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using fit.2
  have la:Q*(3^19*3^h)<2*(P*slope z b):=by simpa [P,Q,factor,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using narrow lo debt
  have ha:Q*(3^25*3^k)<2*(P*slope z (!b)):=by simpa [P,Q,factor,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using narrow hi debt
  obtain ⟨c1,c2⟩:=cross l la h' ha
  apply equal_powers
  · simpa only [pow_add,slope_pow,Nat.mul_assoc] using c1
  · simpa only [pow_add,slope_pow,Nat.mul_assoc] using c2

#print axioms balance
end CollatzConjecture.WalletChartSlopeEquality
