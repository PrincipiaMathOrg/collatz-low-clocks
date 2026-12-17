import Collatz.Ledger.PowerTurnDifference
import Collatz.Ledger.PowerLeftZeroSwap

/-!
# The second zero by a change of arm

Remove B(9v) through B(8v). Both A arms cross into the positive
cycle, at unequal clocks four and two, with a tripling left over.
-/

namespace CollatzConjecture.PowerTurnZeroSwap
open PowerCofactorJoins (left)
open PowerTurnDifference (Jump strict)
open PowerLeftWalk (edge)
open PowerLeftFocus (Prior cost toll)
open PowerLeftAdjacent (ask)
open PowerPositiveContact (one triple)
open PowerLeftRay (iterate)
open PowerRayUniversal (transport)
open PowerTradedRank (rank)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {v t w k z m H : ℕ}

theorem two (e : 3*z=5+4*m) : shortcutStep^[2] (z-1)=1+m := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,shortcutStep,Nat.even_iff]
  split_ifs <;> omega

theorem ratio (i : Inv P) (e : 9*z=5+16*(4^t*w)) :
    Jump P z ↔ (P (1+3^t*w) ↔ P (1+3*(3^t*w))) := by
  have a:=iterate i 4 (z-1)
  rw [PowerBridgeSwap.four e] at a
  have b:=iterate i 2 (3*z-1)
  rw [two (by rw [pow_succ' 4,mul_assoc 4];omega : 3*(3*z)=5+4*(4^(t+1)*w))] at b
  have g:=transport i (t+1) w
  rw [pow_succ' 3,mul_assoc 3] at g
  exact iff_congr (a.trans (transport i t w)) (b.trans g)

theorem fit (p : 0<w) (e : 3^42*(9*v)=5+16*(4^(190+t)*w)) :
    ask (3*(3^(20+t)*w))<9*v := by
  have a : 3^t*w≤4^t*w:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have g : 0<4^t*w := by positivity
  have b : 3^42*(2804+2^281*3^21)<16*4^190 := by decide +kernel
  rw [← mul_assoc 3,← pow_succ', show 20+t+1=21+t by omega]
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^42)).mp
  rw [e,pow_add 4]
  calc
    _ ≤ 3^42*((2804+2^281*3^21)*(4^t*w)) := by
      apply Nat.mul_le_mul_left
      unfold ask
      rw [pow_add 3,Nat.add_mul,mul_assoc (3^21),mul_assoc (2^281)]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ g)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
    _ = 3^42*(2804+2^281*3^21)*(4^t*w) := by rw [mul_assoc (3^42)]
    _ < 16*4^190*(4^t*w) := Nat.mul_lt_mul_of_pos_right b g
    _ ≤ _ := by rw [mul_assoc 16,←mul_assoc (4^190)];exact Nat.le_add_left _ _

theorem short (p : 0<v) (q : 0<w) (e : 3^42*(9*v)=5+16*(4^(190+t)*w)) :
    cost 0 (9*v)<toll 0 (9*v) := by
  apply (strict 0 p).mpr
  intro P i l
  rw [pow_zero,one_mul]
  have a:=triple i l (fit q e)
  rw [mul_left_comm] at e
  apply (ratio i e).mpr
  unfold one at a
  rw [mul_left_comm (3^170) 3,←mul_assoc (3^170),←pow_add,show 170+(20+t)=190+t by omega] at a
  exact a.symm

theorem zero (p : 0<v) (q : 0<w) (h : 384≤H) (e : 3^42*(9*v)=5+2^H*w) :
    cost 0 (9*v)<toll 0 (9*v) := by
  apply short (t:=0) (w:=2^(H-384)*w) p (by positivity)
  rw [e, show 2^H=2^384*2^(H-384) by rw [←pow_add,Nat.add_sub_of_le h]]
  ring

theorem actual (p : 0<v) (q : 0<w) (h : 384≤H) (e : 3^42*(9*v)=5+2^H*w)
    (i : Inv P) (l : Below rank P (left (9*v))) : Q P (left (9*v)) := by
  have b:=PowerLeftDifference.left_prior (by omega : 0<9*v) l
  simpa only [edge,pow_zero,one_mul] using
    (PowerLeftFocus.strict_iff 0 (by omega : 0<9*v)).mp (zero p q h e) P i b

#print axioms two
#print axioms ratio
#print axioms fit
#print axioms short
#print axioms zero
#print axioms actual
end CollatzConjecture.PowerTurnZeroSwap
