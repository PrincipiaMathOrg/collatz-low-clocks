import Collatz.Community.Ledger.OriginalSharpTowerTerminalDescent

/-! # An arbitrary fee from a meeting of two odd crests

Skipping s levels in the upper odd run saves a factor 2^s in the
starting value. A sufficient number of laps around 1 pays the same
fee on the lower arm. The two representatives use independent clocks.
-/
namespace CollatzConjecture.OriginalSharpTowerVariableWallet

open Function
open OriginalSinglePairReduction (upper)
open OriginalSharpTowerTerminalDescent (Heads)
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 300000

/-- A positive representative for each tip, with a common price bound. -/
def Paid (F E : ℕ) : Prop := ∃ x>0,∃ y>0,F*x≤E ∧ F*y≤E ∧
  OriginalParentReturnWords.Meet x E ∧ OriginalParentReturnWords.Meet y (upper E)

private theorem input_budget {B E z : ℕ} (addr : 729*B+166=2^38*z) (scale : B<731*E) :
    2^38*z ≤ (729*731)*E := calc
  _ = 729*B+166 := addr.symm
  _ ≤ 729*(B+1) := by omega
  _ ≤ 729*(731*E) := Nat.mul_le_mul_left _ scale
  _ = _ := by ring

private theorem lap_gain (F : ℕ) : F*3^(3*F) ≤ 4^(3*F) := by
  rw [pow_mul,pow_mul]
  calc F*(3^3)^F ≤ 2^F*(3^3)^F := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
       _ = (2*3^3)^F := (mul_pow ..).symm
       _ ≤ _ := Nat.pow_le_pow_left (by decide : 2*3^3 ≤ 4^3) F

private theorem lower_cost {F t : ℕ} (tp : 0<t) :
    F*(1+243*(3^(3*F)*t)) ≤ 2^23*(4^(3*F)*t) := by
  let z:=3^(3*F)*t
  have zp : 1≤z := Nat.mul_pos (by positivity) tp
  have one : 1+243*z ≤ 244*z := by omega
  have cost:=Nat.mul_le_mul_left F one
  calc F*(1+243*(3^(3*F)*t)) ≤ F*(244*z) := cost
       _ = 244*((F*3^(3*F))*t) := by dsimp only [z];ring
       _ ≤ 2^23*(4^(3*F)*t) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right t (lap_gain F))

theorem from_crest {B E k w F s r : ℕ} (wp : 0<w) (tall : 12+3*F≤k)
    (room : s≤2*k+29) (fee : (729*731)*F≤2^(s+8))
    (addr : 729*B+166=2^38*(4^k*w)) (scale : B<731*E) (heads : Heads k E w)
    (join : T^[r] (3^(2*k+30)*w-1)=T^[r] (3^(2*k+30-s)*w-1)) :
    ∃ x>0,∃ y>0,F*x≤E ∧ F*y≤E ∧ T^[2*(3*F)+145] E=x ∧
      T^[r+(2*k+122)] (upper E)=T^[r+(2*k+30-s)] y := by
  let h:=2*k+30-s
  let d:=k-(12+3*F)
  let t:=2*(4^d*w)
  have kp : k=12+3*F+d := (Nat.add_sub_of_le tall).symm
  have tp : 0<t := Nat.mul_pos (by decide) (Nat.mul_pos (by positivity) wp)
  have zline : 4^k*w=2^23*(4^(3*F)*t) := by
    change 4^k*w=2^23*(4^(3*F)*(2*(4^d*w)))
    conv_lhs => rw [kp,pow_add,pow_add]
    ring
  have head : T^[145] E=1+4^(3*F)*(243*t) := by
    rw [heads.lower_head,zline,Nat.mul_div_cancel_left _ (by decide : 0<2^23)]
    ring
  have low : T^[2*(3*F)+145] E=1+243*(3^(3*F)*t) := by
    rw [iterate_add_apply,head,OriginalCycleCenterDescent.laps];ring
  have budget:=input_budget addr scale
  have cheap : 4^k*w ≤ E := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<729*731)
    exact (Nat.mul_le_mul_right _ (by decide : 729*731≤2^38)).trans budget
  have lowerPrice : F*(1+243*(3^(3*F)*t)) ≤ E :=
    (lower_cost tp).trans (zline ▸ cheap)
  have hi : 0<h := by dsimp only [h];clear * - room;omega
  have two : 2 ≤ 2^h*w :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hi).trans (Nat.le_mul_of_pos_right _ wp)
  have yPos : 0<2^h*w-1 := by clear * - two;omega
  have exponent : (s+8)+h=38+2*k := by dsimp only [h];clear * - room;omega
  have four : 4^k=(2:ℕ)^(2*k) := (pow_mul 2 2 k).symm
  have alt : 2^(s+8)*(2^h*w)=2^38*(4^k*w) := by rw [←Nat.mul_assoc,←pow_add,exponent,pow_add,four,Nat.mul_assoc]
  have higherPrice : F*(2^h*w-1) ≤ E := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<729*731)
    calc (729*731)*(F*(2^h*w-1)) ≤ (729*731)*(F*(2^h*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
         _ = ((729*731)*F)*(2^h*w) := (Nat.mul_assoc ..).symm
         _ ≤ 2^(s+8)*(2^h*w) := Nat.mul_le_mul_right _ fee
         _ ≤ _ := alt.trans_le budget
  have raw := heads.upper_head
  have hi0 : T^[94] (upper E)=2^(2*k+28)*(9*w)-1 := by
    rw [pow_add 2 (2*k) 28]
    apply Nat.eq_sub_of_add_eq
    rw [raw,four];ring
  have high : T^[2*k+122] (upper E)=3^(2*k+30)*w-1 := by
    have coefficient : 3^(2*k+28)*(9*w)=3^(2*k+30)*w := by
      rw [show 2*k+30=(2*k+28)+2 by ring,pow_add 3 (2*k+28) 2];ring
    rw [show 2*k+122=(2*k+28)+94 by ring,iterate_add_apply T (2*k+28) 94,hi0,
      signedFive_adaptive_odd_run _ _ (Nat.mul_pos (by decide) wp),coefficient]
  refine ⟨_,Nat.add_pos_left (by decide : 0<1) _,_,yPos,lowerPrice,higherPrice,low,?_⟩
  rw [iterate_add_apply T r (2*k+122),high,iterate_add_apply T r (2*k+30-s),
    signedFive_adaptive_odd_run h w wp]
  exact join

#print axioms from_crest
end CollatzConjecture.OriginalSharpTowerVariableWallet
