import Collatz.Community.Ledger.TriplingLowerFirstShortNativeAxis
import Collatz.Community.Ledger.TriplingLowerFirstShortHeightOne

/-! The odd short-cofactor comparison on gap bases divisible by four. -/

namespace CollatzConjecture.TriplingLowerFirstShortQuarter
open Function
open private coordinates ternary from Collatz.Community.Ledger.TriplingLowerFirstShortHeightFour
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

/-- The gate at 32q+3 transfers its native comparison to the even input 9q+1. -/
private theorem transfer {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B q : ℕ} (qr : q%27=14)
    (fee : 32*q+3<B) (below : TriplingAgreementBelowWith W P B) :
    P (9*q+1) ↔ P (9*(9*q+1)-1) := by
  let a:=32*q+3
  have qrep : q=14+27*(q/27) := by rw [←qr];exact (Nat.mod_add_div _ _).symm
  have rep : a=451+864*(q/27) := by
    dsimp only [a]
    conv_lhs => rw [qrep]
    ring
  have weight : W a≤a := by
    calc
      W a=W (451+864*(q/27)) := congrArg W rep
      _ ≤ _ := TriplingAffineRoute.light_sound hw (c:=(451,864)) (by decide) (q/27)
      _ = a := rep.symm
  have adm : a%9=1 := by
    calc
      _ = (451+864*(q/27))%9 := congrArg (fun n=>n%9) rep
      _ = _ := by rw [Nat.add_mod,Nat.mul_mod];norm_num
  have gate := below a (by dsimp only [a];positivity) adm
    (weight.trans_lt (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have first : shortcutStep^[2] a=8+72*q := by
    rw [show a=3+32*q by dsimp only [a];ring]
    exact affine (by decide) (by decide) (by decide) q
  have lower : P a↔P (9*q+1) := by
    have h:=label hp first
    rw [show 8+72*q=2^3*(9*q+1) by ring] at h
    exact h.trans (label hp (shortcutFork_halvings 3 _))
  have second : shortcutStep^[5] (9*a-1)=8+81*q := by
    rw [show 9*a-1=26+288*q by dsimp only [a];omega]
    exact affine (by decide) (by decide) (by decide) q
  have top : 9*(9*q+1)-1=8+81*q := by omega
  rw [top]
  exact lower.symm.trans (gate.trans (label hp second))

/-- Every physical short odd-cofactor parent agrees whenever its gap base is
divisible by four, uniformly in its odd part. -/
theorem paid_of_four {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r)) (last : r%4=1)
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (four : 4∣Z)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  apply (TriplingLowerFirstShortNativeAxis.reduced hp hw physical parent inner second hard last
    cofactor gap four below).mpr
  intro q _ _ shape _ _ _ _ _
  have cv : 512*c=3^31*v+35 := by linarith only [inner,second,hard,cofactor]
  obtain ⟨zt,coord⟩:=coordinates physical parent cv gap
  have zm : Z%27=2 := Nat.ModEq.of_dvd (by decide : 27∣3^51) zt
  have qr : q%27=14 := by clear * -zm shape;omega
  exact transfer hp hw qr (by linarith only [coord,shape,physical,parent,Nat.zero_le k]) below


/-- Every even gap base on the short odd-cofactor chart pays the comparison at its original parent. -/
theorem paid_of_even {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r))
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (even : Even Z)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  by_cases four : 4∣Z
  · have last : r%4=1 := by clear * -cofactor;omega
    exact paid_of_four hp hw physical parent inner second hard last cofactor gap four below
  · have z2 : Z%4=2 := by rw [Nat.even_iff] at even;clear * -four even;omega
    exact TriplingLowerFirstShortHeightOne.agreement hp hw physical parent inner second hard
      cofactor gap z2 below

#print axioms paid_of_four
#print axioms paid_of_even
end CollatzConjecture.TriplingLowerFirstShortQuarter
