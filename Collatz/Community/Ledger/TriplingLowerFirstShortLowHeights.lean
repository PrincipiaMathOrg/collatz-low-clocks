import Collatz.Community.Ledger.TriplingLowerFirstShortHeightFour

/-! Original-budget comparisons for the finite positive-height gap base classes
on the short odd cofactor. -/

namespace CollatzConjecture.TriplingLowerFirstShortLowHeights
open TriplingAffineRoute
open private paid reachesInterval from Collatz.Community.Ledger.TriplingLowerFirstWidthFour
open private coordinates ternary parentForm from Collatz.Community.Ledger.TriplingLowerFirstShortHeightFour

private def dyad (r : ℕ) := if r%8=4 then 64 else 128
private def stride (r : ℕ) := 3^51*dyad r
private def route : ℕ → ℕ × List ℕ
  | 4 => (136614881694774830655412676,[1,2,2,1,1,2,3,3,0,0,0,3,0,0,0,3,0,0,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | 8 => (162459209251681523851141640,[1,2,1,1,1,2,2,3,0,0,3,3,0,3,0,0,0,3,0,0,0,3,5,1,2,2,1,2,1,1,2,1,2,1,1,2,1,1])
  | 12 => (50467123171752520002982796,[1,2,2,2,1,1,3,0,3,0,0,3,0,0,0,3,0,0,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | 20 => (102155778285565906394440724,[1,2,2,1,2,2,3,0,0,3,5,1,2,2,2,3,3,3,0,0,3,0,0,0,3,0,0,0,3,5,1,2,2,1,2,1,1,2,1,2,2,2,2,2,3,3,3,3,3,0,5,2,2,2,1,2,1,0,3,0,3,3,3,0,3,0,0,0,3,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3])
  | 24 => (265836519479308296634057496,[1,2,1,1,2,1,2,3,0,0,0,0,0,3,0,3,5,1,2,1,2,1,1,1,2,2,3,3,0,0,0,3,0,5,2,2,1,1])
  | 36 => (67696674876356982133468772,[1,2,2,1,1,1,0,3,0,0,0,3,0,0,0,3,0,0,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | 40 => (93541002433263675329197736,[1,2,1,1,1,1,2,3,3,3])
  | 44 => (119385329990170368524926700,[1,2,2,2,1,2,0,0,3,3,5,1,1,2,1,0,0,0,3,3,0,5,2,2,2,2,1,1,0,0,3,3,3,3,0,3,0,0,0,3,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3])
  | 52 => (33237571467148057872496820,[1,2,2,1,2,1,0,3,0,3,3,0,3,0,3,3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,1,2,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,3,5,1,2,1,1,1,1])
  | 56 => (196918312660890448112113592,[1,2,1,1,2,2,2,3,3,3,0,4,2,1,1,2,3,3,0,3,3,0,3,0,0,0,3,0,0,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | 60 => (84926226580961444263954748,[1,2,2,2,2,1,0,3,3,3,3,0,3,0,3,3,0,0,3,3,0,0,0,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,4,1,2,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,1,2,2,1,1,2,1,1,3,0,0,0,0,0,3,5,1,2,2,1,1,2,1,0,3,0,0,3,3,0,0,0,0,3,3,5,1,1,2,1,0,3,0,0,0,3,0,3,0,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,3,3,3,3,3])
  | 72 => (24622795614845826807253832,[1,2,1,1,1,2,1,0,3,0,0,4,2,2,1,1,3,0,3,3,3,0,3,0,0,0,3,0,0,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | 88 => (128000105842472599590169688,[1,2,1,1,2,1,1,3,0,3,0,3,0,0,3,0,3,0,3,0,3,0,3,3,0,0,0,0,3,3,3,0,3,3,3,3,0,0,0,3,3,3,0,3,3,3,3,0,0,0,3,3,3,0,3,3,3,3,4,1,2,2,1,1,2,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,2,1,2,1,1,1,2,2,2,1,2,1,2,1,1,2,3,0,0,3,0,3,0,3,3,3,0,0,0,3,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | 104 => (231377416070099372373085544,[1,2,1,1,1,1,1])
  | 120 => (59081899024054751068225784,[1,2,1,1,2,2,1,0,3,3,0,4,2,1,1,1,0,3,0,3,3,0,3,0,0,0,3,0,0,3,3,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3])
  | _ => (0,[])

private def valid (H : ℕ) : Bool :=
  let a := (route H).1
  let s := stride H
  let b := parentForm a s
  decide (a<s ∧ a%(3^51)=ternary ∧ a%(dyad H)=H ∧
    3^37*b.1+509*3^33=2^62*a+197*2^51 ∧ 3^37*b.2=2^62*s) &&
    reachesInterval b (9*a+2,9*s) (route H).2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem finite_checks {r : ℕ}
    (low : r<dyad r) (classes : (r%8=4 ∧ r≠28) ∨ r%16=8) : valid r=true := by
  have cut : r=4 ∨ r=8 ∨ r=12 ∨ r=20 ∨ r=24 ∨ r=36 ∨ r=40 ∨ r=44 ∨ r=52 ∨ r=56 ∨ r=60 ∨ r=72 ∨ r=88 ∨ r=104 ∨ r=120 := by
    dsimp only [dyad] at low
    split at low <;> omega
  rcases cut with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem finite_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {H Z B : ℕ} (check : valid H=true) (zt : Z ≡ ternary [MOD 3^51])
    (zd : Z%(dyad H)=H) (par : 3^37*B+509*3^33=2^62*Z+197*2^51)
    (below : TriplingAgreementBelowWith W P B) : P (9*Z+2)↔P 1 := by
  let a := (route H).1
  let s := stride H
  let b := parentForm a s
  have info : (a<s ∧ a%(3^51)=ternary ∧ a%(dyad H)=H ∧
       3^37*b.1+509*3^33=2^62*a+197*2^51 ∧ 3^37*b.2=2^62*s) ∧
       reachesInterval b (9*a+2,9*s) (route H).2=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq,a,s,b] using check
  obtain ⟨⟨small,at3,at2,base,step⟩,word⟩:=info
  have rt : Z ≡ a [MOD 3^51] := zt.trans (by
    change ternary%(3^51)=a%(3^51)
    rw [at3];decide)
  have rb : Z ≡ a [MOD dyad H] := zd.trans at2.symm
  have both : Z ≡ a [MOD s] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (by dsimp only [dyad];split <;> decide)).mp ⟨rt,rb⟩
  have rem : Z%s=a := (show Z%s=a%s from both).trans (Nat.mod_eq_of_lt small)
  let n:=Z/s
  have rep : Z=a+s*n := by
    have h:=Nat.mod_add_div Z s
    rw [rem] at h
    exact h.symm
  have beq : B=value b n := by
    rw [rep] at par
    dsimp only [value]
    nlinarith only [par,base,congrArg (fun x : ℕ=>x*n) step]
  have xe : 9*Z+2=value (9*a+2,9*s) n := by rw [rep];dsimp only [value];ring
  rw [xe]
  rw [beq] at below
  exact paid hp hw (b:=b) (x:=(9*a+2,9*s)) (route H).2 word n below

/-- The comparison holds on all short odd-cofactor gap bases divisible by four
except possibly the residue 28 modulo 64. -/
theorem paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {k v B m w r c Z : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (inner : 3^29*v=1+4*m)
    (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r)) (last : r%4=1)
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (four : 4∣Z) (res : Z%64≠28)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  by_cases sixteen : 16∣Z
  · exact TriplingLowerFirstShortHeightFour.paid_of_sixteen hp hw physical parent inner second hard
      last cofactor gap sixteen below
  have cv : 512*c=3^31*v+35 := by linarith only [inner,second,hard,cofactor]
  obtain ⟨zt,coord⟩:=coordinates physical parent cv gap
  have base := TriplingLowerFirstShortGap.parent_gap hp hw physical parent inner second hard last
    cofactor (b:=c) (p:=0) (by clear * -gap;omega) (by simp) (by exact gap) below
  apply base.2.mpr
  apply base.1.trans
  apply Iff.symm
  by_cases h4 : Z%8=4
  · let j:=Z%64
    have jm : j%8=4 := by dsimp only [j];clear * -h4;omega
    have jd : dyad j=64 := by simp [dyad,jm]
    apply finite_paid hp hw (H:=j) _ zt (by rw [jd]) coord below
    apply finite_checks (by rw [jd];exact Nat.mod_lt _ (by decide))
    exact Or.inl ⟨jm,res⟩
  · let j:=Z%128
    have jm : j%16=8 := by dsimp only [j];clear * -h4 four sixteen;omega
    have jd : dyad j=128 := by simp only [dyad];rw [ite_eq_right (show j%8≠4 by clear * -jm;omega)]
    apply finite_paid hp hw (H:=j) _ zt (by rw [jd]) coord below
    apply finite_checks (by rw [jd];exact Nat.mod_lt _ (by decide))
    exact Or.inr jm

#print axioms paid
end CollatzConjecture.TriplingLowerFirstShortLowHeights
