import Collatz.Community.Ledger.TriplingLowerFirstShortGap
import Collatz.Community.Ledger.TriplingLowerFirstWidthFour

/-! The original parent comparison at the short odd cofactor when the normalized
gap base is divisible by sixteen. The finite heights join a paid interval by
checked affine routes. The larger heights use the positive-cycle comparison. -/

namespace CollatzConjecture.TriplingLowerFirstShortHeightFour
open TriplingAffineRoute
open private paid reachesInterval from Collatz.Community.Ledger.TriplingLowerFirstWidthFour

private def ternary := 932162021014691377835615
private def stride (H : ℕ) := 3^51*2^(H+1)

private def route : ℕ → ℕ × List ℕ
  | 4 => (7393243910241364676767856,[1,2,1,2,2,3,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,1,0,0,3,0,3,0,0,0,3,0,0,0,3,5,1,2,2,1,2,1,1,2,1,2,1,2,2,3,3,0,3,0,5,2,2,1,2,2,3,3,0,3,3,0,3,0,0,0,3,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3])
  | 5 => (41852347319450288937739808,[1,2,1,2,1,1,0,0,0,0,3,0,0,3,0,5,2,2,1,1,1,2,1,2,2,3,3,0,3,0,3,0,0,0,3,0,0,0,3,5,1,2,2,1,2,1,1,2,1,2,1,2,1,1,0,0,3,0,3,0,5,2,2,1,2,1,1])
  | 6 => (248606967774703834503571520,[1,2,1,2,1,2,2,3,0,0,3,0,0,3,0,3,5,1,2,1,2,1,2,1,2,2,3,3,0,3,0,3,0,5,2,2,1,2,1,2,2,3,3,0,3,0,3,3,0,3,0,0,0,3,0,0,3,0,0,3,3,3,3,3,3,3,3,3,3,3,3])
  | 7 => (110770554137868137459683712,[1,2,1,2,1,2,1,1,0,0,0,0,3,0,0,3,0,3,5,1,2,1,2,1,2,1,2,1,1,0,0,3,0,3,0,3,0,5,2,2,1,2,1,2,1])
  | 8 => (386443381411539531547459328,[1,2,1,2,1,2,1,2,2,3,3,0,0,0,3,0,0,3,0,3,5,1,2,1,2,1,2,1,2,1,2,2,3,3,0,3,0,3,0,3,0,5,2,2,1,2,1,2,1])
  | 9 => (937789035958882319723010560,[1,2,1,2,1,2,1,2,1,1,0,0,3,0,0,0,3,0,0,3,0,3,5,1,2,1,2,1,2,1,2,1,2,1,1])
  | 10 => (4245862963242939048776317952,[1,2,1,2,1,2,1,2,1,2,2,3,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | 11 => (6451245581432310201478522880,[1,2,1,2,1,2,1,2,1,2,1,1,0,0,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | 12 => (2040480345053567896074113024,[1,2,1,2,1,2,1,2,1,2,1,2,2,3,3,0,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | 14 => (46148132708840990950118211584,[1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,3,3,0,3,0,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | 16 => (222578742163990683166294605824,[1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,3,3,0,3,0,3,0,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | 18 => (81434254599870929393353490432,[1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,3,3,0,3,0,3,0,3,0,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | 20 => (646012204856349944485117952000,[1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,3,3,0,3,0,3,0,3,0,3,0,0,0,3,0,0,3,0,3,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,1,2,1,2,1])
  | _ => (0,[])

private def parentForm (a s : ℕ) : Form :=
  ((2^62*a+197*2^51-509*3^33)/3^37, 2^62*s/3^37)

private def valid (H : ℕ) : Bool :=
  let a := (route H).1
  let s := stride H
  let b := parentForm a s
  decide (a<s ∧ a%(3^51)=ternary ∧ a%(2^(H+1))=2^H ∧
    3^37*b.1+509*3^33=2^62*a+197*2^51 ∧ 3^37*b.2=2^62*s) &&
    reachesInterval b (9*a+2,9*s) (route H).2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem finite_checks {H : ℕ} (lo : 4≤H)
    (hi : ¬ (if H%2=0 then 22 else 13)≤H) : valid H=true := by
  have cases : H=4 ∨ H=5 ∨ H=6 ∨ H=7 ∨ H=8 ∨ H=9 ∨ H=10 ∨ H=11 ∨ H=12 ∨ H=14 ∨ H=16 ∨ H=18 ∨ H=20 := by
    split at hi <;> omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem finite_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {H Z B : ℕ} (check : valid H=true) (zt : Z ≡ ternary [MOD 3^51])
    (zd : Z%(2^(H+1))=2^H) (par : 3^37*B+509*3^33=2^62*Z+197*2^51)
    (below : TriplingAgreementBelowWith W P B) : P (9*Z+2)↔P 1 := by
  let a := (route H).1
  let s := stride H
  let b := parentForm a s
  have info : (a<s ∧ a%(3^51)=ternary ∧ a%(2^(H+1))=2^H ∧
       3^37*b.1+509*3^33=2^62*a+197*2^51 ∧ 3^37*b.2=2^62*s) ∧
       reachesInterval b (9*a+2,9*s) (route H).2=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq,a,s,b] using check
  obtain ⟨⟨small,at3,at2,base,step⟩,word⟩:=info
  have rt : Z ≡ a [MOD 3^51] := zt.trans (by
    change ternary%(3^51)=a%(3^51)
    rw [at3];decide)
  have rb : Z ≡ a [MOD 2^(H+1)] := zd.trans at2.symm
  have both : Z ≡ a [MOD s] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 3 2).pow_left 51).pow_right (H+1))).mp ⟨rt,rb⟩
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

private theorem coordinates {k v c Z B : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (eqc : 512*c=3^31*v+35) (gap : 9*c=4*Z+1) :
    Z ≡ ternary [MOD 3^51] ∧ 3^37*B+509*3^33=2^62*Z+197*2^51 := by
  have zv : 3^33*v=2048*Z+197 := by linarith only [eqc,gap]
  refine ⟨?_,by linarith only [parent,zv]⟩
  apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime (3^51) 2048)
  apply Nat.ModEq.add_right_cancel' 197
  rw [←zv,physical]
  calc
    3^33*(935833603+1549681956*k) ≡ 3^33*935833603 [MOD 3^51] := by
      rw [Nat.mul_add,show 3^33*(1549681956*k)=(3^51)*(4*k) by ring]
      simp [Nat.ModEq]
    _ ≡ 2048*ternary+197 [MOD 3^51] := by decide

private theorem dyadic_remainder {Z H q : ℕ} (shape : Z=2^H*q) (odd : Odd q) :
    Z%(2^(H+1))=2^H := by
  obtain ⟨i,oi⟩:=odd
  have e : Z=2^H+2^(H+1)*i := by rw [shape,oi,pow_succ];ring
  rw [e,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self H))

/-- The short odd-cofactor parent comparison for every gap base divisible by sixteen. -/
theorem paid_of_sixteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {k v B m w r c Z : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (inner : 3^29*v=1+4*m)
    (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r)) (last : r%4=1)
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (dvd : 16∣Z)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have cp : 0<c := by clear * -gap;omega
  have zp : 0<Z := by clear * -gap;omega
  obtain ⟨H,q,odd,shape⟩:=Nat.exists_eq_two_pow_mul_odd zp.ne'
  have deg : 4≤H := by
    clear * -shape odd dvd
    by_contra! h
    obtain ⟨i,oi⟩:=odd
    have cuts : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
    rcases cuts with rfl|rfl|rfl|rfl <;> norm_num at shape <;> omega
  have zd := dyadic_remainder shape odd
  have input : 3^(0+2)*c=4*Z+1 := by simpa using gap
  by_cases upper : (if H%2=0 then 22 else 13)≤H
  · exact TriplingLowerFirstShortGap.paid_tail hp hw physical parent inner second hard last
      cofactor cp (p:=0) (by simp) input shape odd (Or.inl ⟨rfl,upper⟩) below
  · have cv : 512*c=3^31*v+35 := by linarith only [inner,second,hard,cofactor]
    obtain ⟨zt,bcoord⟩:=coordinates physical parent cv gap
    have join := finite_paid hp hw (finite_checks deg upper) zt zd bcoord below
    have base := TriplingLowerFirstShortGap.parent_gap hp hw physical parent inner second hard
      last cofactor cp (p:=0) (by simp) input below
    exact base.2.mpr (base.1.trans join.symm)

#print axioms paid_of_sixteen
end CollatzConjecture.TriplingLowerFirstShortHeightFour
