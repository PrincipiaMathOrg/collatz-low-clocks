import Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
import Collatz.Community.Ledger.TriplingLowerFirstSignedGrade
import Collatz.Community.Ledger.TriplingLowerFirstWidthFourResidual

namespace CollatzConjecture.TriplingLowerFirstTwoClocks
open Function
open private third from Collatz.Community.Ledger.TriplingLowerFirstSignedGrade
open private trit from Collatz.Community.Ledger.TriplingLowerFirstWidthFourResidual

private theorem stable {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply];exact (hp n).trans (ih _)

private theorem physical {v s : ℕ} (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952) : ∃ t, v=935833603+1549681956*t := by
  have c:=trit charge
  rw [height] at c
  have m : 2^40*v ≡ 2^40*935833603 [MOD 387420489] := c.trans (by decide)
  have h:=Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 387420489 (2^40)=1) m
  have k : v ≡ 935833603 [MOD 4] := phase
  have a:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 387420489)).mp ⟨k,h⟩
  change v%1549681956=935833603 at a
  exact ⟨_, ((Nat.mod_add_div v 1549681956).symm).trans (congrArg (fun x => x+1549681956*(v/1549681956)) a)⟩

private theorem fifth {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {B v m w : ℕ} (vp : 0<v)
    (parent : 2048*(2^40*v)=81*B+509) (inner : 3^29*v=1+4*m)
    (clock : 9*m=1+32*w) (ow : Odd w) (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  have fee : 38*(2^29*v-1)<B := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.sub_le _ _))
    linarith only [parent,vp]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below
    (show 0<2^29*v-1 by clear * -vp;omega) (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have donor:=stable hp 29 (2^29*v-1)
  rw [adaptive_odd_shift 29 v vp,inner] at donor
  let t:=m/64
  have rep : m=25+64*t := by obtain ⟨b,hb⟩:=ow;dsimp [t];clear * -clock hb;omega
  clear_value t
  have wr : w=7+2*(9*t) := by linarith only [clock,rep]
  have ml : shortcutStep^[6] m=11+27*t := by
    rw [show m=25+2^6*t from rep,shortcutIterate_add_pow,show shortcutStep^[6] 25=11 by decide,
        show shortcutSlope 6 25=27 by decide]
  have wl : shortcutStep^[1] w=11+27*t := by
    rw [show w=7+2^1*(9*t) from wr,shortcutIterate_add_pow,show shortcutStep^[1] 7=11 by decide,
        show shortcutSlope 1 7=3 by decide];ring
  have mlabel:=stable hp 6 m
  have wlabel:=stable hp 1 w
  rw [ml] at mlabel
  rw [wl] at wlabel
  have init:=stable hp 2 (2^2*m)
  rw [shortcutFork_halvings] at init
  have d : 1+4*m-1=2^2*m := by clear * -m;omega
  rw [d] at donor
  exact wlabel.trans (mlabel.symm.trans (init.symm.trans (donor.symm.trans paid)))

private theorem sixth {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {B v m w : ℕ} (vp : 0<v)
    (parent : 2048*(2^40*v)=81*B+509) (inner : 3^29*v=1+4*m)
    (clock : 9*m=1+64*w) (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  let q:=(w+1)/27
  have eqn : 13+256*w=3^31*v := by linarith only [inner,clock]
  have md : 13*(w+1) ≡ 13*0 [MOD 27] := by
    change _%27=0
    calc
      _ = (13*(w+1)+27*(9*w))%27 := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = (3^31*v)%27 := by rw [←eqn];congr 1;ring
      _ = 0 := by rw [Nat.mul_mod];norm_num
  have dvd : 27∣w+1 := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 27 13=1) md)
  have shape : w+1=27*q := by dsimp [q];exact (Nat.mul_div_cancel' dvd).symm
  have qp : 0<q := by clear * -shape;omega
  have fee : 38*(2^3*q-1)<B := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.sub_le _ _))
    linarith only [parent,inner,clock,shape,vp]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below
    (show 0<2^3*q-1 by clear * -qp;omega) (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have donor:=stable hp 3 (2^3*q-1)
  rw [adaptive_odd_shift 3 q qp,show 3^3*q-1=w by clear * -shape;omega] at donor
  exact donor.symm.trans paid

private theorem upper {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {B v m H w : ℕ} (wp : 0<w)
    (parent : 2048*(2^40*v)=81*B+509) (inner : 3^29*v=1+4*m)
    (clock : 9*m=1+2^H*w) (big : 8≤H) (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  have bd : 2^8*w≤2^H*w:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) big)
  have fee : 38*w<B := by linarith only [parent,inner,clock,bd,wp]
  exact TriplingInitialInterval38.initial_interval hp hw below wp
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

/-- At binary height forty the original charged comparison has only two
secondary valuations left. The cofactor in either valuation is unrestricted. -/
private theorem twoClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v : ℕ} (vp : 0<v) (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ↔
    ∀ m H w : ℕ, Odd m → 3^29*v=1+4*m → m%4=1 →
      Odd w → 9*m=1+2^H*w → (H=2 ∨ H=4) → (P w ↔ P 1) := by
  have core := TriplingLowerFirstMiddleGate.heightForty hp hw vp height phase charge below
  have parent : 2048*(2^40*v)=81*(19+18432*s)+509 := by rw [←height];ring
  constructor
  · intro orig m H w mo inner ph wo clock h
    exact core.mp orig m H w mo inner ph wo clock (by clear * -h;omega) (by clear * -h;omega) (by clear * -h;omega)
  intro residual
  apply core.mpr
  intro m H w mo inner ph wo clock hlow _ hseven
  by_cases h : H=2 ∨ H=4
  · exact residual m H w mo inner ph wo clock h
  by_cases big : 8≤H
  · exact upper hp hw wo.pos parent inner clock big below
  have left : H=3 ∨ H=5 ∨ H=6 := by clear * -hlow h hseven big;omega
  rcases left with rfl|rfl|rfl
  · obtain ⟨t,shape⟩:=physical height phase charge
    exact third hp hw shape parent inner clock wo below
  · exact fifth hp hw vp parent inner clock wo below
  · exact sixth hp hw vp parent inner clock below

/-- The same neighbouring odd number is already paid in both remaining clocks. -/
theorem sibling_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v m H w : ℕ} (vp : 0<v) (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952) (inner : 3^29*v=1+4*m)
    (wo : Odd w) (clock : 9*m=1+2^H*w) (cases : H=2 ∨ H=4)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) : P (2*w+1) ↔ P 1 := by
  let B:=19+18432*s
  have parent : 2048*(2^40*v)=81*B+509 := by rw [←height]; dsimp only [B];ring
  rcases cases with rfl|rfl
  · obtain ⟨t,rep⟩:=physical height phase charge
    have vr : v%531441=497443 := by rw [rep,Nat.add_mod,Nat.mul_mod];norm_num
    have p:=TriplingLowerFirstSignedGrade.paid hp hw vr parent below
    have line : 9*(3^29*v)-5=2^3*(2*w+1) := by rw [inner];clear * -clock;omega
    rw [line] at p
    have hal:=stable hp 3 (2^3*(2*w+1))
    rw [shortcutFork_halvings] at hal
    exact hal.symm.trans p
  · have fee : 38*(2^29*v-1)<B := by
      apply lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.sub_le _ _))
      linarith only [parent,vp]
    have paid:=TriplingInitialInterval38.initial_interval hp hw below
      (show 0<2^29*v-1 by clear * -vp;omega) (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
    have d:=stable hp 29 (2^29*v-1)
    rw [adaptive_odd_shift 29 v vp,inner,show 1+4*m-1=2^2*m by clear * -m;omega] at d
    have h:=stable hp 2 (2^2*m)
    rw [shortcutFork_halvings] at h
    let t:=m/32
    have rep : m=9+32*t := by obtain ⟨b,hb⟩:=wo;dsimp [t];clear * -clock hb;omega
    clear_value t
    have wr : 2*w+1=11+2^2*(9*t) := by linarith only [clock,rep]
    have ml : shortcutStep^[5] m=26+81*t := by
      rw [show m=9+2^5*t from rep,shortcutIterate_add_pow,show shortcutStep^[5] 9=26 by decide,
          show shortcutSlope 5 9=81 by decide]
    have wl : shortcutStep^[2] (2*w+1)=26+81*t := by
      rw [wr,shortcutIterate_add_pow,show shortcutStep^[2] 11=26 by decide,
          show shortcutSlope 2 11=9 by decide];ring
    have one:=stable hp 5 m
    have two:=stable hp 2 (2*w+1)
    rw [ml] at one
    rw [wl] at two
    exact two.trans (one.symm.trans (h.symm.trans (d.symm.trans paid)))

/-- At height forty all that remains is one sibling comparison on the two
odd-part progressions. Its larger endpoint has already been paid at this parent. -/
theorem heightForty {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v : ℕ} (vp : 0<v) (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ↔
    ∀ m H w : ℕ, Odd m → 3^29*v=1+4*m → m%4=1 →
      Odd w → 9*m=1+2^H*w → (H=2 ∨ H=4) → (P w ↔ P (2*w+1)) := by
  rw [twoClocks hp hw vp height phase charge below]
  constructor
  · intro h m H w mo inner ph wo clock cases
    exact (h m H w mo inner ph wo clock cases).trans
      (sibling_paid hp hw vp height phase charge inner wo clock cases below).symm
  · intro h m H w mo inner ph wo clock cases
    exact (h m H w mo inner ph wo clock cases).trans
      (sibling_paid hp hw vp height phase charge inner wo clock cases below)

#print axioms heightForty
#print axioms sibling_paid
end CollatzConjecture.TriplingLowerFirstTwoClocks
