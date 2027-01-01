import Collatz.Community.Ledger.PureStrongHandoffBook
import Collatz.Community.Ledger.PureOriginalClassPayments

namespace CollatzConjecture.PureConsecutiveReturn
open Function PurePackedSteps MixedLateSquare TriplingNineStackedThree
open EvenCoverActualParent PureOriginalClassLift

set_option exponentiation.threshold 200000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000
set_option linter.unusedVariables false

def strongShort (t : ℕ) : Prop :=
  ∃ i j, i≤5*exponent t ∧ j≤2*exponent t ∧ PureCurrentCylinder.receipt t i j

/-- Check one short physical upper return and two full-price endpoints. -/
def test (t p m n : ℕ) : Bool :=
  let a := exponent t
  let g := grade t
  let u := 3^(7*g+6)-17
  let x := steps m (3^(11*g+5)-1)
  let y := steps n u
  let v := steps p u
  decide (9*(8*p)≤a ∧ 8*m≤4*a ∧ 8*n≤a ∧ 0<v ∧
    196609*v<81000*source t ∧ 0<x ∧ 0<y ∧
    2^500*x<source t ∧ 2^500*y<source t)

private theorem originalFeeBound : PureExitCertificates.rate*196609≤81000*(2:ℕ)^500 := by
  decide +kernel

theorem certify (t p m n : ℕ) (h : test t p m n=true) :
    strongShort t ∧ PureExitCertificates.Certified t := by
  unfold test at h
  obtain ⟨ph,ml,nl,vp,pv,xp,yp,xs,ys⟩:=of_decide_eq_true h
  have money (z : ℕ) (hz : 2^500*z<source t) :
      PureExitCertificates.rate*196609*z<81000*source t := calc
    _ ≤ (81000*2^500)*z := Nat.mul_le_mul_right z originalFeeBound
    _ = 81000*(2^500*z) := Nat.mul_assoc ..
    _ < _ := Nat.mul_lt_mul_of_pos_left hz (by decide)
  refine ⟨⟨8*m+exponent t,8*n+exponent t,by omega,by omega,?_⟩, PureExitCertificates.make t (8*p) (8*m) (8*n)
    _ _ _ (steps_eq _ _).symm (steps_eq _ _).symm (steps_eq _ _).symm
    ⟨ph,ml,nl,vp,pv,xp,money _ xs,yp,money _ ys⟩⟩
  obtain ⟨l,u⟩ := MixedLateMargins.exit (grade t)
  change shortcutStep^[exponent t] (source t)=_ at l
  change shortcutStep^[exponent t] (9*source t-1)=_ at u
  unfold PureCurrentCylinder.receipt
  rw [iterate_add_apply,iterate_add_apply,l,u,←steps_eq,←steps_eq]
  exact ⟨xs,ys⟩

theorem currentUniform (t : ℕ) (cert : strongShort t) :
    ∃ i j, i≤5*MixedLateSquare.exponent t ∧ j≤2*MixedLateSquare.exponent t ∧ ∀ q : ℕ,
      let b:=MixedLateSquare.source t+2^(5*MixedLateSquare.exponent t)*(576*q)
      2^500*shortcutStep^[i] b<b ∧ 2^500*shortcutStep^[j] (9*b-1)<b := by
  obtain ⟨i,j,l,r,cert⟩:=cert
  let a:=MixedLateSquare.exponent t
  let h:=max i j
  have span : h≤5*a := max_le l (r.trans (by unfold a;omega))
  refine ⟨i,j,l,r,?_⟩
  intro q
  have paid:=PureCurrentCylinder.prices cert (2^(5*a-h)*(576*q))
  have sh : (2:ℕ)^(5*a)*(576*q)=2^h*(2^(5*a-h)*(576*q)) := by
    rw [←Nat.mul_assoc (2^h) (2^(5*a-h)) (576*q),←pow_add,Nat.add_sub_of_le span]
  change 2^500*shortcutStep^[i] (MixedLateSquare.source t+2^(5*a)*(576*q))<_ ∧
    2^500*shortcutStep^[j] (9*(MixedLateSquare.source t+2^(5*a)*(576*q))-1)<_
  rw [sh];exact paid

open TriplingNineStackedThree
open private label positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

/-- The current-rank Below at each actual caller pays both strong intervals. -/
theorem currentPay (t q : ℕ) (cert : strongShort t) {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) :
    let b:=MixedLateSquare.source t+2^(5*MixedLateSquare.exponent t)*(576*q)
    TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b ↔ P (9*b-1)) := by
  let b:=MixedLateSquare.source t+2^(5*MixedLateSquare.exponent t)*(576*q)
  change TriplingAgreementBelowWith ThreeHeightSixRank.W P b → _
  intro below
  have shape : b=244+576*(PureCurrentIndices.centre t+2^(5*MixedLateSquare.exponent t)*q) := by
    unfold b;rw [PureCurrentIndices.shape t];ring
  have bot : Bottom b := Or.inl (by rw [shape];omega)
  have pos : 0<b := by rw [shape];omega
  obtain ⟨i,j,_,_,p⟩:=currentUniform t cert
  obtain ⟨l,r⟩:=p q
  have finish (k x : ℕ) (xp : 0<x) (price : 2^500*shortcutStep^[k] x<b) : P x ↔ P 1 :=
    (label inv k x).trans (HeightThreeCurrentWallet.wallet inv bot below (positive k x xp) price)
  exact (finish i b pos l).trans (finish j (9*b-1) (by omega) r).symm


theorem originalUniform (t : ℕ) (cert : PureExitCertificates.Certified t) :
    ∃ p i j, 9*p≤exponent t ∧ i≤5*exponent t ∧ j≤2*exponent t ∧ ∀ q,
    let b:=originalClass t q
    196609*shortcutStep^[p+exponent t] (9*b-1)<81000*b ∧
      fee*shortcutStep^[i] b<81000*b ∧ fee*shortcutStep^[j] (9*b-1)<81000*b := by
  obtain ⟨p,i,j,hp,hl,hu,_,phys,_,low,_,high⟩:=cert
  let a:=exponent t
  let b:=source t
  have large : 6≤a := by unfold a exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have sh:=PureCurrentIndices.shape t
  have bg : 1<b := by unfold b;rw [sh];omega
  have il : i+a≤5*a := by change i≤4*a at hl;omega
  have ju : j+a≤2*a := by change j≤a at hu;omega
  refine ⟨p,i+a,j+a,hp,il,ju,?_⟩
  intro q
  have upper (k F : ℕ) (early : 6≤k) (endClock : k≤5*a)
      (cash : F*shortcutStep^[k] (9*b-1)<81000*b) :
      F*shortcutStep^[k] (9*originalClass t q-1)<81000*originalClass t q := by
    change F*shortcutStep^[k] (9*source t-1)<81000*source t at cash
    rw [sh] at cash
    unfold originalClass;rw [sh]
    exact HeightThreePhysicalLift.lift_upper (PureCurrentIndices.centre t) k (5*a)
      F 81000 (576*q) early endClock cash
  have l:=affine (F:=fee) (G:=81000) (d:=1) (b:=b) (x:=b) il bg (by decide) (by omega) (gap low) (576*q)
  rw [one_mul] at l
  exact ⟨upper (p+a) _ (by omega) (by change 9*p≤a at hp;omega) phys,l,
    upper (j+a) _ (by omega) (by omega) high⟩

theorem originalPay (t q : ℕ) (cert : PureExitCertificates.Certified t) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (originalClass t q)) :
    P (originalClass t q) ↔ P (9*originalClass t q-1) := by
  let b:=originalClass t q
  have bg : 0<b := by unfold b originalClass;rw [PureCurrentIndices.shape t];omega
  obtain ⟨i,j,_,_,l,r⟩:=clocks cert q
  have label (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have finish (k x : ℕ) (pos : 0<x) (cash : fee*shortcutStep^[k] x<81000*b) : P x ↔ P 1 := by
    let z:=shortcutStep^[k] x
    have pz : 0<z := by
      have h:=PureExitOdds.lower k x
      have p:0<3^PureExitOdds.odds k x*x := by positivity
      by_contra! h0;change shortcutStep^[k] x≤0 at h0
      rw [Nat.eq_zero_of_le_zero h0,Nat.mul_zero] at h;omega
    apply (label k x).trans
    apply wallet inv below pz
    intro f fit
    rw [ExactEvenGatePrice.price,PureOriginalClassPayments.original_price]
    have h:=Nat.mul_le_mul_left ExactEvenGatePrice.rate fit.le
    exact h.trans_lt (by
      rw [←Nat.mul_assoc]
      change fee*z<81000*b
      exact cash)
  exact (finish i b bg l).trans (finish j (9*b-1) (by omega) r).symm


#print axioms certify
#print axioms currentPay
#print axioms originalPay
end CollatzConjecture.PureConsecutiveReturn

namespace CollatzConjecture.PureConsecutiveReturnBook
open PureConsecutiveReturn

private theorem row0 : strongShort 192 ∧ PureExitCertificates.Certified 192 := certify 192 72 4945 332 (by decide +kernel)
private theorem row1 : strongShort 193 ∧ PureExitCertificates.Certified 193 := certify 193 73 5139 378 (by decide +kernel)
private theorem row2 : strongShort 194 ∧ PureExitCertificates.Certified 194 := certify 194 66 5084 358 (by decide +kernel)
private theorem row3 : strongShort 195 ∧ PureExitCertificates.Certified 195 := certify 195 58 5324 338 (by decide +kernel)
private theorem row4 : strongShort 196 ∧ PureExitCertificates.Certified 196 := certify 196 71 5274 385 (by decide +kernel)
private theorem row5 : strongShort 197 ∧ PureExitCertificates.Certified 197 := certify 197 77 5189 373 (by decide +kernel)
private theorem row6 : strongShort 198 ∧ PureExitCertificates.Certified 198 := certify 198 61 5143 348 (by decide +kernel)
private theorem row7 : strongShort 199 ∧ PureExitCertificates.Certified 199 := certify 199 88 5097 360 (by decide +kernel)
private theorem row8 : strongShort 200 ∧ PureExitCertificates.Certified 200 := certify 200 84 5056 375 (by decide +kernel)
private theorem row9 : strongShort 201 ∧ PureExitCertificates.Certified 201 := certify 201 73 5028 334 (by decide +kernel)
private theorem row10 : strongShort 202 ∧ PureExitCertificates.Certified 202 := certify 202 67 5233 356 (by decide +kernel)
private theorem row11 : strongShort 203 ∧ PureExitCertificates.Certified 203 := certify 203 80 5189 362 (by decide +kernel)
private theorem row12 : strongShort 204 ∧ PureExitCertificates.Certified 204 := certify 204 66 5203 388 (by decide +kernel)
private theorem row13 : strongShort 205 ∧ PureExitCertificates.Certified 205 := certify 205 85 5163 384 (by decide +kernel)
private theorem row14 : strongShort 206 ∧ PureExitCertificates.Certified 206 := certify 206 79 5121 364 (by decide +kernel)
private theorem row15 : strongShort 207 ∧ PureExitCertificates.Certified 207 := certify 207 77 5333 366 (by decide +kernel)
private theorem row16 : strongShort 208 ∧ PureExitCertificates.Certified 208 := certify 208 87 5297 384 (by decide +kernel)
private theorem row17 : strongShort 209 ∧ PureExitCertificates.Certified 209 := certify 209 53 5552 347 (by decide +kernel)
private theorem row18 : strongShort 210 ∧ PureExitCertificates.Certified 210 := certify 210 72 5512 392 (by decide +kernel)
private theorem row19 : strongShort 211 ∧ PureExitCertificates.Certified 211 := certify 211 69 5466 364 (by decide +kernel)
private theorem row20 : strongShort 212 ∧ PureExitCertificates.Certified 212 := certify 212 75 5534 387 (by decide +kernel)
private theorem row21 : strongShort 213 ∧ PureExitCertificates.Certified 213 := certify 213 67 5641 355 (by decide +kernel)
private theorem row22 : strongShort 214 ∧ PureExitCertificates.Certified 214 := certify 214 54 5597 324 (by decide +kernel)
private theorem row23 : strongShort 215 ∧ PureExitCertificates.Certified 215 := certify 215 53 5558 348 (by decide +kernel)
private theorem row24 : strongShort 216 ∧ PureExitCertificates.Certified 216 := certify 216 90 5719 376 (by decide +kernel)
private theorem row25 : strongShort 217 ∧ PureExitCertificates.Certified 217 := certify 217 105 5679 386 (by decide +kernel)
private theorem row26 : strongShort 218 ∧ PureExitCertificates.Certified 218 := certify 218 85 5649 368 (by decide +kernel)
private theorem row27 : strongShort 219 ∧ PureExitCertificates.Certified 219 := certify 219 69 5679 343 (by decide +kernel)
private theorem row28 : strongShort 220 ∧ PureExitCertificates.Certified 220 := certify 220 70 5640 372 (by decide +kernel)
private theorem row29 : strongShort 221 ∧ PureExitCertificates.Certified 221 := certify 221 92 5730 434 (by decide +kernel)
private theorem row30 : strongShort 222 ∧ PureExitCertificates.Certified 222 := certify 222 89 5683 430 (by decide +kernel)
private theorem row31 : strongShort 223 ∧ PureExitCertificates.Certified 223 := certify 223 83 5632 402 (by decide +kernel)
private theorem row32 : strongShort 224 ∧ PureExitCertificates.Certified 224 := certify 224 91 5824 408 (by decide +kernel)
private theorem row33 : strongShort 225 ∧ PureExitCertificates.Certified 225 := certify 225 89 6078 370 (by decide +kernel)
private theorem row34 : strongShort 226 ∧ PureExitCertificates.Certified 226 := certify 226 96 5854 394 (by decide +kernel)
private theorem row35 : strongShort 227 ∧ PureExitCertificates.Certified 227 := certify 227 77 5824 380 (by decide +kernel)
private theorem row36 : strongShort 228 ∧ PureExitCertificates.Certified 228 := certify 228 99 5792 413 (by decide +kernel)
private theorem row37 : strongShort 229 ∧ PureExitCertificates.Certified 229 := certify 229 84 5962 390 (by decide +kernel)
private theorem row38 : strongShort 230 ∧ PureExitCertificates.Certified 230 := certify 230 80 5973 351 (by decide +kernel)
private theorem row39 : strongShort 231 ∧ PureExitCertificates.Certified 231 := certify 231 73 5924 372 (by decide +kernel)
private theorem row40 : strongShort 232 ∧ PureExitCertificates.Certified 232 := certify 232 98 6025 378 (by decide +kernel)
private theorem row41 : strongShort 233 ∧ PureExitCertificates.Certified 233 := certify 233 88 6232 408 (by decide +kernel)
private theorem row42 : strongShort 234 ∧ PureExitCertificates.Certified 234 := certify 234 132 6198 481 (by decide +kernel)
private theorem row43 : strongShort 235 ∧ PureExitCertificates.Certified 235 := certify 235 67 6138 428 (by decide +kernel)
private theorem row44 : strongShort 236 ∧ PureExitCertificates.Certified 236 := certify 236 118 6222 427 (by decide +kernel)
private theorem row45 : strongShort 237 ∧ PureExitCertificates.Certified 237 := certify 237 84 6184 406 (by decide +kernel)
private theorem row46 : strongShort 238 ∧ PureExitCertificates.Certified 238 := certify 238 89 6141 371 (by decide +kernel)
private theorem row47 : strongShort 239 ∧ PureExitCertificates.Certified 239 := certify 239 98 6102 419 (by decide +kernel)

private theorem table (i : Fin 48) : strongShort (192+i.val) ∧ PureExitCertificates.Certified (192+i.val) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47

theorem certificates (t : ℕ) (lo : 192≤t) (hi : t<240) :
    strongShort t ∧ PureExitCertificates.Certified t := by
  have h := table ⟨t-192,by omega⟩
  change strongShort (192+(t-192)) ∧ PureExitCertificates.Certified (192+(t-192)) at h
  rwa [Nat.add_sub_of_le lo] at h

#print axioms certificates
end CollatzConjecture.PureConsecutiveReturnBook
