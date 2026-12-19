import Collatz.Community.Ledger.SmallDepthMixedCofactors

namespace CollatzConjecture.SmallDepthParentDyadic
open MersenneFiveWords (Form val normal)
open EvenCoverActualParent (W)
open TriplingNineStackedThree (Bottom residueRank residueMultiplier weight224)
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
open private prices base_eq base_ends from Collatz.Community.Ledger.SmallDepthMixedCofactors

set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096


def phase : Fin 4 → ℕ := ![145,217,193,201]
def family (r : Fin 4) : Fin 2 := if r.val<2 then 0 else 1
def parameter (r : Fin 4) (t : ℕ) : ℕ := phase r+256*t
private def restrict (r : Fin 4) (f : Form) : Form := (f.1+f.2*phase r,f.2*256)
def parent (r : Fin 4) : Form := restrict r (SmallDepthMixedCofactors.B (family r))
def D : Fin 4 → Form := ![
  (37033566665782139838824635,65281994259189975434133504),
  (55394127551179320429674683,65281994259189975434133504),
  (1050625521911223804539495755,1392682544196052809261514752),
  (1094146851417350454828918091,1392682544196052809261514752)]
def E : Fin 4 → Form := ![
  (26064226291481020631184850,45945471212278565681295936),
  (38986390069934367229049332,45945471212278565681295936),
  (311947158278992095981470674,413509240910507091131663424),
  (324869322057445442579335156,413509240910507091131663424)]
private def upper (f : Form) : Form := (9*f.1-1,9*f.2)
private def loD (r : Fin 4) : Form := if family r=0 then D r else upper (D r)
private def hiD (r : Fin 4) : Form := if family r=0 then upper (D r) else D r
private def lead (i : Fin 2) : Form := if i=0 then SmallDepthMixedCofactors.X i else SmallDepthMixedCofactors.G i
private def leftDClock (r : Fin 4) : ℕ := if family r=0 then 75 else 81
private def midDClock (r : Fin 4) : ℕ := if family r=0 then 14 else 0
private def midEClock (r : Fin 4) : ℕ := if r.val%2=0 then 4 else 3
private def restClock (r : Fin 4) : ℕ := if r.val%2=0 then 46 else 45
private def feeE (r : Fin 4) : ℕ := if r.val%2=0 then 243000 else 81000

private theorem restrict_eq (r : Fin 4) (t : ℕ) (f : Form) :
    val t (restrict r f)=val (parameter r t) f := by delta restrict parameter MersenneFiveWords.val; ring

theorem parent_eq (r : Fin 4) (t : ℕ) :
    val t (parent r)=val (parameter r t) (SmallDepthMixedCofactors.B (family r)) := restrict_eq r t _

private theorem upper_eq (f : Form) (h : 0<f.1) (t : ℕ) : val t (upper f)=9*val t f-1 := by
  delta upper MersenneFiveWords.val
  have p : 1≤9*f.1 := by omega
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem fee314_even {b : ℕ} (row : b%288=82) (even : (b/288)%2=0) :
    W b=243000*b := by
  have off224 : (82 : ℕ) ≠ 244 := by decide
  have off303 : b%144≠91 := by omega
  have not4 : ¬(4:ℕ) ∣ 46+162*(b/288) := by
    rintro ⟨k,eq⟩
    omega
  have not22 : ¬(2:ℕ)^22 ∣ 46+162*(b/288) := by
    intro hit
    exact not4 ((by decide : (4:ℕ) ∣ 2^22).trans hit)
  have notRaised : (3*(b/288))%12≠9 := by omega
  have bot : Bottom b := Or.inr (Or.inr row)
  have base := ThreeOriginalPrices.rank_bottom b bot
  delta EvenCoverActualParent.W ThreeLow224RankWindow.W ThreeExtendedSkipRank.W residueRank residueMultiplier weight224
  simp only [off224,off303,row,not4,not22,notRaised,bot,base,Nat.mul_one,ite_self,
    false_and,true_and,false_or,or_false,not_true_eq_false,not_false_eq_true,↓reduceIte]
  ring

private theorem fixed_mod (f : Form) (t m : ℕ) (flat : f.2%m=0) :
    val t f%m=f.1%m := by
  delta MersenneFiveWords.val
  rw [Nat.add_mod,Nat.mul_mod,flat,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

private theorem fixed_quot (f : Form) (t m : ℕ) (pos : 0 < m) (flat : f.2%m=0) :
    val t f / m = val t (f.1 / m,f.2 / m) := by
  have h := Nat.mod_add_div f.2 m
  rw [flat,Nat.zero_add] at h
  have times : f.2*t=m*((f.2/m)*t) := by rw [←Nat.mul_assoc,h]
  delta MersenneFiveWords.val
  rw [times,Nat.add_mul_div_left _ _ pos]

private theorem affine_lt {f g : Form} {a b : ℕ} (t : ℕ)
    (base : a*f.1<b*g.1) (span : a*f.2≤b*g.2) : a*val t f<b*val t g := by
  delta MersenneFiveWords.val
  simpa only [Nat.mul_add,Nat.mul_assoc] using
    Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t span)

private theorem d_normal (r : Fin 4) (t : ℕ) : normal (val t (D r)) := by
  have table := (by decide +kernel : ∀ w, (D w).1%144=91 ∧ (D w).2%144=0 ∧
    (3*(D w).1-1)%2^23≠0 ∧ (3*(D w).2)%2^23=0 ∧ ((D w).1/144)%8≠5 ∧ ((D w).2/144)%8=0) r
  obtain ⟨row,flat,not23,flat23,not5,flat8⟩:=table
  have pos : 0<(D r).1 := (by decide +kernel : ∀ w,0<(D w).1) r
  have upper3 : 3*val t (D r)-1=val t (3*(D r).1-1,3*(D r).2) := by
    delta MersenneFiveWords.val
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  have quot:=fixed_quot (D r) t 144 (by decide) flat
  refine Or.inr ⟨(fixed_mod _ _ _ flat).trans row,?_,?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero,upper3,fixed_mod _ _ _ flat23]
    exact not23
  · rw [quot,fixed_mod _ _ _ flat8]
    exact not5

private theorem e_shape (r : Fin 4) (t : ℕ) :
    if r.val%2=0 then val t (E r)%288=82 ∧ (val t (E r)/288)%2=0 else normal (val t (E r)) := by
  have flat : (E r).2%288=0 := (by decide +kernel : ∀ w,(E w).2%288=0) r
  have row:=fixed_mod (E r) t 288 flat
  have quot:=fixed_quot (E r) t 288 (by decide) flat
  by_cases even : r.val%2=0
  · rw [ite_eq_left even]
    have data := (by decide +kernel : ∀ w, w.val%2=0 →
      (E w).1%288=82 ∧ ((E w).1/288)%2=0 ∧ ((E w).2/288)%2=0) r even
    refine ⟨row.trans data.1,?_⟩
    rw [quot,fixed_mod _ _ _ data.2.2]
    exact data.2.1
  · rw [ite_eq_right even]
    have data := (by decide +kernel : ∀ w, w.val%2≠0 →
      (E w).1%288=244 ∧ ((E w).1/288)%6=4 ∧ ((E w).2/288)%6=0) r even
    have h : (val t (E r)/288)%6=4 := by
      rw [quot,fixed_mod _ _ _ data.2.2]
      exact data.2.1
    refine Or.inl ⟨row.trans data.1,?_,by omega⟩
    intro hit
    obtain ⟨j,eq⟩ := (by decide : (16:ℕ) ∣ 2^19).trans hit
    omega

private theorem validD (r : Fin 4) (t : ℕ) :
    normal (val t (D r)) ∧ 0<val t (D r) ∧ val t (D r)%9=1 ∧
    81000*val t (D r)<81000*val t (parent r) := by
  have data := (by decide +kernel : ∀ w,0<(D w).1 ∧ (D w).1%9=1 ∧ (D w).2%9=0 ∧
    81000*(D w).1<81000*(parent w).1 ∧ 81000*(D w).2≤81000*(parent w).2) r
  obtain ⟨pos,row,flat,lo,hi⟩:=data
  exact ⟨d_normal r t,by delta MersenneFiveWords.val; omega,
    (fixed_mod _ _ _ flat).trans row,affine_lt t lo hi⟩

private theorem validE (r : Fin 4) (t : ℕ) :
    (if r.val%2=0 then val t (E r)%288=82 ∧ (val t (E r)/288)%2=0 else normal (val t (E r))) ∧
      0<val t (E r) ∧ val t (E r)%9=1 ∧ feeE r*val t (E r)<81000*val t (parent r) := by
  have data := (by decide +kernel : ∀ w,0<(E w).1 ∧ (E w).1%9=1 ∧ (E w).2%9=0 ∧
    feeE w*(E w).1<81000*(parent w).1 ∧ feeE w*(E w).2≤81000*(parent w).2) r
  obtain ⟨pos,row,flat,lo,hi⟩:=data
  exact ⟨e_shape r t,by delta MersenneFiveWords.val; omega,
    (fixed_mod _ _ _ flat).trans row,affine_lt t lo hi⟩

private theorem start_fee (r : Fin 4) (t : ℕ) : W (val t (parent r))=81000*val t (parent r) := by
  rw [parent_eq]
  exact MersenneAdjacentPrice.exact_fee (prices (family r) (parameter r t)).1

private theorem fee_e (r : Fin 4) (t : ℕ) : W (val t (E r))=feeE r*val t (E r) := by
  have valid := (validE r t).1
  by_cases even : r.val%2=0
  · rw [ite_eq_left even] at valid
    simpa only [feeE,ite_eq_left even] using fee314_even valid.1 valid.2
  · rw [ite_eq_right even] at valid
    simpa only [feeE,ite_eq_right even] using MersenneAdjacentPrice.exact_fee valid

private theorem bank_rest {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (i : Fin 2) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (val z (SmallDepthMixedCofactors.B i))) :
    P (val z (SmallDepthMixedCofactors.X i)) ↔ P (val z (SmallDepthMixedCofactors.Rest i)) := by
  have chain:=MersenneFiveWords.chain inv (val z (SmallDepthMixedCofactors.K i)) (by
    intro f hf
    obtain ⟨nrm,pos,res,sm⟩:=MersenneFiveWords.tariff (val z (SmallDepthMixedCofactors.K i)) f hf
    have raw : val (val z (SmallDepthMixedCofactors.K i)) f<val z (SmallDepthMixedCofactors.B i) := by
      rw [←base_eq i z] at sm
      omega
    apply below _ pos res
    rw [MersenneAdjacentPrice.exact_fee nrm,MersenneAdjacentPrice.exact_fee (prices i z).1]
    omega)
  have ends:=base_ends i z
  rwa [ends.1,ends.2] at chain

private theorem hub {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (i : Fin 2) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (val z (SmallDepthMixedCofactors.B i))) :
    P (val z (lead i)) ↔ P (val z (SmallDepthMixedCofactors.Rest i)) := by
  have rest:=bank_rest inv i z below
  fin_cases i
  · exact rest
  have loc:=follow inv z (SmallDepthMixedCofactors.G 1) (SmallDepthMixedCofactors.Y 1) 18 0 (by decide +kernel)
  have gap:=SmallDepthMixedCofactors.purchased_gap inv 1 z below
  exact loc.trans (gap.symm.trans rest)

/-- Two cheaper donors connect each original parent through the certified depth-eight bank. -/
theorem parent_paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (r : Fin 4) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (val t (parent r))) :
    P (val t (parent r)) ↔ P (9*val t (parent r)-1) := by
  obtain ⟨dNormal,dp,dr,dl⟩:=validD r t
  obtain ⟨_,ep,er,el⟩:=validE r t
  have dcheap : W (val t (D r))<W (val t (parent r)) := by
    rw [MersenneAdjacentPrice.exact_fee dNormal,start_fee]
    exact dl
  have echeap : W (val t (E r))<W (val t (parent r)) := by rw [fee_e,start_fee]; exact el
  have dbuy:=below _ dp dr dcheap
  have ebuy:=below _ ep er echeap
  have posD : 0<(D r).1 := (by decide +kernel : ∀ w,0<(D w).1) r
  have posE : 0<(E r).1 := (by decide +kernel : ∀ w,0<(E w).1) r
  have posB : 0<(parent r).1 := (by decide +kernel : ∀ w,0<(parent w).1) r
  have dOrient : P (val t (loD r)) ↔ P (val t (hiD r)) := by
    by_cases case0 : family r=0
    · simpa only [loD,hiD,ite_eq_left case0,upper_eq _ posD] using dbuy
    · simpa only [loD,hiD,ite_eq_right case0,upper_eq _ posD] using dbuy.symm
  have p0:=follow inv t (loD r) (parent r) (leftDClock r) 66
    ((by decide +kernel : ∀ w,ok (loD w) (parent w) (leftDClock w) 66=true) r)
  have p1:=follow inv t (hiD r) (restrict r (lead (family r))) (midDClock r) 0
    ((by decide +kernel : ∀ w,ok (hiD w) (restrict w (lead (family w))) (midDClock w) 0=true) r)
  have p2:=follow inv t (E r) (restrict r (SmallDepthMixedCofactors.Rest (family r))) (midEClock r) (restClock r)
    ((by decide +kernel : ∀ w,ok (E w) (restrict w (SmallDepthMixedCofactors.Rest (family w))) (midEClock w) (restClock w)=true) r)
  have p3:=follow inv t (upper (E r)) (upper (parent r)) 0 66
    ((by decide +kernel : ∀ w,ok (upper (E w)) (upper (parent w)) 0 66=true) r)
  rw [upper_eq _ posE,upper_eq _ posB] at p3
  rw [restrict_eq] at p1 p2
  rw [parent_eq] at below
  exact p0.symm.trans (dOrient.trans (p1.trans ((hub inv (family r) (parameter r t) below).trans
    (p2.symm.trans (ebuy.trans p3)))))

/-- A computable root-payment test for the four new classes. -/
def covered (b : ℕ) : Bool := (List.finRange 4).any fun r => decide (b%(parent r).2=(parent r).1)

theorem pay_covered {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : covered b=true) (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  obtain ⟨r,_,raw⟩:=List.any_eq_true.mp hit
  have rem := of_decide_eq_true raw
  have form : b=val (b/(parent r).2) (parent r) := by
    have eq:=Nat.mod_add_div b (parent r).2
    rw [rem] at eq
    exact eq.symm
  have cash : TriplingAgreementBelowWith W P (val (b/(parent r).2) (parent r)) := by
    rwa [←form]
  simpa only [←form] using parent_paid inv r _ cash

#print axioms parent_paid
#print axioms pay_covered
end CollatzConjecture.SmallDepthParentDyadic
