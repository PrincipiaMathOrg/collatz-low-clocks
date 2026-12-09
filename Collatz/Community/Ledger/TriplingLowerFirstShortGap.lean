import Collatz.Community.Ledger.TriplingLowerFirstPhysicalAgreement
import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail

namespace CollatzConjecture.TriplingLowerFirstShortGap
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem visits {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {w c p b Z : ℕ} (pos : 0 < b) (fac : c=2^p*b)
    (target : w+3=32*c) (gap : 3^(p+2)*b=4*Z+1) :
    (P (4*c-1) ↔ P Z) ∧ (P w ↔ P (9*Z+2)) := by
  have cp : 0<c := fac ▸ Nat.mul_pos (by positivity) pos
  have lo := label hp (adaptive_odd_shift (p+2) b pos)
  have hi := label hp (adaptive_odd_shift (p+3) b pos)
  have two : 2^(p+2)*b=4*c := by rw [fac,pow_add];ring
  have thr : 2^(p+3)*b=8*c := by rw [fac,pow_add];ring
  have tg : 3^(p+3)*b=3*(4*Z+1) := by rw [←gap,pow_succ (3:ℕ) (p+2)];ring
  rw [two,gap,show 4*Z+1-1=4*Z from Nat.add_sub_cancel _ _] at lo
  rw [thr,tg,show 3*(4*Z+1)-1=12*Z+2 by clear * -Z;omega] at hi
  have upper : shortcutStep^[2] (12*Z+2)=9*Z+2 := by
    rw [show 12*Z+2=2+2^2*(3*Z) by ring,shortcutIterate_add_pow,
      show shortcutStep^[2] 2=2 by decide,show shortcutSlope 2 2=3 by decide];ring
  have w0 : shortcutStep^[3] w=12*c-1 := by
    rw [show w=5+2^3*(4*c-1) by clear * -target cp;omega,shortcutIterate_add_pow,
      show shortcutStep^[3] 5=2 by decide,show shortcutSlope 3 5=3 by decide]
    clear * -cp;omega
  have c0 : shortcutStep^[1] (8*c-1)=12*c-1 := by
    rw [show 8*c-1=1+2^1*(4*c-1) by clear * -cp;omega,shortcutIterate_add_pow,
      show shortcutStep^[1] 1=2 by decide,show shortcutSlope 1 1=3 by decide]
    clear * -cp;omega
  exact ⟨lo.trans (label hp (shortcutFork_halvings 2 Z)),
    ((label hp w0).trans (label hp c0).symm).trans (hi.trans (label hp upper))⟩

/-- All three short-cofactor cases become the same gap-two comparison, with
the original parent, its actual induction budget, and a paid lower endpoint. -/
theorem parent_gap {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c p b Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (hard : w+1=6*(1+4*r)) (last : r%4=1) (cofactor : 4*c=3*r+1)
    (pos : 0<b) (fac : c=2^p*b) (gap : 3^(p+2)*b=4*Z+1)
    (below : TriplingAgreementBelowWith W P B) :
    (P Z ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P Z ↔ P (9*Z+2))) := by
  have base := TriplingLowerFirstShortCofactor.residual hp hw physical parent inner second hard below
  have eqc : (3*r+1)/4=c := by rw [←cofactor];exact Nat.mul_div_cancel_left _ (by decide)
  dsimp only at base
  rw [eqc] at base
  have fund := (base.2 last).2.2.1
  have tw : w+3=32*c := by linarith only [hard,cofactor]
  obtain ⟨lo,hi⟩ := visits hp pos fac tw gap
  have zp := lo.symm.trans fund
  refine ⟨zp,(TriplingLowerFirstPhysicalAgreement.parent_iff hp hw physical parent inner second below).trans ?_⟩
  exact ⟨fun h => zp.trans (hi.symm.trans h).symm,fun h => hi.trans (h.symm.trans zp)⟩

open private labels from Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail

private theorem growth {x y z s r : ℕ} (base : x*3^s+y≤z*4^s) (hr : s≤r) :
    x*3^r+y≤z*4^r := by
  induction r,hr using Nat.le_induction with
  | base => exact base
  | succ i _ ih =>
    simp only [pow_succ]
    nlinarith only [ih,Nat.zero_le y,Nat.zero_le (x*3^i)]

private theorem intervalPrice {N D a b s r q B : ℕ}
    (base : D*(38*a)*3^s+D*(38*b)≤N*4^s) (hr : s≤r) (hq : 0<q)
    (budget : N*4^r*q<D*B) : 38*(a*3^r*q+b)<B := by
  have scaled := Nat.mul_le_mul_right q (growth base hr)
  have unit := Nat.mul_le_mul_left (D*(38*b)) (show 1≤q from hq)
  have cmp : D*(38*(a*3^r*q+b))<D*B := by nlinarith only [scaled,unit,budget]
  by_contra! denied
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left D denied)) cmp

private theorem row {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {Z H q B N D e o : ℕ} (shape : Z=2^H*q)
    (hq : Odd q) (fee : N*Z<D*B) (height : (if H%2=0 then 2*e else 2*o+1)≤H)
    (evenBase : D*(38*6)*3^e+D*38≤N*4^e) (oddBase : D*(38*3)*3^o≤(2*N)*4^o)
    (below : TriplingAgreementBelowWith W P B) : P (9*Z+2)↔P 1 := by
  let r:=H/2
  let M:=3^r*q
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  by_cases evenH : H%2=0
  · have he : H=2*r := by dsimp only [r];omega
    have zr : Z=4^r*q := by rw [shape,he,pow_mul];rfl
    have hmin : e≤r := by rw [ite_eq_left evenH] at height;omega
    have small : 38*(6*3^r*q+1)<B := intervalPrice (b:=1) (by simpa using evenBase) hmin
      hq.pos (by simpa only [zr,Nat.mul_assoc] using fee)
    let m:=6*M+1
    have donor : P m↔P 1 := TriplingInitialInterval38.initial_interval hp hw below
      (by dsimp only [m];omega)
      ((show 38*m<B by simpa only [m,M,Nat.mul_assoc] using small).trans_le rank)
    have one : shortcutStep m=9*M+2 := by
      dsimp only [m];rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];omega
    rw [zr]
    exact (labels hp (shortcut_gapTwo_positiveEvenPeriods r q)).trans
      ((show P (9*M+2)↔P m by rw [←one];exact (hp m).symm).trans donor)
  · have ho : H=2*r+1 := by dsimp only [r];omega
    have zr : Z=4^r*(2*q) := by rw [shape,ho,pow_succ,pow_mul];ring
    have hmin : o≤r := by rw [ite_eq_right evenH] at height;omega
    have cost : (2*N)*4^r*q<D*B := by rw [zr] at fee;convert fee using 1;ring
    have small : 38*(3*3^r*q+0)<B := intervalPrice (b:=0) (by simpa using oddBase)
      hmin hq.pos cost
    have positive : 0<3*M := by dsimp only [M];have := hq.pos;positivity
    have donor : P (3*M)↔P 1 := TriplingInitialInterval38.initial_interval hp hw below positive
      ((show 38*(3*M)<B by simpa only [M,Nat.add_zero,Nat.mul_assoc] using small).trans_le rank)
    have oddM : Odd M := (show Odd (3:ℕ) by decide).pow.mul hq
    have meet : shortcutStep (9*M+1)=shortcutStep (3*M) := by
      obtain ⟨i,hi⟩:=oddM
      rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega),
        shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
      omega
    have half : shortcutStep (9*(3^r*(2*q))+2)=9*M+1 := by
      rw [show 9*(3^r*(2*q))+2=2*(9*M+1) by dsimp only [M];ring,
        shortcutStep,ite_eq_left (even_two_mul _)]
      omega
    have first := hp (9*(3^r*(2*q))+2)
    have second := hp (9*M+1)
    rw [half] at first
    rw [meet] at second
    rw [zr]
    exact (labels hp (shortcut_gapTwo_positiveEvenPeriods r (2*q))).trans
      (first.trans (second.trans ((hp (3*M)).symm.trans donor)))

/-- The three original parent prices pay the whole positive-cycle tail at
the displayed parity-dependent thresholds, for every odd cofactor. -/
private theorem positive_tail {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {Z H q B : ℕ} (shape : Z=2^H*q) (hq : Odd q)
    (rows : (51*Z<5*B ∧ (if H%2=0 then 22 else 13)≤H) ∨
      (34*Z<5*B ∧ (if H%2=0 then 26 else 17)≤H) ∨
      (9*Z<2*B ∧ (if H%2=0 then 28 else 19)≤H))
    (below : TriplingAgreementBelowWith W P B) : P (9*Z+2)↔P 1 := by
  rcases rows with ⟨fee,height⟩ | ⟨fee,height⟩ | ⟨fee,height⟩
  · exact row hp hw (e:=11) (o:=6) shape hq fee height (by decide) (by decide) below
  · exact row hp hw (e:=13) (o:=8) shape hq fee height (by decide) (by decide) below
  · exact row hp hw (e:=14) (o:=9) shape hq fee height (by decide) (by decide) below


private theorem price_rows {k v B c p b Z H : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (cv : 512*c=3^31*v+35)
    (fac : c=2^p*b) (gap : 3^(p+2)*b=4*Z+1)
    (height : (p=0 ∧ (if H%2=0 then 22 else 13)≤H) ∨
      (p=1 ∧ (if H%2=0 then 26 else 17)≤H) ∨
      (p=2 ∧ (if H%2=0 then 28 else 19)≤H)) :
    (51*Z<5*B ∧ (if H%2=0 then 22 else 13)≤H) ∨
    (34*Z<5*B ∧ (if H%2=0 then 26 else 17)≤H) ∨
    (9*Z<2*B ∧ (if H%2=0 then 28 else 19)≤H) := by
  have vp : 0<v := by rw [physical];positivity
  rcases height with ⟨rfl,j⟩ | ⟨rfl,j⟩ | ⟨rfl,j⟩
  · refine Or.inl ⟨?_,j⟩
    norm_num at fac gap;linarith only [parent,cv,vp,fac,gap,physical,Nat.zero_le k]
  · refine Or.inr (Or.inl ⟨?_,j⟩)
    norm_num at fac gap;linarith only [parent,cv,vp,fac,gap,physical,Nat.zero_le k]
  · refine Or.inr (Or.inr ⟨?_,j⟩)
    norm_num at fac gap;linarith only [parent,cv,vp,fac,gap,physical,Nat.zero_le k]

/-- A single gap comparison pays the original parent in all three source
classes. The cutoffs on its two-adic valuation are uniform in the odd part. -/
theorem paid_tail {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c p b Z H q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r))
    (last : r%4=1) (cofactor : 4*c=3*r+1) (pos : 0<b)
    (fac : c=2^p*b) (gap : 3^(p+2)*b=4*Z+1) (shape : Z=2^H*q) (odd : Odd q)
    (height : (p=0 ∧ (if H%2=0 then 22 else 13)≤H) ∨
      (p=1 ∧ (if H%2=0 then 26 else 17)≤H) ∨
      (p=2 ∧ (if H%2=0 then 28 else 19)≤H))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have cv : 512*c=3^31*v+35 := by linarith only [cofactor,inner,second,hard]
  have eq := parent_gap hp hw physical parent inner second hard last cofactor pos fac gap below
  exact eq.2.mpr (eq.1.trans (positive_tail hp hw shape odd
    (price_rows physical parent cv fac gap height) below).symm)

#print axioms parent_gap
#print axioms paid_tail
end CollatzConjecture.TriplingLowerFirstShortGap
