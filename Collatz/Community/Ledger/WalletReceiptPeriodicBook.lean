import Collatz.Community.Ledger.WalletReceiptNormalForm
namespace CollatzConjecture.WalletReceiptExactRows
open WalletPhysicalSlopeGap (corner trits shift)
open WalletReceiptParallel (coeff coeff_cap linear)
local notation "T" => shortcutStep
private theorem actual (x j : ℕ) :
    ∃e,2^j*T^[j] x=3^(shortcutOddCount j x)*x+e ∧ e≤3^j := by
  obtain ⟨e,eq,le⟩:=WalletRegularScalar.exact_overhead j x
  rw [shortcutSlope_eq_three_pow] at eq le
  let a:=shortcutOddCount j x
  have aj : a ≤ j:=shortcutOddCount_le ..
  have hi : 2^(j-a)*3^a≤3^j := by
    calc _ ≤ 3^(j-a)*3^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
         _ = _ := by rw [←pow_add,Nat.sub_add_cancel aj]
  change e+2^j≤2^(j-a)*3^a at le
  exact ⟨e,eq,(Nat.le_add_right e (2^j)).trans (le.trans hi)⟩
private theorem scale {n j H : ℕ} (ni : n ≤ H) (x : j ≤ 3^H) : 2^n*j ≤ 6^H := by
  rw [show 6^H=2^H*3^H by rw [←mul_pow];rfl]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ni) x

theorem exact_relation {B D i j H : ℕ} (both : Bool) (other : Bool) (bp : 0<B) (dp : 0<D)
    (ic : i ≤ H) (jc : j ≤ H) (hit : T^[i] (corner both B)=T^[j] (corner other D)) :
    let a:=shortcutOddCount i (corner both B); let b:=shortcutOddCount j (corner other D);
    ∃e ≤ 2*6^H,∃f ≤ 2*6^H,coeff both j a*B+e=coeff other i b*D+f := by
  intro a b
  obtain ⟨e,one,ec⟩:=actual (corner both B) i
  obtain ⟨f,two,fc⟩:=actual (corner other D) j
  change 2^i*T^[i] (corner both B)=3^a*corner both B+e at one
  change 2^j*T^[j] (corner other D)=3^b*corner other D+f at two
  have ai : a ≤ i:=shortcutOddCount_le ..
  have bj : b ≤ j:=shortcutOddCount_le ..
  have eq : 2^j*(3^a*(corner both B)+e)=2^i*(3^b*(corner other D)+f) := by rw [←one,←two,hit];ring
  have back (u : Bool) (x : ℕ) (pos : 0<x) : corner u x+shift u=3^(trits u)*x := by
    cases u <;> simp [corner,shift,trits] <;> omega
  have offset (u : Bool) {k s : ℕ} (kl : k ≤ H) (sl : s ≤ H) : 2^k*3^s*shift u ≤ 6^H := by
    have cap:=scale kl (Nat.pow_le_pow_right (by decide : 0<3) sl)
    cases u <;> simp_all [shift]
  have el:=scale jc (ec.trans (Nat.pow_le_pow_right (by decide) ic))
  have fr:=scale ic (fc.trans (Nat.pow_le_pow_right (by decide) jc))
  have u:=offset other ic (bj.trans jc)
  have v:=offset both jc (ai.trans ic)
  refine ⟨2^j*e+2^i*3^b*shift other,by omega,2^i*f+2^j*3^a*shift both,by omega,?_⟩
  unfold coeff;rw [pow_add,pow_add];calc
    _=2^j*(3^a*(corner both B)+e)+2^j*3^a*shift both+2^i*3^b*shift other := by
      have rew:=back both B bp;nlinarith only [congrArg (fun z=>2^j*3^a*z) rew]
    _=2^i*(3^b*((corner other D)+shift other)+f)+2^j*3^a*shift both := by rw [eq];ring
    _=_ := by rw [back other D dp];ring


def grade (u : Bool) (i x : ℕ) := shortcutOddCount i (corner u x)+trits u
def Both (u : Bool) (i j B D : ℕ) := T^[i] (corner u B)=T^[j] (corner false D) ∧
    T^[i] (corner (!u) B)=T^[j] (corner true D)

theorem ratio {i j H B D : ℕ} (u : Bool) (bp : 0<B) (dp : 0<D) (ic : i≤H) (jc : j≤H)
    (big : 36*(6^H)^2 < max B D) (hit : Both u i j B D) :
    3^(grade u i B)*3^(grade true j D)=3^(grade (!u) i B)*3^(grade false j D) := by
  let a:=shortcutOddCount i (corner u B)
  let b:=shortcutOddCount j (corner false D)
  let c:=shortcutOddCount i (corner (!u) B)
  let d:=shortcutOddCount j (corner true D)
  have ai : a ≤ i:=shortcutOddCount_le ..
  have bj : b ≤ j:=shortcutOddCount_le ..
  have ci : c ≤ i:=shortcutOddCount_le ..
  have dj : d ≤ j:=shortcutOddCount_le ..
  obtain ⟨e,ec,f,fc,eq1⟩:=exact_relation u false bp dp ic jc hit.1
  obtain ⟨l,lc,r,rc,eq2⟩:=exact_relation (!u) true bp dp ic jc hit.2
  change coeff u j a*B+e=coeff false i b*D+f at eq1
  change coeff (!u) j c*B+l=coeff true i d*D+r at eq2
  have target : coeff u j a*coeff true i d=coeff (!u) j c*coeff false i b := by
    by_contra ne
    have one:=linear eq1 eq2 (coeff_cap false ic (bj.trans jc)) (coeff_cap true ic (dj.trans jc)) ec fc lc rc ne
    have rev : coeff false i b*coeff (!u) j c≠coeff true i d*coeff u j a := by simpa only [Nat.mul_comm] using Ne.symm ne
    have two:=linear eq1.symm eq2.symm (coeff_cap u jc (ai.trans ic)) (coeff_cap (!u) jc (ci.trans ic)) fc ec rc lc rev
    exact (not_lt_of_ge (max_le one two)) big
  have eq : (2^j*2^i)*(3^(grade u i B)*3^(grade true j D))=(2^j*2^i)*(3^(grade (!u) i B)*3^(grade false j D)) := by
    unfold coeff at target;unfold grade;dsimp [a,b,c,d] at target
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using target
  exact Nat.eq_of_mul_eq_mul_left (by positivity) eq
#print axioms exact_relation
#print axioms ratio
end CollatzConjecture.WalletReceiptExactRows

namespace CollatzConjecture.WalletReceiptStep
open WalletPhysicalSlopeGap (corner trits)
open WalletReceiptExactRows (Both ratio)
local notation "T" => shortcutStep
def period (H m : ℕ) := m*6^H
def X (H m i : ℕ) := m*2^(H-i)*3^H
def Y (H m i a b : ℕ) := m*2^(H-i)*3^(H-b)*3^a

theorem address (u : Bool) (i x t : ℕ) (xp : 0<x) :
    corner u (x+2^i*t)=corner u x+2^i*(3^(trits u)*t) := by
  cases u
  · simp [corner,trits]
  · change 9*(x+2^i*t)-1=(9*x-1)+2^i*(9*t)
    rw [Nat.mul_add]
    have eq : 9*(2^i*t)=2^i*(9*t) := by ring
    omega

theorem grade_add (u : Bool) (i x t : ℕ) (xp : 0<x) : WalletReceiptExactRows.grade u i (x+2^i*t)=WalletReceiptExactRows.grade u i x := by
  unfold WalletReceiptExactRows.grade;rw [address u i x t xp,shortcutOddCount_add_pow]

theorem dynamic (u : Bool) (i x t : ℕ) (xp : 0<x) :
    T^[i] (corner u (x+2^i*t))=T^[i] (corner u x)+3^(WalletReceiptExactRows.grade u i x)*t := by
  rw [address u i x t xp,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
  unfold WalletReceiptExactRows.grade;rw [pow_add];ring

theorem period_eq {H i : ℕ} (m : ℕ) (ic : i ≤ H) : period H m=2^i*X H m i := by
  unfold period X
  rw [show (6:ℕ)^H=2^H*3^H by rw [←mul_pow];rfl,
    show (2:ℕ)^H=2^i*2^(H-i) by rw [←pow_add];congr 1;omega]
  ring

theorem rate {H b : ℕ} (m i a : ℕ) (bc : b ≤ H) : 3^a*X H m i=3^b*Y H m i a b := by
  unfold X Y;rw [show (3:ℕ)^H=3^b*3^(H-b) by rw [←pow_add];congr 1;omega];ring

theorem stock (H m i j a b : ℕ) : m ∣ 2^j*Y H m i a b := by
  exact ⟨2^j*2^(H-i)*3^(H-b)*3^a,by unfold Y;ring⟩

theorem paired {i j x y B D : ℕ} (u : Bool) (bp : 0<B) (dp : 0<D)
    (p : 3^(WalletReceiptExactRows.grade u i B)*3^(WalletReceiptExactRows.grade true j D)=3^(WalletReceiptExactRows.grade (!u) i B)*3^(WalletReceiptExactRows.grade false j D))
    (q : 3^(WalletReceiptExactRows.grade u i B)*x=3^(WalletReceiptExactRows.grade false j D)*y) :
    Both u i j B D ↔ Both u i j (B+2^i*x) (D+2^j*y) := by
  have other : 3^(WalletReceiptExactRows.grade (!u) i B)*x=3^(WalletReceiptExactRows.grade true j D)*y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3^(WalletReceiptExactRows.grade false j D) by positivity)
    calc _=(3^(WalletReceiptExactRows.grade (!u) i B)*3^(WalletReceiptExactRows.grade false j D))*x := by ring
         _=3^(WalletReceiptExactRows.grade true j D)*(3^(WalletReceiptExactRows.grade u i B)*x) := by rw [←p];ring
         _=_ := by rw [q];ring
  unfold Both
  rw [dynamic _ _ _ _ bp,dynamic _ _ _ _ dp,dynamic _ _ _ _ bp,dynamic _ _ _ _ dp,q,other]
  simp

theorem forward {H i j B D : ℕ} (u : Bool) (m : ℕ) (bp : 0<B) (dp : 0<D)
    (ic : i ≤ H) (jc : j ≤ H) (big : 36*(6^H)^2 < max B D) (hit : Both u i j B D) :
    let a:=WalletReceiptExactRows.grade u i B;let b:=WalletReceiptExactRows.grade false j D
    Both u i j (B+period H m) (D+2^j*Y H m i a b) := by
  intro a b
  have bd : b ≤ j := by dsimp [b,WalletReceiptExactRows.grade,trits];exact shortcutOddCount_le ..
  rw [period_eq m ic]
  exact (paired u bp dp (ratio u bp dp ic jc big hit) (rate m i a (bd.trans jc))).mp hit
#print axioms paired
#print axioms forward
end CollatzConjecture.WalletReceiptStep

namespace CollatzConjecture.WalletReceiptPrice
private theorem sign {k z x y : ℤ} (hx : |z|<x) (hy : |z|<y) :
    (0<k*x+z ↔ 0<k*y+z) ∧ (0≤k*x+z ↔ 0≤k*y+z) := by
  obtain ⟨xn,xp⟩:=abs_lt.mp hx
  obtain ⟨yn,yp⟩:=abs_lt.mp hy
  rcases lt_trichotomy k 0 with neg|e|pos
  · have ke : k≤-1 := by omega
    have a:=mul_le_mul_of_nonneg_right ke (show 0≤x by omega)
    have b:=mul_le_mul_of_nonneg_right ke (show 0≤y by omega)
    constructor <;> constructor <;> intro h <;> omega
  · simp [e]
  · have ke : 1≤k := by omega
    have a:=mul_le_mul_of_nonneg_right ke (show 0≤x by omega)
    have b:=mul_le_mul_of_nonneg_right ke (show 0≤y by omega)
    constructor <;> constructor <;> intro h <;> omega

theorem price {A C e f B D B' D' W : ℕ} (cp : 0<C) (ep : e≤W) (fp : f≤W)
    (one : A*B+e=C*D+f) (two : A*B'+e=C*D'+f) (p q : ℕ)
    (hi : p*W<B) (hi' : p*W<B') :
    (p*D<q*B ↔ p*D'<q*B') ∧ (p*D≤q*B ↔ p*D'≤q*B') := by
  let K:ℤ:=(q:ℤ)*C-(p:ℤ)*A
  let z:ℤ:=(p:ℤ)*((f:ℤ)-e)
  have pe : (p:ℤ)*e ≤ p*W := by exact_mod_cast Nat.mul_le_mul_left p ep
  have pf : (p:ℤ)*f ≤ p*W := by exact_mod_cast Nat.mul_le_mul_left p fp
  have zcap : |z| ≤ (p:ℤ)*W := by
    apply abs_le.mpr;dsimp [z];rw [mul_sub]
    constructor <;> linarith [show 0≤(p:ℤ)*e by positivity, show 0≤(p:ℤ)*f by positivity]
  have s:=sign (k:=K) (zcap.trans_lt (show (p:ℤ)*W<B by exact_mod_cast hi))
        (zcap.trans_lt (show (p:ℤ)*W<B' by exact_mod_cast hi'))
  have lin {x y : ℕ} (eq : A*x+e=C*y+f) :
      (C:ℤ)*((q:ℤ)*x-(p:ℤ)*y)=K*x+z := by
    have eq' : (A:ℤ)*x+e=(C:ℤ)*y+f := by exact_mod_cast eq
    dsimp [K,z];linear_combination (p:ℤ)*eq'
  rw [←lin one,←lin two] at s
  have pos : 0<(C:ℤ) := by exact_mod_cast cp
  simpa only [mul_pos_iff_of_pos_left pos,mul_nonneg_iff_of_pos_left pos,sub_pos,sub_nonneg,
    ←Nat.cast_mul, Nat.cast_lt, Nat.cast_le] using s

theorem shifted {A C e f B D X Y : ℕ} (eq : A*B+e=C*D+f) (rate : A*X=C*Y) :
    A*(B+X)+e=C*(D+Y)+f := by rw [Nat.mul_add,Nat.mul_add];omega

#print axioms price
end CollatzConjecture.WalletReceiptPrice

namespace CollatzConjecture.WalletReceiptSlide
open WalletPhysicalSlopeGap (corner trits)
open WalletReceiptExactRows (Both exact_relation ratio)
open WalletReceiptStep (X Y period)
local notation "g" => WalletReceiptExactRows.grade
local notation "T" => shortcutStep

def left (u : Bool) (i j B : ℕ) := 2^j*3^(g u i B)
def right (i j D : ℕ) := 2^i*3^(g false j D)
def change (u : Bool) (H m i j B D : ℕ) := 2^j*Y H m i (g u i B) (g false j D)
theorem right_cap {i j H : ℕ} (D : ℕ) (ic : i ≤ H) (jc : j ≤ H) : right i j D ≤ 9*6^H :=
  WalletReceiptParallel.coeff_cap false ic ((shortcutOddCount_le ..).trans jc)

theorem intercept {i j B D H : ℕ} (u : Bool) (bp : 0<B) (dp : 0<D)
    (ic : i ≤ H) (jc : j ≤ H) (hit : Both u i j B D) :
    ∃e ≤ 2*6^H, ∃f ≤ 2*6^H,left u i j B*B+e=right i j D*D+f :=
  exact_relation u false bp dp ic jc hit.1

theorem along {H i j : ℕ} (u : Bool) (m B D : ℕ) (ic : i ≤ H) (jc : j ≤ H) :
    left u i j B*period H m=right i j D*change u H m i j B D := by
  have bd : g false j D ≤ j := by unfold WalletReceiptExactRows.grade trits;simp;exact shortcutOddCount_le ..
  have e:=WalletReceiptStep.rate m i (g u i B) (bd.trans jc)
  rw [WalletReceiptStep.period_eq m ic]
  unfold left right change
  calc _ = (2^j*2^i)*(3^(g u i B)*X H m i) := by ring
       _ = _ := by rw [e];ring

theorem preimage {H i j B D c m : ℕ} (u : Bool) (dp : 0<D) (ic : i ≤ H) (jc : j ≤ H)
    (enough : (9*c+2)*6^H<B) (hit : Both u i j (B+period H m) D) :
    c+change u H m i j (B+period H m) D  ≤  D := by
  let b:=B+period H m
  have bp : 0<b := by dsimp [b];omega
  obtain ⟨e,ec,f,fc,h⟩:=intercept u bp dp ic jc hit
  let A:=left u i j b;let C:=right i j D;let z:=change u H m i j b D
  have Cpos : 0<C := by dsimp [C,right];positivity
  have Apos : 0<A := by dsimp [A,left];positivity
  have cc : C ≤ 9*6^H := right_cap D ic jc
  have cr : C*c ≤ (9*c)*6^H :=
    (Nat.mul_le_mul_right c cc).trans_eq (by ring)
  have base : C*c+f<A*B+e := by
    have lb:=Nat.le_mul_of_pos_left B Apos
    rw [Nat.add_mul] at enough
    omega
  have eq : A*(B+period H m)+e=C*D+f := h
  have rate : A*period H m=C*z := along u m _ _ ic jc
  rw [Nat.mul_add,rate] at eq
  have lt : C*(c+z) ≤ C*D := by rw [Nat.mul_add];omega
  exact Nat.le_of_mul_le_mul_left lt Cpos

theorem pull {H i j B D m D' : ℕ} (u : Bool) (bp : 0<B) (dp : 0<D) (dp' : 0<D')
    (ic : i ≤ H) (jc : j ≤ H) (big : 36*(6^H)^2 < max (B+period H m) D')
    (hit : Both u i j (B+period H m) D')
    (member : D'=D+change u H m i j (B+period H m) D') : Both u i j B D := by
  let x:=X H m i
  let b:=B+period H m
  let y:=Y H m i (g u i b) (g false j D')
  have fromB : b=B+2^i*x := by dsimp [b,x];rw [WalletReceiptStep.period_eq m ic]
  have fromD : D'=D+2^j*y := member
  have gb (v : Bool) : g v i b=g v i B := by rw [fromB,WalletReceiptStep.grade_add v i B x bp]
  have gd (v : Bool) : g v j D'=g v j D := by conv_lhs => rw [fromD,WalletReceiptStep.grade_add v j D y dp]
  have ratio' := ratio u (by dsimp [b];omega : 0<b) dp' ic jc big hit
  change 3^(g u i b)*3^(g true j D')=3^(g (!u) i b)*3^(g false j D') at ratio'
  rw [gb,gd,gb,gd] at ratio'
  have bd : g false j D ≤ j := by unfold WalletReceiptExactRows.grade trits;simp;exact shortcutOddCount_le ..
  have eq : 3^(g u i B)*x=3^(g false j D)*y := by
    dsimp only [x,y];rw [gb,gd];exact WalletReceiptStep.rate m i _ (bd.trans jc)
  apply (WalletReceiptStep.paired u bp dp ratio' eq).mpr
  change Both u i j b D' at hit
  conv at hit => rw [fromB,fromD]
  exact hit
#print axioms preimage
#print axioms pull
end CollatzConjecture.WalletReceiptSlide

namespace CollatzConjecture.WalletReceiptPeriod
open WalletPhysicalSlopeGap (corner)
open WalletReceiptStep (period)
open WalletReceiptExactRows (Both)
open WalletReceiptSlide (left right change)
local notation "T" => shortcutStep
def Window (p q P Q B D : ℕ) := p*D < q*B ∧ Q*B ≤ P*D
def Stock (c m D : ℕ) := ∃t,D=c+m*t
def Good (H c m p q P Q B : ℕ) := ∃D,Stock c m D ∧ Window p q P Q B D ∧
  ∃u : Bool,∃i ≤ H,∃j ≤ H,Both u i j B D
def bound (H c p P : ℕ) := 36*(6^H)^2+(9*c+2+2*p+2*P)*6^H

private theorem band {A C e f B D B' D' p q P Q W : ℕ} (cp : 0 < C) (ec : e ≤ W) (fc : f ≤ W)
    (h : A*B+e=C*D+f) (h' : A*B'+e=C*D'+f)
    (l : p*W < B) (u : P*W < B) (l' : p*W < B') (u' : P*W < B') :
    Window p q P Q B D ↔ Window p q P Q B' D' := by
  have lo:=(WalletReceiptPrice.price cp ec fc h h' p q l l').1
  have hi:=(WalletReceiptPrice.price cp ec fc h h' P Q u u').1
  unfold Window;rw [lo,←not_lt,hi,not_lt]

theorem periodic {H c m p q P Q B : ℕ} (cp : 0 < c) (mp : 0 < m) (large : bound H c p P < B) :
    Good H c m p q P Q B ↔ Good H c m p q P Q (B+period H m) := by
  let W:=(6:ℕ)^H
  have ex : 36*W^2+(9*c+2)*W+(2*p)*W+(2*P)*W < B := by
    unfold bound at large;dsimp [W];nlinarith only [large]
  have bp : 0 < B := by omega
  have bb : 0 < B+period H m := by omega
  have sz : 36*(6^H)^2 < B := by change 36*W^2 < B;omega
  have stockCap : (9*c+2)*6^H < B := by change (9*c+2)*W < B;omega
  have pl : p*(2*6^H) < B := by change p*(2*W) < B;rw [←Nat.mul_assoc,Nat.mul_comm p 2];omega
  have Pl : P*(2*6^H) < B := by change P*(2*W) < B;rw [←Nat.mul_assoc,Nat.mul_comm P 2];omega
  have pl' := pl.trans_le (Nat.le_add_right B (period H m))
  have Pl' := Pl.trans_le (Nat.le_add_right B (period H m))
  constructor
  · rintro ⟨D,⟨t,reg⟩,win,u,i,ic,j,jc,hit⟩
    have dp : 0 < D := by omega
    let z:=change u H m i j B D
    obtain ⟨k,step⟩:=WalletReceiptStep.stock H m i j _ _
    change z=m*k at step
    have plus : D+z=c+m*(t+k) := by rw [reg,step,Nat.mul_add];omega
    have cc : 0 < right i j D := by unfold right;positivity
    obtain ⟨e,ec,f,fc,eq⟩:=WalletReceiptSlide.intercept u bp dp ic jc hit
    have rate : left u i j B*period H m=right i j D*z := WalletReceiptSlide.along u m B D ic jc
    have eq' := WalletReceiptPrice.shifted eq rate
    have window := (band cc ec fc eq eq' pl Pl pl' Pl').mp win
    refine ⟨D+z,⟨t+k,plus⟩,window,u,i,ic,j,jc,?_⟩
    exact WalletReceiptStep.forward u m bp dp ic jc (sz.trans_le (le_max_left B D)) hit
  · rintro ⟨D',⟨t,reg⟩,win,u,i,ic,j,jc,hit⟩
    have dp' : 0 < D' := by omega
    let B':=B+period H m
    let z:=change u H m i j B' D'
    have cpos : c+z ≤ D' := WalletReceiptSlide.preimage u dp' ic jc stockCap hit
    let D:=D'-z
    have obs : D'=D+z := by dsimp [D];omega
    have cd : c ≤ D := by omega
    have dp : 0 < D := by omega
    obtain ⟨k,step⟩:=WalletReceiptStep.stock H m i j _ _
    change z=m*k at step
    have kto : k ≤ t := by exact Nat.le_of_mul_le_mul_left (show m*k ≤ m*t by omega) mp
    have split : m*(t-k)+m*k=m*t := by rw [←Nat.mul_add,Nat.sub_add_cancel kto]
    have reg' : D=c+m*(t-k) := by omega
    have cc : 0 < right i j D' := by unfold right;positivity
    obtain ⟨e,ec,f,fc,eq'⟩:=WalletReceiptSlide.intercept u bb dp' ic jc hit
    let A:=left u i j B';let C:=right i j D'
    have rate : A*period H m=C*z := WalletReceiptSlide.along u m B' D' ic jc
    change A*(B+period H m)+e=C*D'+f at eq'
    have eq : A*B+e=C*D+f := by
      have big : C*D'=C*D+C*z := by conv_lhs => rw [obs,Nat.mul_add]
      rw [Nat.mul_add,rate,big] at eq';omega
    have window := (band cc ec fc eq eq' pl Pl pl' Pl').mpr win
    refine ⟨D,⟨t-k,reg'⟩,window,u,i,ic,j,jc,?_⟩
    exact WalletReceiptSlide.pull u bp dp dp' ic jc (sz.trans_le ((Nat.le_add_right B _).trans (le_max_left _ _))) hit obs
#print axioms periodic
end CollatzConjecture.WalletReceiptPeriod

namespace CollatzConjecture.WalletReceiptFiniteMenu
open WalletPhysicalSlopeGap (corner)
open WalletReceiptStep (period)
open WalletReceiptExactRows (Both)
open WalletReceiptPeriod (Stock Window Good bound)
local notation "T" => shortcutStep
def Loose (H B D : ℕ) := ∃u : Bool,∃i ≤ H,∃j ≤ H,∃k ≤ H,∃l ≤ H,
  T^[i] (corner u B)=T^[j] (corner false D) ∧ T^[k] (corner (!u) B)=T^[l] (corner true D)
def PaidWindow (H c m p q P Q B : ℕ) := ∃D,Stock c m D ∧ Window p q P Q B D ∧ Loose H B D

theorem aligned {H B D : ℕ} (bp : 0 < B) (dp : 0 < D) (sz : 36*(6^H)^2 < max B D) :
    Loose H B D ↔ ∃u : Bool,∃i ≤ H,∃j ≤ H,Both u i j B D := by
  constructor
  · rintro ⟨u,i,ic,j,jc,k,kc,l,lc,lo,hi⟩
    cases u
    · obtain ⟨a,b⟩:=WalletReceiptClockPair.common false bp dp ic jc kc lc sz lo hi
      exact ⟨false,max i k,max_le ic kc,max j l,max_le jc lc,a,b⟩
    · obtain ⟨a,b⟩:=WalletReceiptClockPair.common true bp dp kc lc ic jc sz hi lo
      exact ⟨true,max k i,max_le kc ic,max l j,max_le lc jc,b,a⟩
  · rintro ⟨u,i,ic,j,jc,a,b⟩;exact ⟨u,i,ic,j,jc,i,ic,j,jc,a,b⟩

private theorem identify {H c m p q P Q B : ℕ} (cp : 0 < c) (large : bound H c p P < B) :
    PaidWindow H c m p q P Q B ↔ Good H c m p q P Q B := by
  have sz : 36*(6^H)^2 < B := (Nat.le_add_right ..).trans_lt large
  have bp : 0 < B := by omega
  constructor
  · rintro ⟨D,stock,window,yes⟩
    obtain ⟨t,reg⟩:=stock
    have dp : 0 < D := by omega
    exact ⟨D,⟨t,reg⟩,window,(aligned bp dp (sz.trans_le (le_max_left B D))).mp yes⟩
  · rintro ⟨D,stock,window,yes⟩
    obtain ⟨t,reg⟩:=stock
    have dp : 0 < D := by omega
    exact ⟨D,⟨t,reg⟩,window,(aligned bp dp (sz.trans_le (le_max_left B D))).mpr yes⟩

theorem periodic {H c m p q P Q B : ℕ} (cp : 0 < c) (mp : 0 < m) (large : bound H c p P < B) :
    PaidWindow H c m p q P Q B ↔ PaidWindow H c m p q P Q (B+period H m) :=
  (identify cp large).trans ((WalletReceiptPeriod.periodic cp mp large).trans
    (identify cp (large.trans_le (Nat.le_add_right B _))).symm)

theorem iterate {H c m p q P Q B : ℕ} (cp : 0 < c) (mp : 0 < m) (large : bound H c p P < B) (n : ℕ) :
    PaidWindow H c m p q P Q B ↔ PaidWindow H c m p q P Q (B+period H m*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (periodic cp mp (large.trans_le (Nat.le_add_right B _)))

theorem reduce {H c m p q P Q B : ℕ} (cp : 0 < c) (mp : 0 < m) (large : bound H c p P < B) :
    let start:=bound H c p P+1
    PaidWindow H c m p q P Q B ↔ PaidWindow H c m p q P Q (start+(B-start)%period H m) := by
  intro start
  have lb : start ≤ B := by dsimp [start];omega
  let r:=(B-start)%period H m
  have eq : start+r+period H m*((B-start)/period H m)=B := by
    rw [Nat.add_assoc];dsimp only [r];rw [Nat.mod_add_div];omega
  have l : bound H c p P < start+r := by dsimp [start];omega
  have w:=iterate (q:=q) (Q:=Q) cp mp l ((B-start)/period H m)
  rw [eq] at w;exact w.symm
#print axioms aligned
#print axioms periodic
#print axioms reduce
end CollatzConjecture.WalletReceiptFiniteMenu
