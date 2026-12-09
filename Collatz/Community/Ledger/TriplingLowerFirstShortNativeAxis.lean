import Collatz.Community.Ledger.TriplingLowerFirstShortLowHeights

/-! The remaining short height-two comparison along its even native cofactor. -/

namespace CollatzConjecture.TriplingLowerFirstShortNativeAxis
open Function TriplingAffineRoute
open private coordinates ternary from Collatz.Community.Ledger.TriplingLowerFirstShortHeightFour
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem lightAxis {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {S : ℕ} (even16 : 16∣S) (trit : S%4782969=3300553) (short : ¬2^40∣S) : W S≤S := by
  have e : S%16=0 := Nat.mod_eq_zero_of_dvd even16
  have zero : S%1099511627776≠0 := fun h=>short (Nat.dvd_of_mod_eq_zero h)
  apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
  simp [extendedTriplingWeight,e,trit,zero,show S%8192≠2031 by omega,
    show S%1099511627776≠1099511627759 by omega,
    show S%1099511627776≠1099511627768 by omega,show S%1099511627776≠1099511627775 by omega]

private theorem grade {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {B c v q S : ℕ}
    (parent : 2048*(2^40*v)=81*B+509) (cv : 512*c=3^31*v+35)
    (gap : 9*c=16*q+1) (ss : S=9*q+1) (hq : Odd q) (below : TriplingAgreementBelowWith W P B) :
    P (S-1) ↔ P 1 := by
  have cp : c%32=9 := by obtain ⟨i,hi⟩:=hq;clear * -gap hi;omega
  let j:=c/32
  have cc : c=9+32*j := by rw [←cp];exact (Nat.mod_add_div _ _).symm
  have eq : S-1=value (45,162) j := by unfold value;clear * -ss cc gap;omega
  have gx : 3^31*v-1=value (4572,16384) j := by
    unfold value
    change 512*c=617673396283947*v+35 at cv
    change 617673396283947*v-1=4572+16384*j
    clear * -cc cv;omega
  have met:=link hp (4572,16384) (45,162) 14 1 (by decide +kernel) j
  rw [←eq,←gx] at met
  have vp : 0<v := by by_contra! h;obtain rfl:=Nat.eq_zero_of_le_zero h;norm_num at parent
  have xp : 0<2^31*v-1 := by change 0<2147483648*v-1;clear * -vp;omega
  have fee : 38*(2^31*v-1)<B := by
    have h := Nat.sub_le (2^31*v) 1
    linarith only [parent,h,vp]
  have low:=TriplingInitialInterval38.initial_interval hp hw below xp
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  exact met.symm.trans ((label hp (adaptive_odd_shift 31 v vp)).symm.trans low)

private theorem three {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {S J u : ℕ} (fac : S=2^J*u) (up : 0<u) :
    (P (S-1)↔P (3^J*u-1)) ∧
    (P (2*S-1)↔P (3*(3^J*u)-1)) ∧ (P (9*S-1)↔P (9*(3^J*u)-1)) := by
  refine ⟨fac ▸ label hp (adaptive_odd_shift J u up),?_,?_⟩
  · have e : 2*S=2^(J+1)*u := by rw [fac,pow_succ];ring
    have f : 3^(J+1)*u=3*(3^J*u) := by rw [pow_succ];ring
    rw [e,←f];exact label hp (adaptive_odd_shift (J+1) u up)
  · have e : 9*S=2^J*(9*u) := by rw [fac];ring
    have f : 3^J*(9*u)=9*(3^J*u) := by ring
    rw [e,←f];exact label hp (adaptive_odd_shift J (9*u) (by positivity))

private theorem axis {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c Z q S J u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r)) (last : r%4=1)
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (res : Z%64=28)
    (scale : Z=4*q) (ss : S=9*q+1) (fac : S=2^J*u) (odd : Odd u)
    (below : TriplingAgreementBelowWith W P B) :
    ((3^J*u)%4=1 → ((P B ↔ P (9*B-1)) ↔ (P S ↔ P (9*S-1)))) ∧
    ((3^J*u)%4≠1 → (P B ↔ P (9*B-1))) ∧
    (¬2^40∣S → (P S ↔ P (9*S-1))) := by
  have cv : 512*c=3^31*v+35 := by linarith only [inner,second,hard,cofactor]
  obtain ⟨zt,_⟩:=coordinates physical parent cv gap
  have qodd : Odd q := by rw [Nat.odd_iff];clear * -scale res;omega
  have es : 16∣S := by clear * -ss scale res;omega
  have ps : 0<S := by rw [ss];positivity
  have sfirst : 4*S=9*Z+4 := by rw [ss,scale];ring
  have size : 38*(S/16)<B := by
    have ub:=Nat.div_mul_le_self S 16
    linarith only [parent,cv,gap,sfirst,Nat.zero_le B,Nat.zero_le c,physical,Nat.zero_le k,ub]
  have sr : S%4782969=3300553 := by
    have zmod : Z≡ternary [MOD 4782969] := Nat.ModEq.of_dvd (by decide) zt
    change Z%4782969=404030 at zmod
    have a : Z%19131876=9969968 := by
      have zr : Z ≡ 9969968 [MOD 4] := by change Z%4=0;clear * -scale;omega
      have tr : Z ≡ 9969968 [MOD 4782969] := zmod
      exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 4782969)).mp ⟨zr,tr⟩
    clear * -a sfirst;omega
  have srank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have slow : P S↔P 1 := by
    have nn : 0<S/16 := Nat.div_pos (Nat.le_of_dvd ps es) (by decide)
    have paid:=TriplingInitialInterval38.initial_interval hp hw below nn (size.trans_le srank)
    have e : S=2^4*(S/16) := (Nat.mul_div_cancel' es).symm
    exact ((congrArg P e).to_iff.trans (label hp (shortcutFork_halvings 4 (S/16)))).trans paid
  have gpaid:=grade hp hw parent cv (by rw [scale] at gap;linarith only [gap]) ss qodd below
  have base:=TriplingLowerFirstShortGap.parent_gap hp hw physical parent inner second hard last cofactor
    (b:=c) (p:=0) (by clear * -gap;omega) (by simp) (by exact gap) below
  have hit : P (9*Z+2) ↔ P (2*S-1) := by
    have he : 9*Z+2=2^1*(2*S-1) := by clear * -sfirst ps;omega
    rw [he];exact label hp (shortcutFork_halvings 1 _)
  have atMid : (P B↔P (9*B-1)) ↔ (P (2*S-1)↔P 1) := by
    refine base.2.trans ⟨fun f=>hit.symm.trans (f.symm.trans base.1),
      fun f=>base.1.trans ((hit.trans f).symm)⟩
  obtain ⟨lo,mid,hi⟩:=three hp fac odd.pos
  refine ⟨?_,?_,?_⟩
  · intro one
    have hm : (3*(3^J*u))%4=3 := by rw [Nat.mul_mod,one]
    have t:=adaptive_free_phase hp hm
    rw [show 3*(3*(3^J*u))=9*(3^J*u) by ring] at t
    have h:=mid.trans (t.trans hi.symm)
    exact atMid.trans ⟨fun f=>slow.trans (f.symm.trans h),
      fun f=>h.trans (f.symm.trans slow)⟩
  · intro nope
    have o:=Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul odd : Odd (3^J*u))
    have two : (3^J*u)%4=3 := by clear * -o nope;omega
    exact atMid.mpr (mid.trans ((adaptive_free_phase hp two).symm.trans (lo.symm.trans gpaid)))
  · intro short
    have adm : S%9=1 := by rw [ss,Nat.add_mod,Nat.mul_mod];norm_num
    have cheap : S<B := by
      linarith only [parent,cv,gap,sfirst,physical,Nat.zero_le k]
    exact below S ps adm ((lightAxis hw es sr short).trans_lt (cheap.trans_le srank))

/-- Among short odd-cofactor gap bases divisible by four, a remaining parent
comparison must transfer to the indicated highly even admitted input. -/
theorem reduced {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c Z : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r)) (last : r%4=1)
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (four : 4∣Z)
    (below : TriplingAgreementBelowWith W P B) :
    (P B ↔ P (9*B-1)) ↔
      ∀ q J u : ℕ, Z=4*q → Z%64=28 → 9*q+1=2^J*u → Odd u → 2^40∣9*q+1 →
        (3^J*u)%4=1 → (P (9*q+1) ↔ P (9*(9*q+1)-1)) := by
  constructor
  · intro left q J u scale res fac odd _ one
    exact ((axis hp hw physical parent inner second hard last cofactor gap res scale rfl fac odd below).1 one).mp left
  · intro right
    by_cases res : Z%64=28
    · obtain ⟨q,scale⟩:=four
      obtain ⟨J,u,odd,fac⟩:=Nat.exists_eq_two_pow_mul_odd (by positivity : 9*q+1≠0)
      have a:=axis hp hw physical parent inner second hard last cofactor gap res scale rfl fac odd below
      by_cases one : (3^J*u)%4=1
      · apply (a.1 one).mpr
        by_cases deep : 2^40∣9*q+1
        · exact right q J u scale res fac odd deep one
        · exact a.2.2 deep
      · exact a.2.1 one
    · exact TriplingLowerFirstShortLowHeights.paid hp hw physical parent inner second hard last
        cofactor gap four res below

#print axioms reduced
end CollatzConjecture.TriplingLowerFirstShortNativeAxis
