import Collatz.Community.Ledger.MixedPhaseSixAlternateFull

/-! Two further physical donors for the original mixed parent `B = 2^a u - 12`,
`a = 806 + 54 s`, on two exponent progressions that the earlier Wide, Late, Joint and
Alternate families do not cover.

* `First`: `s = 12283630841597 + 43589824413696 t`, donor `C = (2^(a+19) u - 7352981)/3^12`
  (the same raw donor as `MixedPhaseSixAlternateDonor`, a different dyadic completion);
  the adjacent Mersenne pair `3^(a-4)u-1`, `3^(a-3)u-1` meets after 29 steps.
* `Second`: `s = 296792316124061 + 588462629584896 t`, donor
  `C = (2^(a+23) u - 106099607)/3^15`; `T^23(9C-1) = 9B-1`, `T^24 C = 2^(a-1)u-1`, and the
  ratio-27 pair `3^(a-4)u-1`, `3^(a-1)u-1` meets after 28 steps.

Both pay `Q(B)` from the original `Below_W` (and at the unchanged rank `R`), miss the
terminal tests at widths 17 and 21, and strictly shrink the open set of
`MixedPhaseSixAlternateFrontier.criterion`. -/

namespace CollatzConjecture.MixedPhaseSixTwoDonors
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open MixedThreeHelperRank (R)
open MixedPhaseSixContacts (exponent)
open MixedPhaseSixWide (source)
open PhaseSixDirectReplay (terminalTest)
open MixedPhaseSixJoint (terminalTestAt Contact)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit
open private same_word from Collatz.Community.Ledger.MixedPhaseSixContacts
open private unmodified_of_row from Collatz.Community.Ledger.MixedPhaseSixWide

set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

theorem unit_of {u M d : ℕ} (unit : u%M=1) (div : d∣M) (pos : 1<d) : u%d=1 := by
  rw [←Nat.mod_mod_of_dvd u div,unit,Nat.mod_eq_of_lt pos]

theorem modular {b e p d r : ℕ}
    (base : Nat.powMod b e d=r) (step : Nat.powMod b p d=1) (t : ℕ) :
    b^(e+p*t)%d=r := by
  have e0 : b^e%d=r := by rw [←Nat.powMod_def,base]
  have e1 : b^p ≡ 1 [MOD d] := by
    change b^p%d=1%d
    rw [←Nat.powMod_def,step]
    rw [←step,Nat.powMod_def,Nat.mod_mod]
  have shift : b^(e+p*t) ≡ b^e [MOD d] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using (Nat.ModEq.refl (b^e)).mul (e1.pow t)
  exact (show b^(e+p*t)%d=b^e%d from shift).trans e0

theorem adjust {x u M d : ℕ} (unit : u%M=1) (dvd : d∣M) (wide : 1<d) : (x*u)%d=x%d := by
  rw [Nat.mul_mod,unit_of unit dvd wide,Nat.mul_one,Nat.mod_mod]

theorem pow_split (b n m : ℕ) (le : m≤n) : (b:ℕ)^n=b^m*b^(n-m) := by
  rw [←pow_add,Nat.add_sub_of_le le]

/-! ## First donor -/
namespace First

def parameter (t : ℕ) := 12283630841597+43589824413696*t

def a (t : ℕ) := exponent (parameter t)

/-- `u ≡ 1 (mod 3^14 · 2^29)`. -/
def CofactorPhase (u : ℕ) := u%2567836929097728=1

def value (t u : ℕ) := 2^(a t)*u

def donor (t u : ℕ) := (524288*value t u-7352981)/531441

theorem formula (t : ℕ) : a t=663316065447044+2353850518339584*t := by
  unfold a exponent parameter
  ring

theorem chunk (t : ℕ) : (a t-9)/11=60301460495185+213986410758144*t ∧ (a t-9)%11=0 := by
  rw [formula]
  omega

private theorem chart (t u : ℕ) (unit : CofactorPhase u) :
    ∃ k : ℕ, value t u=1696864+8503056*k ∧ donor t u=1674011+8388608*k := by
  have e : a t-4=663316065447040+2353850518339584*t := by rw [formula]; omega
  have small : (2:ℕ)^(a t-4)*u%531441=106054 := by
    rw [adjust unit (by decide) (by decide),e]
    exact modular (by decide +kernel : Nat.powMod 2 663316065447040 531441=106054)
      (by decide +kernel : Nat.powMod 2 2353850518339584 531441=1) t
  let k := (2^(a t-4)*u)/531441
  have eq := Nat.mod_add_div ((2:ℕ)^(a t-4)*u) 531441
  rw [small] at eq
  have span : value t u=16*(2^(a t-4)*u) := by
    unfold value
    rw [pow_split 2 (a t) 4 (by have h:=formula t; omega)]
    ring
  change 106054+531441*k=2^(a t-4)*u at eq
  have shape : value t u=1696864+8503056*k := by rw [span,←eq]; omega
  have num : 524288*value t u-7352981=531441*(1674011+8388608*k) := by rw [shape]; omega
  exact ⟨k,shape,by unfold donor; rw [num,Nat.mul_div_cancel_left _ (by decide)]⟩

theorem transport_raw (t u : ℕ) (unit : CofactorPhase u) :
    shortcutStep^[23] (donor t u)=shortcutStep^[4] (9*source (a t) u-1) ∧
    shortcutStep^[22] (9*donor t u-1)=2^(a t-3)*u-1 := by
  obtain ⟨k,hX,hC⟩ := chart t u unit
  have hU : 9*source (a t) u-1=15271667+2^4*(4782969*k) := by
    change 9*(value t u-12)-1=_
    rw [hX]
    omega
  have hV : 9*donor t u-1=15066098+2^22*(18*k) := by rw [hC]; omega
  have pow : value t u=8*(2^(a t-3)*u) := by
    unfold value
    rw [pow_split 2 (a t) 3 (by have h:=formula t; omega)]
    ring
  have scaled : 2^(a t-3)*u-1=212107+1062882*k := by omega
  constructor
  · rw [hC,hU]
    have hit := same_word (i:=23) (j:=4) (x:=1674011) (y:=15271667)
      (k:=1) (l:=4782969) (u:=k) (by decide +kernel) (by decide +kernel)
    rw [show (2:ℕ)^23=8388608 by decide +kernel] at hit
    simpa only [Nat.one_mul] using hit
  · rw [hV,scaled,shortcutIterate_add_pow,
      show shortcutStep^[22] 15066098=212107 by decide +kernel,
      show shortcutSlope 22 15066098=59049 by decide +kernel]
    ring

private theorem address (t u : ℕ) (unit : CofactorPhase u) :
    524288*value t u%612220032=361824128 := by
  have once : 524288*value t u=(2:ℕ)^(a t+19)*u := by unfold value; rw [pow_add]; ring
  rw [once]
  have bi : (2:ℕ)^(a t+19)*u ≡ 361824128 [MOD 128] := by
    change (2:ℕ)^(a t+19)*u%128=0
    apply Nat.mod_eq_zero_of_dvd
    exact (Nat.pow_dvd_pow 2 (by omega : 7≤a t+19)).mul_right _
  have tri : (2:ℕ)^(a t+19)*u ≡ 361824128 [MOD 4782969] := by
    change (2:ℕ)^(a t+19)*u%4782969=3101453
    rw [adjust unit (by decide) (by decide),
      show a t+19=663316065447063+2353850518339584*t by rw [formula];omega]
    exact modular (by decide +kernel : Nat.powMod 2 663316065447063 4782969=3101453)
      (by decide +kernel : Nat.powMod 2 2353850518339584 4782969=1) t
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (128:ℕ).Coprime 4782969)).mp ⟨bi,tri⟩

theorem prices (t u : ℕ) (unit : CofactorPhase u) :
    0<donor t u ∧ donor t u%9=1 ∧ donor t u%1152=667 ∧ W (donor t u)=81000*donor t u ∧
      W (source (a t) u)=81000*source (a t) u ∧ donor t u<source (a t) u ∧
      W (donor t u)<W (source (a t) u) := by
  obtain ⟨k,hX,hC⟩ := chart t u unit
  have eq : 524288*value t u=531441*donor t u+7352981 := by rw [hX,hC]; omega
  have row : donor t u%1152=667 := by
    let y := (524288*value t u)/612220032
    have div := Nat.mod_add_div (524288*value t u) 612220032
    change (524288*value t u)%612220032+612220032*y=524288*value t u at div
    rw [address t u unit,eq] at div
    have align : 361824128+612220032*y=531441*(667+1152*y)+7352981 := by ring
    rw [align] at div
    have form := Nat.eq_of_mul_eq_mul_left (by decide : 0<(531441:ℕ)) (Nat.add_right_cancel div)
    rw [←form,Nat.add_mul_mod_self_left]
  have physical : donor t u < source (a t) u := by
    change donor t u<value t u-12
    rw [hC,hX]
    apply (Nat.lt_sub_iff_add_lt).mpr
    calc
      _ = 1674023+8388608*k := by ring
      _ < 1696864+8503056*k := Nat.add_lt_add_of_lt_of_le (by decide)
        (Nat.mul_le_mul_right k (by decide))
  have mod144 : donor t u%144=91 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 144∣1152),row]
  have mod128 : donor t u%128=27 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 128∣1152),row]
  have mod9 : donor t u%9=1 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 9∣1152),row]
  have pos : 0<donor t u := by
    rw [hC]
    exact Nat.add_pos_left (by decide) _
  have feeD := HeightTwoLiteralPrice.donor (Or.inl ⟨mod144,by rw [mod128];decide⟩)
  have phase := MixedPhaseSixWide.phase (parameter t) u
    (unit_of unit (by decide : 9∣2567836929097728) (by decide))
  have feeB : W (source (a t) u)=81000*source (a t) u := MixedPhaseSixWide.price_of_row phase.1
  refine ⟨pos,mod9,row,feeD,feeB,physical,?_⟩
  rw [feeD,feeB]
  exact Nat.mul_lt_mul_of_pos_left physical (by decide)

/-- The adjacent Mersenne pair meets after 29 steps (`3^(a-4) ≡ 171796993 mod 2^29`). -/
theorem adjacent (t u : ℕ) (unit : CofactorPhase u) :
    shortcutStep^[29] (3^(a t-4)*u-1)=shortcutStep^[29] (3^(a t-3)*u-1) := by
  have small : (3:ℕ)^(a t-4)*u%536870912=171796993 := by
    rw [adjust unit (by decide) (by decide),
      show a t-4=663316065447040+2353850518339584*t by rw [formula];omega]
    exact modular (by decide +kernel : Nat.powMod 3 663316065447040 536870912=171796993)
      (by decide +kernel : Nat.powMod 3 2353850518339584 536870912=1) t
  let k := (3^(a t-4)*u)/536870912
  have E := Nat.mod_add_div ((3:ℕ)^(a t-4)*u) 536870912
  rw [small] at E
  change 171796993+536870912*k=3^(a t-4)*u at E
  have higher : (3:ℕ)^(a t-3)*u=3*(3^(a t-4)*u) := by
    rw [show a t-3=(a t-4)+1 by have h:=formula t; omega,pow_succ]
    ring
  rw [higher,←E]
  have x : 171796993+536870912*k-1=171796992+2^29*(1*k) := by omega
  have y : 3*(171796993+536870912*k)-1=515390978+2^29*(3*k) := by omega
  rw [x,y]
  apply same_word <;> decide +kernel

private theorem transport_labels {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t u : ℕ) (unit : CofactorPhase u) (paid : Q P (donor t u)) :
    Q P (source (a t) u) := by
  have pos : 0<u := by
    have h:=unit_of unit (by decide : 9∣2567836929097728) (by decide); omega
  have fit : 5≤a t := by have h:=formula t;omega
  obtain ⟨one,two⟩ := transport_raw t u unit
  have left : P (source (a t) u) ↔ P (3^(a t-4)*u-1) :=
    transport (i:=a t) (j:=0) inv (MixedPhaseSixWide.source_lower fit pos)
  have right : P (9*donor t u-1) ↔ P (3^(a t-3)*u-1) := by
    have pair : shortcutStep^[(a t-3)+22] (9*donor t u-1)=3^(a t-3)*u-1 := by
      rw [iterate_add_apply,two,run _ _ pos]
    exact transport (i:=(a t-3)+22) (j:=0) inv pair
  have contact := transport inv (adjacent t u unit)
  exact left.trans (contact.trans (right.symm.trans (paid.symm.trans (transport inv one))))

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t u : ℕ) (unit : CofactorPhase u)
    (below : TriplingAgreementBelowWith W P (source (a t) u)) :
    Q P (source (a t) u) := by
  obtain ⟨pos,res,_,_,_,_,fee⟩ := prices t u unit
  exact transport_labels inv t u unit (below _ pos res fee)

theorem discounted {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t u : ℕ) (unit : CofactorPhase u)
    (below : TriplingAgreementBelowWith R P (source (a t) u)) :
    Q P (source (a t) u) := by
  obtain ⟨pos,res,_,_,_,_,fee⟩ := prices t u unit
  have phase := MixedPhaseSixWide.phase (parameter t) u
    (unit_of unit (by decide : 9∣2567836929097728) (by decide))
  have src : R (source (a t) u)=W (source (a t) u) :=
    MixedThreeHelperRank.unchanged (unmodified_of_row phase.1)
  have strict : R (donor t u)<R (source (a t) u) := by
    rw [src]
    exact (MixedThreeHelperRank.domination _).trans_lt fee
  exact transport_labels inv t u unit (below _ pos res strict)

/-- Terminal data `(r,z)=(0,183913)`: both former terminal tests (widths 17 and 21) fail. -/
theorem misses_terminal (t u : ℕ) (unit : CofactorPhase u) :
    ¬MixedPhaseSixDirect.Direct (parameter t) u ∧ ¬Contact 21 21 (parameter t) u := by
  let g := (a t-9)/11
  have e : 7*g+3=422110223466298+1497904875307008*t := by
    have h:=(chunk t).1; dsimp [g];omega
  have modZ : ((3:ℕ)^(7*g+3)*u)%2097152=183913 := by
    rw [adjust unit (by decide) (by decide),e]
    exact modular (by decide +kernel : Nat.powMod 3 422110223466298 2097152=183913)
      (by decide +kernel : Nat.powMod 3 1497904875307008 2097152=1) t
  have rr := (chunk t).2
  constructor
  · intro yes
    have h := yes.2.2
    change terminalTest ((a t-9)%11) (((3:ℕ)^(7*g+3)*u)%131072) at h
    rw [rr,←Nat.mod_mod_of_dvd _ (show (131072:ℕ)∣2097152 by decide),modZ] at h
    exact (show ¬terminalTest 0 (183913%131072) by unfold terminalTest; decide +kernel) h
  · intro yes
    have h := yes.2.2
    change terminalTestAt ((a t-9)%11) 21 (((3:ℕ)^(7*g+3)*u)%2097152) at h
    rw [rr,modZ] at h
    exact (show ¬terminalTestAt 0 21 183913 by unfold terminalTestAt; decide +kernel) h

end First

/-! ## Second donor -/
namespace Second

def parameter (t : ℕ) := 296792316124061+588462629584896*t

def a (t : ℕ) := exponent (parameter t)

/-- `u ≡ 1 (mod 3^17 · 2^28)`. -/
def CofactorPhase (u : ℕ) := u%34665798542819328=1

def value (t u : ℕ) := 2^(a t)*u

def donor (t u : ℕ) := (8388608*value t u-106099607)/14348907

theorem formula (t : ℕ) : a t=16026785070700100+31776981997584384*t := by
  unfold a exponent parameter
  ring

theorem chunk (t : ℕ) : (a t-9)/11=1456980460972735+2888816545234944*t ∧ (a t-9)%11=6 := by
  rw [formula]
  omega

private theorem chart (t u : ℕ) (unit : CofactorPhase u) :
    ∃ k : ℕ, value t u=34356064+229582512*k ∧ donor t u=20085115+134217728*k := by
  have e : a t-4=16026785070700096+31776981997584384*t := by rw [formula]; omega
  have small : (2:ℕ)^(a t-4)*u%14348907=2147254 := by
    rw [adjust unit (by decide) (by decide),e]
    exact modular (by decide +kernel : Nat.powMod 2 16026785070700096 14348907=2147254)
      (by decide +kernel : Nat.powMod 2 31776981997584384 14348907=1) t
  let k := (2^(a t-4)*u)/14348907
  have eq := Nat.mod_add_div ((2:ℕ)^(a t-4)*u) 14348907
  rw [small] at eq
  have span : value t u=16*(2^(a t-4)*u) := by
    unfold value
    rw [pow_split 2 (a t) 4 (by have h:=formula t; omega)]
    ring
  change 2147254+14348907*k=2^(a t-4)*u at eq
  have shape : value t u=34356064+229582512*k := by rw [span,←eq]; omega
  have num : 8388608*value t u-106099607=14348907*(20085115+134217728*k) := by
    rw [shape]; omega
  exact ⟨k,shape,by unfold donor; rw [num,Nat.mul_div_cancel_left _ (by decide)]⟩

theorem transport_raw (t u : ℕ) (unit : CofactorPhase u) :
    shortcutStep^[23] (9*donor t u-1)=9*source (a t) u-1 ∧
    shortcutStep^[24] (donor t u)=2^(a t-1)*u-1 := by
  obtain ⟨k,hX,hC⟩ := chart t u unit
  have hU : 9*source (a t) u-1=309204467+2^0*(2066242608*k) := by
    change 9*(value t u-12)-1=_
    rw [hX]
    omega
  have hV : 9*donor t u-1=180766034+2^23*(144*k) := by rw [hC]; omega
  have pow : value t u=2*(2^(a t-1)*u) := by
    unfold value
    rw [pow_split 2 (a t) 1 (by have h:=formula t; omega)]
    ring
  have scaled : 2^(a t-1)*u-1=17178031+114791256*k := by omega
  have hC' : donor t u=20085115+2^24*(8*k) := by rw [hC]; ring
  constructor
  · rw [hV,hU]
    have hit := same_word (i:=23) (j:=0) (x:=180766034) (y:=309204467)
      (k:=144) (l:=2066242608) (u:=k) (by decide +kernel) (by decide +kernel)
    simpa only [Function.iterate_zero, id_eq] using hit
  · rw [hC',scaled,shortcutIterate_add_pow,
      show shortcutStep^[24] 20085115=17178031 by decide +kernel,
      show shortcutSlope 24 20085115=14348907 by decide +kernel]
    ring

private theorem address (t u : ℕ) (unit : CofactorPhase u) :
    8388608*value t u%16529940864=5544335360 := by
  have once : 8388608*value t u=(2:ℕ)^(a t+23)*u := by unfold value; rw [pow_add]; ring
  rw [once]
  have bi : (2:ℕ)^(a t+23)*u ≡ 5544335360 [MOD 128] := by
    change (2:ℕ)^(a t+23)*u%128=0
    apply Nat.mod_eq_zero_of_dvd
    exact (Nat.pow_dvd_pow 2 (by omega : 7≤a t+23)).mul_right _
  have tri : (2:ℕ)^(a t+23)*u ≡ 5544335360 [MOD 129140163] := by
    change (2:ℕ)^(a t+23)*u%129140163=5544335360%129140163
    rw [adjust unit (by decide) (by decide),
      show a t+23=16026785070700123+31776981997584384*t by rw [formula];omega]
    exact modular (by decide +kernel : Nat.powMod 2 16026785070700123 129140163=5544335360%129140163)
      (by decide +kernel : Nat.powMod 2 31776981997584384 129140163=1) t
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (128:ℕ).Coprime 129140163)).mp ⟨bi,tri⟩

theorem prices (t u : ℕ) (unit : CofactorPhase u) :
    0<donor t u ∧ donor t u%9=1 ∧ donor t u%1152=379 ∧ W (donor t u)=81000*donor t u ∧
      W (source (a t) u)=81000*source (a t) u ∧ donor t u<source (a t) u ∧
      W (donor t u)<W (source (a t) u) := by
  obtain ⟨k,hX,hC⟩ := chart t u unit
  have eq : 8388608*value t u=14348907*donor t u+106099607 := by rw [hX,hC]; omega
  have row : donor t u%1152=379 := by
    let y := (8388608*value t u)/16529940864
    have div := Nat.mod_add_div (8388608*value t u) 16529940864
    change (8388608*value t u)%16529940864+16529940864*y=8388608*value t u at div
    rw [address t u unit,eq] at div
    have align : 5544335360+16529940864*y=14348907*(379+1152*y)+106099607 := by ring
    rw [align] at div
    have form := Nat.eq_of_mul_eq_mul_left (by decide : 0<(14348907:ℕ)) (Nat.add_right_cancel div)
    rw [←form,Nat.add_mul_mod_self_left]
  have physical : donor t u < source (a t) u := by
    change donor t u<value t u-12
    rw [hC,hX]
    apply (Nat.lt_sub_iff_add_lt).mpr
    calc
      _ = 20085127+134217728*k := by ring
      _ < 34356064+229582512*k := Nat.add_lt_add_of_lt_of_le (by decide)
        (Nat.mul_le_mul_right k (by decide))
  have mod144 : donor t u%144=91 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 144∣1152),row]
  have mod128 : donor t u%128=123 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 128∣1152),row]
  have mod9 : donor t u%9=1 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 9∣1152),row]
  have pos : 0<donor t u := by
    rw [hC]
    exact Nat.add_pos_left (by decide) _
  have feeD := HeightTwoLiteralPrice.donor (Or.inl ⟨mod144,by rw [mod128];decide⟩)
  have phase := MixedPhaseSixWide.phase (parameter t) u
    (unit_of unit (by decide : 9∣34665798542819328) (by decide))
  have feeB : W (source (a t) u)=81000*source (a t) u := MixedPhaseSixWide.price_of_row phase.1
  refine ⟨pos,mod9,row,feeD,feeB,physical,?_⟩
  rw [feeD,feeB]
  exact Nat.mul_lt_mul_of_pos_left physical (by decide)

/-- The ratio-27 Mersenne pair meets after 28 steps (`3^(a-4) ≡ 85898497 mod 2^28`). -/
theorem adjacent (t u : ℕ) (unit : CofactorPhase u) :
    shortcutStep^[28] (3^(a t-4)*u-1)=shortcutStep^[28] (3^(a t-1)*u-1) := by
  have small : (3:ℕ)^(a t-4)*u%268435456=85898497 := by
    rw [adjust unit (by decide) (by decide),
      show a t-4=16026785070700096+31776981997584384*t by rw [formula];omega]
    exact modular (by decide +kernel : Nat.powMod 3 16026785070700096 268435456=85898497)
      (by decide +kernel : Nat.powMod 3 31776981997584384 268435456=1) t
  let k := (3^(a t-4)*u)/268435456
  have E := Nat.mod_add_div ((3:ℕ)^(a t-4)*u) 268435456
  rw [small] at E
  change 85898497+268435456*k=3^(a t-4)*u at E
  have higher : (3:ℕ)^(a t-1)*u=27*(3^(a t-4)*u) := by
    rw [show a t-1=(a t-4)+3 by have h:=formula t; omega,pow_add]
    ring
  rw [higher,←E]
  have x : 85898497+268435456*k-1=85898496+2^28*(1*k) := by omega
  have y : 27*(85898497+268435456*k)-1=2319259418+2^28*(27*k) := by omega
  rw [x,y]
  apply same_word <;> decide +kernel

private theorem transport_labels {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t u : ℕ) (unit : CofactorPhase u) (paid : Q P (donor t u)) :
    Q P (source (a t) u) := by
  have pos : 0<u := by
    have h:=unit_of unit (by decide : 9∣34665798542819328) (by decide); omega
  have fit : 5≤a t := by have h:=formula t;omega
  obtain ⟨one,two⟩ := transport_raw t u unit
  have left : P (source (a t) u) ↔ P (3^(a t-4)*u-1) :=
    transport (i:=a t) (j:=0) inv (MixedPhaseSixWide.source_lower fit pos)
  have right : P (donor t u) ↔ P (3^(a t-1)*u-1) := by
    have pair : shortcutStep^[(a t-1)+24] (donor t u)=3^(a t-1)*u-1 := by
      rw [iterate_add_apply,two,run _ _ pos]
    exact transport (i:=(a t-1)+24) (j:=0) inv pair
  have nine : P (9*donor t u-1) ↔ P (9*source (a t) u-1) :=
    transport (i:=23) (j:=0) inv one
  have contact := transport inv (adjacent t u unit)
  exact left.trans (contact.trans (right.symm.trans (paid.trans nine)))

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t u : ℕ) (unit : CofactorPhase u)
    (below : TriplingAgreementBelowWith W P (source (a t) u)) :
    Q P (source (a t) u) := by
  obtain ⟨pos,res,_,_,_,_,fee⟩ := prices t u unit
  exact transport_labels inv t u unit (below _ pos res fee)

theorem discounted {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t u : ℕ) (unit : CofactorPhase u)
    (below : TriplingAgreementBelowWith R P (source (a t) u)) :
    Q P (source (a t) u) := by
  obtain ⟨pos,res,_,_,_,_,fee⟩ := prices t u unit
  have phase := MixedPhaseSixWide.phase (parameter t) u
    (unit_of unit (by decide : 9∣34665798542819328) (by decide))
  have src : R (source (a t) u)=W (source (a t) u) :=
    MixedThreeHelperRank.unchanged (unmodified_of_row phase.1)
  have strict : R (donor t u)<R (source (a t) u) := by
    rw [src]
    exact (MixedThreeHelperRank.domination _).trans_lt fee
  exact transport_labels inv t u unit (below _ pos res strict)

/-- Terminal data `(r,z)=(6,1061297)`: both former terminal tests (widths 17 and 21) fail. -/
theorem misses_terminal (t u : ℕ) (unit : CofactorPhase u) :
    ¬MixedPhaseSixDirect.Direct (parameter t) u ∧ ¬Contact 21 21 (parameter t) u := by
  let g := (a t-9)/11
  have e : 7*g+3=10198863226809148+20221715816644608*t := by
    have h:=(chunk t).1; dsimp [g];omega
  have modZ : ((3:ℕ)^(7*g+3)*u)%2097152=1061297 := by
    rw [adjust unit (by decide) (by decide),e]
    exact modular (by decide +kernel : Nat.powMod 3 10198863226809148 2097152=1061297)
      (by decide +kernel : Nat.powMod 3 20221715816644608 2097152=1) t
  have rr := (chunk t).2
  constructor
  · intro yes
    have h := yes.2.2
    change terminalTest ((a t-9)%11) (((3:ℕ)^(7*g+3)*u)%131072) at h
    rw [rr,←Nat.mod_mod_of_dvd _ (show (131072:ℕ)∣2097152 by decide),modZ] at h
    exact (show ¬terminalTest 6 (1061297%131072) by unfold terminalTest; decide +kernel) h
  · intro yes
    have h := yes.2.2
    change terminalTestAt ((a t-9)%11) 21 (((3:ℕ)^(7*g+3)*u)%2097152) at h
    rw [rr,modZ] at h
    exact (show ¬terminalTestAt 6 21 1061297 by unfold terminalTestAt; decide +kernel) h

end Second

end CollatzConjecture.MixedPhaseSixTwoDonors

namespace CollatzConjecture.MixedPhaseSixTwoDonorFrontier
open Function Finset TriplingNineStackedThree
open MixedThreeHelperRank (R Discount Bundle)
open MixedPhaseSixContacts (exponent)
open MixedPhaseSixWide (source)
open MixedPhaseSixJoint (Contact)
open MixedPhaseSixTwoDonors (unit_of)
open ExactGateIndependentCriterion (frontier Obligation)
open ExactEvenGateCriterion (accepts)
open private identify from Collatz.Community.Ledger.MixedPhaseSixLateFull
open private pay_new from Collatz.Community.Ledger.MixedPhaseSixAlternateFull
open private shape from Collatz.Community.Ledger.MixedPhaseSixWide
open private Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxHeartbeats 2400000

/-- The two new families of original parents. -/
def Fresh (B : ℕ) : Prop :=
  (∃ t u : ℕ, MixedPhaseSixTwoDonors.First.CofactorPhase u ∧
      source (exponent (MixedPhaseSixTwoDonors.First.parameter t)) u=B) ∨
  (∃ t u : ℕ, MixedPhaseSixTwoDonors.Second.CofactorPhase u ∧
      source (exponent (MixedPhaseSixTwoDonors.Second.parameter t)) u=B)

def Covered (B : ℕ) : Prop := MixedPhaseSixAlternateFrontier.Covered B ∨ Fresh B

private theorem odd_of_mod {u d : ℕ} (eq : u%d=1) (even : 2∣d) : u%2=1 := by
  have reduce := Nat.mod_mod_of_dvd u even
  rw [eq] at reduce
  exact reduce.symm

/-- A parent `source (exponent s) u` (odd `u`) whose exponent parameter avoids the 17 old
cells, the 11 late cells and the alternate progression, and which misses both terminal
tests, lies outside every earlier cover. -/
theorem outside {s u : ℕ} (pu : 0<u) (odd : u%2=1)
    (old : ∀ i : Fin 17, (MixedPhaseSixContacts.cell i).seed%180224≠s%180224)
    (late : ∀ i : Fin 11, (MixedPhaseSixLateContacts.cell i).seed%11534336≠s%11534336)
    (alt : s%681091006464≠314425999382)
    (missD : ¬MixedPhaseSixDirect.Direct s u) (missJ : ¬Contact 21 21 s u) :
    ¬MixedPhaseSixAlternateFrontier.Covered (source (exponent s) u) := by
  change ¬((MixedPhaseSixJoint.Covered _ ∨ MixedPhaseSixLateCriterion.Late _) ∨
    MixedPhaseSixAlternateFrontier.Alternate _)
  rintro ((((wide | ⟨s',v,pv,_,test,eq⟩) | ⟨s',v,pv,_,test,eq⟩) | ⟨i,w,v,phase,eq⟩) |
    ⟨t,v,unit,eq⟩)
  · obtain ⟨i,w,v,pv,phase,eq⟩ := wide
    have parity := odd_of_mod (show v%1179648=1 from phase) (by decide)
    have e := (identify pu pv odd parity eq.symm).1
    apply old i
    rw [e]
    show _ = ((MixedPhaseSixContacts.cell i).seed+180224*w)%180224
    omega
  · obtain ⟨rfl,rfl⟩ := identify pu pv odd test.1 eq.symm
    exact missD test
  · obtain ⟨rfl,rfl⟩ := identify pu pv odd test.1 eq.symm
    exact missJ test
  · have parity := odd_of_mod (show v%75497472=1 from phase) (by decide)
    have pv : 0<v := by omega
    have e := (identify pu pv odd parity eq.symm).1
    apply late i
    rw [e]
    show _ = ((MixedPhaseSixLateContacts.cell i).seed+11534336*w)%11534336
    omega
  · have parity := odd_of_mod (show v%10030613004288=1 from unit) (by decide)
    have pv : 0<v := by omega
    have e := (identify pu pv odd parity eq.symm).1
    apply alt
    rw [e]
    show (314425999382+681091006464*t)%681091006464=_
    omega

theorem outside_first (t u : ℕ) (unit : MixedPhaseSixTwoDonors.First.CofactorPhase u) :
    ¬MixedPhaseSixAlternateFrontier.Covered
      (source (exponent (MixedPhaseSixTwoDonors.First.parameter t)) u) := by
  have odd := unit_of unit (by decide : 2∣2567836929097728) (by decide)
  have m1 : MixedPhaseSixTwoDonors.First.parameter t%180224=44797 := by
    unfold MixedPhaseSixTwoDonors.First.parameter; omega
  have m2 : MixedPhaseSixTwoDonors.First.parameter t%11534336=1306365 := by
    unfold MixedPhaseSixTwoDonors.First.parameter; omega
  obtain ⟨d,j⟩ := MixedPhaseSixTwoDonors.First.misses_terminal t u unit
  refine outside (by omega) odd ?_ ?_ ?_ d j
  · rw [m1]; intro i; fin_cases i <;> decide +kernel
  · rw [m2]; intro i; fin_cases i <;> decide +kernel
  · unfold MixedPhaseSixTwoDonors.First.parameter; omega

theorem outside_second (t u : ℕ) (unit : MixedPhaseSixTwoDonors.Second.CofactorPhase u) :
    ¬MixedPhaseSixAlternateFrontier.Covered
      (source (exponent (MixedPhaseSixTwoDonors.Second.parameter t)) u) := by
  have odd := unit_of unit (by decide : 2∣34665798542819328) (by decide)
  have m1 : MixedPhaseSixTwoDonors.Second.parameter t%180224=88989 := by
    unfold MixedPhaseSixTwoDonors.Second.parameter; omega
  have m2 : MixedPhaseSixTwoDonors.Second.parameter t%11534336=9640861 := by
    unfold MixedPhaseSixTwoDonors.Second.parameter; omega
  obtain ⟨d,j⟩ := MixedPhaseSixTwoDonors.Second.misses_terminal t u unit
  refine outside (by omega) odd ?_ ?_ ?_ d j
  · rw [m1]; intro i; fin_cases i <;> decide +kernel
  · rw [m2]; intro i; fin_cases i <;> decide +kernel
  · unfold MixedPhaseSixTwoDonors.Second.parameter; omega

/-- Witnesses: for every `t` the strict survivor band holds a member of the first family
that every earlier criterion left open. -/
def cofactor (t : ℕ) : ℕ :=
  1+4782969*2^(4*((exponent (MixedPhaseSixTwoDonors.First.parameter t)-9)/11)-24)

theorem witnesses (t : ℕ) :
    let B := source (exponent (MixedPhaseSixTwoDonors.First.parameter t)) (cofactor t)
    Fresh B ∧ ¬MixedPhaseSixAlternateFrontier.Covered B ∧
    (∀ k, B=244+288*k → ¬2^19∣56+72*k) ∧ ¬Bundle B ∧ accepts B=false ∧
    ¬HeightThreeTernaryTrade.Bought B ∧ (frontier B).Nonempty := by
  let h := 4*((exponent (MixedPhaseSixTwoDonors.First.parameter t)-9)/11)-2
  let y := (2:ℕ)^(h-22)
  have big : 51≤h := by
    dsimp [h,exponent,MixedPhaseSixTwoDonors.First.parameter];omega
  have eq : cofactor t=1+4782969*y := by
    have arith : 4*((exponent (MixedPhaseSixTwoDonors.First.parameter t)-9)/11)-24=h-22 := by
      dsimp [h];omega
    unfold cofactor y
    rw [arith]
  have low : (2:ℕ)^h=4194304*y := calc
    _ = 2^(22+(h-22)) := congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)
    _ = _ := by rw [pow_add];rfl
  have up : (2:ℕ)^(4*((exponent (MixedPhaseSixTwoDonors.First.parameter t)-9)/11)-1)=8388608*y := by
    rw [show 4*((exponent (MixedPhaseSixTwoDonors.First.parameter t)-9)/11)-1=h+1 by
      dsimp [h];omega,pow_succ,low]
    ring
  have yn : 0<y := Nat.two_pow_pos _
  have div : 2567836929097728∣4782969*y := by
    change 4782969*2^29∣4782969*2^(h-22)
    exact Nat.mul_dvd_mul_left 4782969 (Nat.pow_dvd_pow 2 (by omega))
  have conf : MixedPhaseSixTwoDonors.First.CofactorPhase (cofactor t) := by
    unfold MixedPhaseSixTwoDonors.First.CofactorPhase
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
  have mod9 := unit_of conf (by decide : 9∣2567836929097728) (by decide)
  have odd := unit_of conf (by decide : 2∣2567836929097728) (by decide)
  have lo : (2:ℕ)^h<cofactor t := by omega
  have hi : cofactor t<2^(4*((exponent (MixedPhaseSixTwoDonors.First.parameter t)-9)/11)-1) := by
    omega
  exact ⟨Or.inl ⟨t,_,conf,rfl⟩,outside_first t _ conf,
    MixedPhaseSixDirect.range_open _ _ mod9 odd lo hi⟩

theorem cofinal (X : ℕ) : ∃ B, X<B ∧ Fresh B ∧
    ¬MixedPhaseSixAlternateFrontier.Covered B ∧ (frontier B).Nonempty := by
  let t := X
  let a := exponent (MixedPhaseSixTwoDonors.First.parameter t)
  let u := cofactor t
  have big : X+12≤a := by dsimp [a,exponent,MixedPhaseSixTwoDonors.First.parameter,t]; omega
  have power : a<(2:ℕ)^a := Nat.lt_two_pow_self
  have pos : 0<u := by dsimp [u,cofactor]; omega
  have up : (2:ℕ)^a≤2^a*u := Nat.le_mul_of_pos_right _ pos
  have addr : source a u+12=2^a*u := shape (by omega) pos
  obtain ⟨fresh,old,_,_,_,_,nonempty⟩ := witnesses t
  exact ⟨source a u,by omega,fresh,old,nonempty⟩

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    ¬Covered (244+288*k) → TriplingAgreementBelowWith R P (244+288*k) →
    Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem strengthens {P : ℕ→Prop} (old : MixedPhaseSixAlternateFrontier.Remaining P) :
    Remaining P :=
  ⟨fun k high no ternary bundle missing => old.1 k high no ternary bundle
      (fun existed => missing (Or.inl existed)),old.2.1,old.2.2⟩

private theorem pay_fresh {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {B : ℕ}
    (yes : Covered B) (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
  rcases yes with former|⟨t,u,unit,eq⟩|⟨t,u,unit,eq⟩
  · exact pay_new inv former below
  · rw [←eq] at below ⊢
    exact MixedPhaseSixTwoDonors.First.discounted inv t u unit below
  · rw [←eq] at below ⊢
    exact MixedPhaseSixTwoDonors.Second.discounted inv t u unit below

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · exact fun all => strengthens ((MixedPhaseSixAlternateFrontier.criterion inv).mp all)
  intro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B → Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact ExactGateTypedCriterion.paid inv bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact IndependentParentFrontier.bottom ExactGateIndependentCriterion.refines inv bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  refine ⟨?_,fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩
  intro k high _ tb mix below
  by_cases covered : Covered (244+288*k)
  · exact pay_fresh inv covered below
  exact discharge (Or.inl (by omega)) (fun no => p224 k high no tb mix covered) below

end CollatzConjecture.MixedPhaseSixTwoDonorFrontier
