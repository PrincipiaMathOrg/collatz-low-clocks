import Collatz.Community.Ledger.WeightedCentreFixedWordBatchNow
import Collatz.Community.Ledger.WeightedCentreCompatibleSeedPhaseNow

namespace CollatzConjecture.WeightedCentreThirdFastRawNow
open Function
open WeightedCentreFixedWordBatchNow (batch)
open WeightedCentreCompatibleSeedPhaseNow (prescribed_count)
open PreparedDebtConstructiveNow (S)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- The literal negative fixed point -1, transported through positive
integer inputs. This is not an assertion about negative orbit convergence. -/
private theorem fixed_batch (n v : ℕ) (hv : 0<v) :
    shortcutStep^[n] (2^n*v-1)=3^n*v-1 ∧
    shortcutOddCount n (2^n*v-1)=n := by
  have hb : (1:ℕ)<2^([true] : List Bool).length := by decide
  have hs : S [true]+2^([true] : List Bool).length*1=3^([true] : List Bool).count true*1 := by decide
  have hle : (2:ℕ)^([true] : List Bool).length≤3^([true] : List Bool).count true := by decide
  simpa using batch [true] 1 hb hs hle n v hv

private theorem short_batch (n v : ℕ) (hv : 0<v) :
    shortcutStep^[3*n] (2^(3*n)*v-7)=3^(2*n)*v-7 ∧
    shortcutOddCount (3*n) (2^(3*n)*v-7)=2*n := by
  let w : List Bool := [true,false,true]
  have hb : (7:ℕ)<2^w.length := by decide
  have hs : S w+2^w.length*7=3^w.count true*7 := by decide
  have hle : (2:ℕ)^w.length≤3^w.count true := by decide
  simpa [w] using batch w 7 hb hs hle n v hv

private theorem half_two (x : ℕ) : shortcutStep (2*x)=x := by
  have hm : (2*x)%2=0 := by omega
  have he := two_mul_shortcutStep_of_mod_two_eq_zero hm
  omega

private theorem split_pow (R h v : ℕ) (hh : h≤R) :
    (3:ℕ)^h*(3^(R-h)*v)=3^R*v := by
  rw [←mul_assoc,←pow_add,show h+(R-h)=R by omega]

private theorem large_odd (h v b : ℕ) (hh : 0<h) (hv : 0<v)
    (hb : b%2=1) (hbsize : 2*b+1≤(2:ℕ)^h) (hbpos : 0<b) :
    let X := (2:ℕ)^h*v-b
    X+b=2^h*v ∧ b<X ∧ 1<X ∧ X%2=1 := by
  dsimp only
  have hle : 2^h≤(2:ℕ)^h*v := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^h) (by omega : 1≤v)
  have he : (2:ℕ)∣2^h*v := by
    rw [show h=(h-1)+1 by omega,pow_succ]
    exact ⟨2^(h-1)*v,by ring⟩
  have hm := Nat.mod_eq_zero_of_dvd he
  have hsum : 2^h*v-b+b=2^h*v := by omega
  rw [←hsum] at hm
  exact ⟨hsum,by omega,by omega,by omega⟩

/-- Exact short forward prefix of the frozen ten-bit equal seed.
The physical input x=32z+24 has first five bits EEEOO; y has first bit O. -/
theorem forward (z : ℕ) :
    shortcutStep^[5] (32*z+24)=9*z+8 ∧ shortcutOddCount 5 (32*z+24)=2 ∧
    shortcutStep (32*z+27)=48*z+41 ∧ shortcutOddCount 1 (32*z+27)=1 := by
  let w : List Bool := [false,false,false,true,true]
  have e : 3^w.count true*(32*z+24)+S w=2^w.length*(9*z+8) := by
    change 9*(32*z+24)+40=32*(9*z+8)
    ring
  have u : 3^([true] : List Bool).count true*(32*z+27)+S [true]=
      2^([true] : List Bool).length*(48*z+41) := by
    change 3*(32*z+27)+1=2*(48*z+41)
    ring
  exact ⟨shortcutIterate_of_prescribedWord e,prescribed_count e,
    shortcutIterate_of_prescribedWord u,prescribed_count u⟩

/-- New third-child raw centre -9/2 from known positive forward prefixes.
Original clock J+5 and counts p+2 / p+4. After the two forward prefixes
and even dilution, the shared affine centres are 9Z-1 and 3Z-7.
Both literal inverse batches require only 3^R | Z. -/
theorem third_fast (z n u R v J p B : ℕ)
    (hn : 2≤n) (hu : 2≤u) (hRn : n≤R+2) (hRu : 2*u≤R+1)
    (hv : 0<v) (phase : 2*(32*z+24)+9=3^R*v)
    (hl : shortcutStep^[J+5] (32*z+24)=B)
    (hc : shortcutOddCount (J+5) (32*z+24)=p+2)
    (hr : shortcutStep^[J+5] (32*z+27)=9*B-1)
    (hcr : shortcutOddCount (J+5) (32*z+27)=p+4) :
    ∃ XL XU : ℕ,
      XL+1=2^n*3^(R+2-n)*v ∧ XU+7=2^(3*u)*3^(R+1-2*u)*v ∧
      1<XL ∧ 7<XU ∧ XL%2=1 ∧ XU%2=1 ∧
      shortcutStep^[J+6+n] XL=B ∧ shortcutOddCount (J+6+n) XL=p+n ∧
      shortcutStep^[J+6+3*u] XU=9*B-1 ∧ shortcutOddCount (J+6+3*u) XU=p+3+2*u := by
  obtain ⟨fL,cL,fU,cU⟩ := forward z
  have low : shortcutStep^[J] (9*z+8)=B := by rw [iterate_add_apply,fL] at hl;exact hl
  have high : shortcutStep^[J+4] (48*z+41)=9*B-1 := by
    rw [show J+5=J+4+1 by omega,iterate_add_apply] at hr
    change shortcutStep^[J+4] (shortcutStep (32*z+27))=9*B-1 at hr
    rwa [fU] at hr
  have lc : shortcutOddCount J (9*z+8)=p := by
    rw [Nat.add_comm J 5,shortcutOddCount_iterate_add,cL,fL] at hc
    omega
  have uc : shortcutOddCount (J+4) (48*z+41)=p+3 := by
    rw [show J+5=1+(J+4) by omega,shortcutOddCount_iterate_add,cU] at hcr
    change 1+shortcutOddCount (J+4) (shortcutStep (32*z+27))=p+4 at hcr
    rw [fU] at hcr
    omega
  let vl := 3^(R+2-n)*v
  let vu := 3^(R+1-2*u)*v
  have vlp : 0<vl := by dsimp [vl];positivity
  have vup : 0<vu := by dsimp [vu];positivity
  let XL := 2^n*vl-1
  let XU := 2^(3*u)*vu-7
  obtain ⟨lhit,lcnt⟩ := fixed_batch n vl vlp
  obtain ⟨uhit,ucnt⟩ := short_batch u vu vup
  change shortcutStep^[n] XL=3^n*vl-1 at lhit
  change shortcutOddCount n XL=n at lcnt
  change shortcutStep^[3*u] XU=3^(2*u)*vu-7 at uhit
  change shortcutOddCount (3*u) XU=2*u at ucnt
  have eL : 3^n*vl=3^(R+2)*v := split_pow (R+2) n v hRn
  have eU : 3^(2*u)*vu=3^(R+1)*v := split_pow (R+1) (2*u) v hRu
  have balancesL : 3^(R+2)*v=64*(9*z+8)+1 := by
    rw [pow_add]
    norm_num
    rw [show 3^R*9*v=9*(3^R*v) by ring,←phase]
    ring
  have balancesU : 3^(R+1)*v=4*(48*z+41)+7 := by
    rw [pow_succ, show 3^R*3*v=3*(3^R*v) by ring,←phase]
    ring
  rw [eL,balancesL,Nat.add_sub_cancel] at lhit
  rw [eU,balancesU,Nat.add_sub_cancel] at uhit
  have hpowL : (2:ℕ)^2≤2^n := Nat.pow_le_pow_right (by decide) hn
  have hpowU : (2:ℕ)^6≤2^(3*u) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hpowL hpowU
  obtain ⟨el,_,xlp,ol⟩ := large_odd n vl 1 (by omega) vlp (by decide) (by omega) (by decide)
  obtain ⟨eu,bu,xup,ou⟩ := large_odd (3*u) vu 7 (by omega) vup (by decide) (by omega) (by decide)
  have lhalf : shortcutStep^[6] (64*(9*z+8))=9*z+8 := by
    simpa only [show (2:ℕ)^6=64 by decide] using shortcutIterate_two_pow_mul 6 (9*z+8)
  have uhalf : shortcutStep^[2] (4*(48*z+41))=48*z+41 := by
    simpa only [show (2:ℕ)^2=4 by decide] using shortcutIterate_two_pow_mul 2 (48*z+41)
  have lzero : shortcutOddCount 6 (64*(9*z+8))=0 := by
    simpa only [show (2:ℕ)^6=64 by decide] using shortcutOddCount_two_pow_mul 6 (9*z+8)
  have uzero : shortcutOddCount 2 (4*(48*z+41))=0 := by
    simpa only [show (2:ℕ)^2=4 by decide] using shortcutOddCount_two_pow_mul 2 (48*z+41)
  have ll : shortcutStep^[J+6+n] XL=B := by
    rw [iterate_add_apply,lhit,iterate_add_apply,lhalf,low]
  have uu : shortcutStep^[J+6+3*u] XU=9*B-1 := by
    rw [show J+6+3*u=(J+4+2)+3*u by omega,iterate_add_apply,uhit,iterate_add_apply,uhalf,high]
  have lcount : shortcutOddCount (J+6+n) XL=p+n := by
    rw [show J+6+n=n+(6+J) by omega,shortcutOddCount_iterate_add,lcnt,lhit,
      shortcutOddCount_iterate_add,lzero,lhalf,lc]
    omega
  have ucount : shortcutOddCount (J+6+3*u) XU=p+3+2*u := by
    rw [show J+6+3*u=3*u+(2+(J+4)) by omega,shortcutOddCount_iterate_add,ucnt,uhit,
      shortcutOddCount_iterate_add,uzero,uhalf,uc]
    omega
  exact ⟨XL,XU,by simpa only [vl,mul_assoc] using el,by simpa only [vu,mul_assoc] using eu,
    xlp,bu,ol,ou,ll,lcount,uu,ucount⟩

#print axioms forward
#print axioms third_fast
end CollatzConjecture.WeightedCentreThirdFastRawNow
