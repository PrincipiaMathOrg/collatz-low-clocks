import Collatz.Community.Ledger.WeightedCentreWholeFastRawCashNow
import Collatz.Community.Ledger.WeightedCentreFixedTerminalAffineNow
import Collatz.Community.Ledger.WeightedCentreAffinePriceCompilerNow

namespace CollatzConjecture.WeightedCentreWholeAffineRawCashNow
open Function
open WeightedCentreWholeFastRawCashNow (Receipt)
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreRawValuationLiftNow (whole_raw)
open WeightedCentreFastRawContactsNow (short_fixed fixed_fixed)
open WeightedCentreThirdFastRawNow (third_fast)
open WeightedCentreFixedTerminalAffineNow
open WeightedCentreAffinePriceCompilerNow (paid_affine)
open OriginalDirectSixRowsNow (C row)
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def coeff (three r seven : Bool) (A : ℕ) : ℕ :=
  576*mult three r seven*A

def Budget (three r b c : Bool) (rho ell off R p J dL dU AL AU : ℕ) : Prop :=
  let ML := coeff three r b AL
  let MU := coeff three r c AU
  let DL := priceDebt three r b
  let DU := priceDebt three r c
  rho*2^(dL+J)*ML<ell*3^R*3^p ∧
  rho*2^(dU+J)*MU<ell*3^R*3^p ∧
  off*3^p≤rho*2^(dL+J)*DL ∧
  off*3^p≤rho*2^(dU+J)*DU ∧
  MU≤ML ∧ MU+DL<ML+DU

private theorem raw_factor (Q R h D v z : ℕ) (hp : h+Q≤R)
    (hz : z=D*3^(R-h)*v) :
    z=3^Q*((D*3^(R-h-Q))*v) := by
  have he : 3^(R-h) = 3^Q*3^(R-h-Q) := by
    rw [← pow_add, show Q+(R-h-Q)=R-h by omega]
  rw [hz,he]
  ring

/-- Keep both exact affine price coefficients. The original counted
seed is shared, and actual terminal clocks need not be synchronized. -/
theorem compile_pair (three r b c : Bool)
    (rho ell off R p J dL dU AL AU v x B XL XU JL JU : ℕ)
    (hrho : 0<rho) (hv : 0<v)
    (hseed : rho*x+off=ell*3^R*v)
    (hcount : shortcutOddCount J x=p) (hcontact : shortcutStep^[J] x=B)
    (lp : 1<XL) (up : 1<XU) (lo : XL%2=1) (uo : XU%2=1)
    (jL : 0<JL) (jU : 0<JU)
    (lh : shortcutStep^[JL] XL=B) (uh : shortcutStep^[JU] XU=9*B-1)
    (balL : XL+centre b=3^(precision three r)*(AL*v))
    (balU : XU+centre c=3^(precision three r)*(AU*v))
    (budget : Budget three r b c rho ell off R p J dL dU AL AU) :
    Receipt r B (JL+5+ticks three r b) (JU+5+ticks three r c) dL dU := by
  obtain ⟨zL,eqL,lpos,lrow,lunit,lfee,lt⟩ :=
    attach three r b XL (AL*v) JL B lp lo jL balL lh
  obtain ⟨zU,eqU,upos,urow,uunit,ufee,ut⟩ :=
    attach three r c XU (AU*v) JU (9*B-1) up uo jU balU uh
  have ml : C r zL+priceDebt three r b=coeff three r b AL*v := by
    rw [price_balance three r b zL (AL*v) eqL]
    unfold coeff;ring
  have mu : C r zU+priceDebt three r c=coeff three r c AU*v := by
    rw [price_balance three r c zU (AU*v) eqU]
    unfold coeff;ring
  obtain ⟨cashL,cashU,headL,headU,ord,bound⟩ := budget
  have ord' := WeightedCentreAffinePriceCompilerNow.price_order
    _ _ _ _ v _ _ hv ml mu ord bound
  have sl := paid_affine rho ell off (3^R) v x B J p dL _ _ _ hrho hv
    hseed hcount hcontact ml cashL headL
  have su := paid_affine rho ell off (3^R) v x B J p dU _ _ _ hrho hv
    hseed hcount hcontact mu cashU headU
  exact ⟨zL,zU,JL+5+ticks three r b,JU+5+ticks three r c,le_rfl,le_rfl,
    ⟨lpos,lrow,lunit,lfee⟩,⟨upos,urow,uunit,ufee⟩,ord',sl,su,lt,ut⟩

theorem whole_live_one {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hg : ∀ i, g i=9*f i-1)
    (three r : Bool) (dL dU n u R : ℕ)
    (hn : 2≤n) (hu : 2≤u)
    (hRn : 2*n+precision three r≤R) (hRu : u+precision three r≤R)
    (budget : Budget three r true false 2 1 7 R (q+2) J dL dU
      (2^(3*n)*3^(R-2*n-precision three r)) (2^u*3^(R-u-precision three r))) :
    ∃ j : ℕ, j<3^R ∧ (∀ v : ℕ, 3^R∣2*P.x (j+3^R*v)+7) ∧ ∀ v : ℕ,
      Receipt r (f (j+3^R*v)) (J+1+3*n+5+ticks three r true)
        (J+1+u+5+ticks three r false) dL dU := by
  obtain ⟨j,hj,hraw⟩ := whole_raw P 2 7 R (by decide)
  refine ⟨j,hj,hraw,?_⟩
  intro v
  let i := j+3^R*v
  let x := P.x i
  obtain ⟨w,hw⟩ := hraw v
  change 2*x+7=3^R*w at hw
  have wp : 0<w := by
    by_contra! h
    have e : w=0 := by omega
    rw [e,mul_zero] at hw
    omega
  have hr : shortcutStep^[J] (x+3)=9*f i-1 := by
    rw [←hDiff i,P.contactY,hg]
  have hcr : shortcutOddCount J (x+3)=q+2+2 := by
    rw [←hDiff i,P.countY]
  obtain ⟨XL,XU,eL,eU,lbig,lp,up,lo,uo,lh,lc,uh,uc⟩ :=
    short_fixed x n u R w J (q+2) (f i) hn hu (by omega) (by omega) wp hw
      (P.contactX i) (P.countX i) hr hcr
  have bL := raw_factor (precision three r) R (2*n) (2^(3*n)) w (XL+7) hRn eL
  have bU := raw_factor (precision three r) R u (2^u) w (XU+1) hRu eU
  exact compile_pair three r true false 2 1 7 R (q+2) J dL dU _ _ w x (f i)
    XL XU (J+1+3*n) (J+1+u) (by decide) wp (by simpa using hw)
    (P.countX i) (P.contactX i) lp up lo uo (by omega) (by omega) lh uh bL bU budget

theorem whole_live_two {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q (J+2) f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hfour : ∀ i, 4∣P.x i)
    (hg : ∀ i, g i=9*f i-1)
    (three r : Bool) (dL dU n u R : ℕ)
    (hn : 2≤n) (hu : 2≤u)
    (hRn : n+precision three r≤R) (hRu : u+precision three r≤R)
    (budget : Budget three r false false 1 4 4 R (q+2) (J+2) dL dU
      (2^n*3^(R-n-precision three r)) (4*2^u*3^(R-u-precision three r))) :
    ∃ j : ℕ, j<3^R ∧ (∀ v : ℕ, 3^R∣P.x (j+3^R*v)+4) ∧ ∀ v : ℕ,
      Receipt r (f (j+3^R*v)) (J+n+5+ticks three r false)
        (J+2+u+5+ticks three r false) dL dU := by
  obtain ⟨j,hj,hraw⟩ := whole_raw P 1 4 R (by decide)
  have hraw' (v : ℕ) : 3^R∣P.x (j+3^R*v)+4 := by simpa only [one_mul] using hraw v
  refine ⟨j,hj,hraw',?_⟩
  intro v
  let i := j+3^R*v
  obtain ⟨z,hz⟩ := hfour i
  have hd : 3^R∣4*(z+1) := by
    have h := hraw' v
    change 3^R∣P.x i+4 at h
    rw [hz,show 4*z+4=4*(z+1) by ring] at h
    exact h
  have hd' : 3^R∣z+1 := ((by decide : Nat.Coprime 3 4).pow_left R).dvd_of_dvd_mul_left hd
  obtain ⟨w,hw⟩ := hd'
  have wp : 0<w := by
    by_contra! h
    have e : w=0 := by omega
    rw [e,mul_zero] at hw
    omega
  have he : shortcutStep^[2] (4*z)=z := by
    simpa only [show (2:ℕ)^2=4 by decide] using shortcutIterate_two_pow_mul 2 z
  have hc0 : shortcutOddCount 2 (4*z)=0 := by
    simpa only [show (2:ℕ)^2=4 by decide] using shortcutOddCount_two_pow_mul 2 z
  have hl := P.contactX i
  rw [hz,iterate_add_apply,he] at hl
  have hc := P.countX i
  rw [hz,Nat.add_comm J 2,shortcutOddCount_iterate_add,hc0,he,zero_add] at hc
  have hr := P.contactY i
  rw [hDiff i,hz,hg i] at hr
  have hcr := P.countY i
  rw [hDiff i,hz] at hcr
  have hcr' : shortcutOddCount (J+2) (4*z+3)=q+2+2 := by omega
  obtain ⟨XL,XU,eL,eU,lp,up,lo,uo,lh,lc,uh,uc⟩ :=
    fixed_fixed z n u R w J (q+2) (f i) hn hu (by omega) (by omega) wp hw hl hc hr hcr'
  have bL := raw_factor (precision three r) R n (2^n) w (XL+1) hRn eL
  have bU := raw_factor (precision three r) R u (4*2^u) w (XU+1) hRu eU
  have hs : 1*P.x i+4=4*3^R*w := by rw [hz,show 1*(4*z)+4=4*(z+1) by ring,hw];ring
  exact compile_pair three r false false 1 4 4 R (q+2) (J+2) dL dU _ _ w (P.x i) (f i)
    XL XU (J+n) (J+2+u) (by decide) wp hs (P.countX i) (P.contactX i)
    lp up lo uo (by omega) (by omega) lh uh bL bU budget

theorem whole_third {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q (J+5) f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (h32 : ∀ i, P.x i%32=24)
    (hg : ∀ i, g i=9*f i-1)
    (three r : Bool) (dL dU n u R : ℕ)
    (hn : 2≤n) (hu : 2≤u)
    (hRn : n+precision three r≤R+2) (hRu : 2*u+precision three r≤R+1)
    (budget : Budget three r false true 2 1 9 R (q+2) (J+5) dL dU
      (2^n*3^(R+2-n-precision three r)) (2^(3*u)*3^(R+1-2*u-precision three r))) :
    ∃ j : ℕ, j<3^R ∧ (∀ v : ℕ, 3^R∣2*P.x (j+3^R*v)+9) ∧ ∀ v : ℕ,
      Receipt r (f (j+3^R*v)) (J+6+n+5+ticks three r false)
        (J+6+3*u+5+ticks three r true) dL dU := by
  obtain ⟨j,hj,hraw⟩ := whole_raw P 2 9 R (by decide)
  refine ⟨j,hj,hraw,?_⟩
  intro v
  let i := j+3^R*v
  let z := P.x i/32
  have hz : P.x i=32*z+24 := by
    have e := Nat.mod_add_div (P.x i) 32
    rw [h32 i] at e
    dsimp [z];omega
  obtain ⟨w,hw⟩ := hraw v
  change 2*P.x i+9=3^R*w at hw
  have hs : 2*P.x i+9=1*3^R*w := by simpa using hw
  rw [hz] at hw
  have wp : 0<w := by
    by_contra! h
    have e : w=0 := by omega
    rw [e,mul_zero] at hw
    omega
  have hl := P.contactX i
  rw [hz] at hl
  have hc := P.countX i
  rw [hz] at hc
  have hr := P.contactY i
  rw [hDiff i,hz,hg i,show 32*z+24+3=32*z+27 by omega] at hr
  have hcr := P.countY i
  rw [hDiff i,hz,show 32*z+24+3=32*z+27 by omega] at hcr
  obtain ⟨XL,XU,eL,eU,lp,ubig,lo,uo,lh,lc,uh,uc⟩ :=
    third_fast z n u R w J q (f i) hn hu (by omega) (by omega) wp hw hl hc hr hcr
  have bL := raw_factor (precision three r) (R+2) n (2^n) w (XL+1) hRn eL
  have bU := raw_factor (precision three r) (R+1) (2*u) (2^(3*u)) w (XU+7) hRu eU
  exact compile_pair three r false true 2 1 9 R (q+2) (J+5) dL dU _ _ w (P.x i) (f i)
    XL XU (J+6+n) (J+6+3*u) (by decide) wp hs (P.countX i) (P.contactX i)
    lp (by omega) lo uo (by omega) (by omega) lh uh bL bU budget

#print axioms compile_pair
#print axioms whole_live_one
#print axioms whole_live_two
#print axioms whole_third
end CollatzConjecture.WeightedCentreWholeAffineRawCashNow
