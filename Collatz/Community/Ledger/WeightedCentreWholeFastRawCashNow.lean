import Collatz.Community.Ledger.WeightedCentreRawCashCompilerNow
import Collatz.Community.Ledger.WeightedCentreFastRawContactsNow
import Collatz.Community.Ledger.WeightedCentreThirdFastRawNow
import Collatz.Community.Ledger.WeightedCentreRawValuationLiftNow

namespace CollatzConjecture.WeightedCentreWholeFastRawCashNow
open Function
open WeightedCentreRawCashCompilerNow
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreRawValuationLiftNow (whole_raw)
open WeightedCentreFastRawContactsNow (short_fixed fixed_fixed)
open WeightedCentreThirdFastRawNow (third_fast)
open WeightedCentreNegativeTerminalNow (Eupper)
open OriginalDirectSixRowsNow (C X row)
open UniversalIntegerRelay (W)
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- Both receipts retain the actual same-row W1, distinct strict order,
and independent original caller-zero contacts. -/
def Receipt (r : Bool) (B JL JU dL dU : ℕ) : Prop :=
    ∃ zL zU kL kU : ℕ, kL≤JL ∧ kU≤JU ∧
      (0<C r zL ∧ C r zL%576=row r ∧ C r zL%9=1 ∧ W (C r zL)=81000*C r zL) ∧
      (0<C r zU ∧ C r zU%576=row r ∧ C r zU%9=1 ∧ W (C r zU)=81000*C r zU) ∧
      C r zU<C r zL ∧ 2^dL*C r zL<B ∧ 2^dU*C r zU<B ∧
      shortcutStep^[kL] (C r zL)=B ∧ shortcutStep^[kU] (C r zU)=9*B-1

private theorem scaled (R h D v z : ℕ) (hh : h≤R)
    (hz : z=D*3^(R-h)*v) :
    3^h*z=D*(3^R*v) := by
  rw [hz]
  calc
    _ = D*(3^h*3^(R-h))*v := by ring
    _ = _ := by rw [←pow_add,show h+(R-h)=R by omega];ring

/-- Live child one, full raw valuation cylinder. The exponent inequalities
are exact integer tests, so a logarithmic rounding convention is unnecessary. -/
theorem whole_short_fixed {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hf : ∀ i, 0<f i) (hg : ∀ i, g i=9*f i-1)
    (r : Bool) (L H dL dU n u R : ℕ) (menu : Terminal r L H)
    (hn : 2≤n) (hu : 2≤u) (hRn : 2*n≤R) (hRu : u≤R)
    (cashL : 2^(dL+(Eupper r+L)+(J+1+3*n))<3^(q+2+2*n))
    (cashU : 2^(dU+(Eupper r+L)+(J+1+u))<3^(q+2+u))
    (order : 2^(L+1)*2^u*3^(2*n)≤2^(3*n)*3^u) :
    ∃ j : ℕ, j<3^R ∧ (∀ v : ℕ, 3^R∣2*P.x (j+3^R*v)+7) ∧ ∀ v : ℕ,
      Receipt r (f (j+3^R*v)) (J+1+3*n+H) (J+1+u+H) dL dU := by
  obtain ⟨j,hj,hraw⟩ := whole_raw P 2 7 R (by decide)
  refine ⟨j,hj,hraw,?_⟩
  intro v
  let i := j+3^R*v
  let x := P.x i
  obtain ⟨w,hw⟩ := hraw v
  change 2*x+7=3^R*w at hw
  have wp : 0<w := by
    by_contra! h
    have : w=0 := by omega
    rw [this,mul_zero] at hw
    omega
  have hr : shortcutStep^[J] (x+3)=9*f i-1 := by
    rw [←hDiff i,P.contactY,hg]
  have hcr : shortcutOddCount J (x+3)=q+2+2 := by
    rw [←hDiff i,P.countY]
  obtain ⟨XL,XU,eL,eU,lbig,lp,up,lo,uo,lh,lc,uh,uc⟩ :=
    short_fixed x n u R w J (q+2) (f i) hn hu hRn hRu wp hw
      (P.contactX i) (P.countX i) hr hcr
  have aL : 3^(2*n)*(XL+7)=2^(3*n)*(3^R*w) := scaled R (2*n) (2^(3*n)) w _ hRn eL
  have aU : 3^u*(XU+1)=2^u*(3^R*w) := scaled R u (2^u) w _ hRu eU
  have ord := centred_order L XL XU 7 1 (3^(2*n)) (3^u) (2^(3*n)) (2^u) (3^R*w)
    (by positivity) (by positivity) lbig aL aU order
  have uc' : shortcutOddCount (J+1+u) XU=(q+2+u)+2 := by rw [uc];omega
  exact compile_pair r L H (f i) XL XU (J+1+3*n) (J+1+u) (q+2+2*n) (q+2+u) dL dU
    menu (hf i) lp up lo uo (by omega) (by omega) lh uh lc uc' cashL cashU ord.le

/-- Live child two: the seed has two initial even ticks, and both raw arms
use the actual negative fixed-point transport. The only refinement is
3^R | P.x + 4; since P.x is divisible by four this is equivalent to
3^R | (P.x/4+1). -/
theorem whole_fixed_fixed {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q (J+2) f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (hfour : ∀ i, 4∣P.x i)
    (hf : ∀ i, 0<f i) (hg : ∀ i, g i=9*f i-1)
    (r : Bool) (L H dL dU n u R : ℕ) (menu : Terminal r L H)
    (hn : 2≤n) (hu : 2≤u) (hRn : n≤R) (hRu : u≤R)
    (cashL : 2^(dL+(Eupper r+L)+(J+n))<3^(q+2+n))
    (cashU : 2^(dU+(Eupper r+L)+(J+2+u))<3^(q+2+u))
    (order : 2^(L+1)*(4*2^u)*3^n≤2^n*3^u) :
    ∃ j : ℕ, j<3^R ∧ (∀ v : ℕ, 3^R∣P.x (j+3^R*v)+4) ∧ ∀ v : ℕ,
      Receipt r (f (j+3^R*v)) (J+n+H) (J+2+u+H) dL dU := by
  obtain ⟨j,hj,hraw⟩ := whole_raw P 1 4 R (by decide)
  have hraw' (v : ℕ) : 3^R∣P.x (j+3^R*v)+4 := by
    simpa only [one_mul] using hraw v
  refine ⟨j,hj,hraw',?_⟩
  intro v
  let i := j+3^R*v
  obtain ⟨z,hz⟩ := hfour i
  have hd : 3^R∣4*(z+1) := by
    have h := hraw v
    change 3^R∣1*P.x i+4 at h
    rw [one_mul,hz,show 4*z+4=4*(z+1) by ring] at h
    exact h
  have hd' : 3^R∣z+1 := ((by decide : Nat.Coprime 3 4).pow_left R).dvd_of_dvd_mul_left hd
  obtain ⟨w,hw⟩ := hd'
  have wp : 0<w := by
    by_contra! h
    have : w=0 := by omega
    rw [this,mul_zero] at hw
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
    fixed_fixed z n u R w J (q+2) (f i) hn hu hRn hRu wp hw hl hc hr hcr'
  have aL : 3^n*(XL+1)=2^n*(3^R*w) := scaled R n (2^n) w _ hRn eL
  have aU : 3^u*(XU+1)=(4*2^u)*(3^R*w) := scaled R u (4*2^u) w _ hRu eU
  have ord := centred_order L XL XU 1 1 (3^n) (3^u) (2^n) (4*2^u) (3^R*w)
    (by positivity) (by positivity) lp aL aU order
  have uc' : shortcutOddCount (J+2+u) XU=(q+2+u)+2 := by rw [uc];omega
  exact compile_pair r L H (f i) XL XU (J+n) (J+2+u) (q+2+n) (q+2+u) dL dU
    menu (hf i) lp up lo uo (by omega) (by omega) lh uh lc uc' cashL cashU ord.le

/-- Third child: the five-bit forward reentry is performed before
independent fixed-point and short-rotation inverses. The whole raw
cylinder is 3^R | 2*P.x+9, and no terminal quotient is fixed. -/
theorem whole_third_fast {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q (J+5) f g)
    (hDiff : ∀ i, P.y i=P.x i+3) (h32 : ∀ i, P.x i%32=24)
    (hf : ∀ i, 0<f i) (hg : ∀ i, g i=9*f i-1)
    (r : Bool) (L H dL dU n u R : ℕ) (menu : Terminal r L H)
    (hn : 2≤n) (hu : 2≤u) (hRn : n≤R+2) (hRu : 2*u≤R+1)
    (cashL : 2^(dL+(Eupper r+L)+(J+6+n))<3^(q+n))
    (cashU : 2^(dU+(Eupper r+L)+(J+6+3*u))<3^(q+1+2*u))
    (order : 2^(L+1)*(3*2^(3*u))*3^n≤(9*2^n)*3^(2*u)) :
    ∃ j : ℕ, j<3^R ∧ (∀ v : ℕ, 3^R∣2*P.x (j+3^R*v)+9) ∧ ∀ v : ℕ,
      Receipt r (f (j+3^R*v)) (J+6+n+H) (J+6+3*u+H) dL dU := by
  obtain ⟨j,hj,hraw⟩ := whole_raw P 2 9 R (by decide)
  refine ⟨j,hj,hraw,?_⟩
  intro v
  let i := j+3^R*v
  let z := P.x i/32
  have hz : P.x i=32*z+24 := by
    have e := Nat.mod_add_div (P.x i) 32
    rw [h32 i] at e
    dsimp [z]
    omega
  obtain ⟨w,hw⟩ := hraw v
  change 2*P.x i+9=3^R*w at hw
  rw [hz] at hw
  have wp : 0<w := by
    by_contra! h
    have : w=0 := by omega
    rw [this,mul_zero] at hw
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
    third_fast z n u R w J q (f i) hn hu hRn hRu wp hw hl hc hr hcr
  have aL : 3^n*(XL+1)=(9*2^n)*(3^R*w) := calc
    _ = 2^n*(3^(R+2)*w) := scaled (R+2) n (2^n) w _ hRn eL
    _ = _ := by rw [pow_add];norm_num;ring
  have aU : 3^(2*u)*(XU+7)=(3*2^(3*u))*(3^R*w) := calc
    _ = 2^(3*u)*(3^(R+1)*w) := scaled (R+1) (2*u) (2^(3*u)) w _ hRu eU
    _ = _ := by rw [pow_succ];ring
  have ord := centred_order L XL XU 1 7 (3^n) (3^(2*u)) (9*2^n) (3*2^(3*u)) (3^R*w)
    (by positivity) (by positivity) lp aL aU order
  have uc' : shortcutOddCount (J+6+3*u) XU=(q+1+2*u)+2 := by rw [uc];omega
  exact compile_pair r L H (f i) XL XU (J+6+n) (J+6+3*u) (q+n) (q+1+2*u) dL dU
    menu (hf i) lp (by omega) lo uo (by omega) (by omega) lh uh lc uc' cashL cashU ord.le

#print axioms whole_short_fixed
#print axioms whole_fixed_fixed
#print axioms whole_third_fast
end CollatzConjecture.WeightedCentreWholeFastRawCashNow
