import Collatz.Community.Ledger.MixedSecondTrajectory
import Collatz.Community.Ledger.MersenneAdjacentPrice

/-!
A row303 donor for the dyadic gate `243*2^p-1430` on the phase `p=79477+367416*j`
(that is `p=853+1512*m` with `m=52+243*j`).  The donor `n=(2^(p+16)-381623)/2187`
meets the gate after 35 against 19 shortcut steps, and their tripling children
`9*n-1`, `9*gate-1` meet after 43 against 27 steps.  The donor pays the ordinary
row303 fee `81000*n` and is smaller than `30*2^p`.
-/
namespace CollatzConjecture.Row303DonorContact
open Function TriplingNineStackedThree EvenCoverActualParent
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 400000

def p (j : ℕ) := 79477+367416*j
def w (j : ℕ) := 243*2^(p j)-1430
def n (j : ℕ) := (2^(p j+16)-381623)/2187

private theorem period : (2:ℕ)^367416%19683=1 := by decide +kernel
private theorem start : (2:ℕ)^79450%19683=6325 := by decide +kernel

theorem phase (j : ℕ) : (2:ℕ)^(p j-27)%19683=6325 := by
  induction j with
  | zero => exact start
  | succ j ih =>
    rw [show p (j+1)-27=(p j-27)+367416 by unfold p;omega,pow_add,Nat.mul_mod,ih,period]

private theorem splitpow (j k : ℕ) (h : k≤ p j) :
    (2:ℕ)^(p j)=2^k*2^(p j-k) := by rw [←pow_add,Nat.add_sub_of_le h]

/-- The affine address of the donor. -/
theorem address (j : ℕ) : ∃ q, 2^(p j-27)=6325+19683*q ∧ n j=25439089330171+8796093022208*(9*q) := by
  let Y:=(2:ℕ)^(p j-27)
  have ph : Y%19683=6325 := phase j
  have f : (2:ℕ)^(p j+16)=8796093022208*Y := by
    rw [show p j+16=43+(p j-27) by unfold p;omega,pow_add];rfl
  refine ⟨Y/19683,by change Y=_;omega,?_⟩
  unfold n;rw [f];omega

theorem gate_lower (j : ℕ) : shortcutStep^[19] (w j)=1594323*2^(p j-19)-17 := by
  let u:=(2:ℕ)^(p j-19)
  have pu : 0<u := Nat.two_pow_pos _
  have f:=splitpow j 19 (by unfold p;omega)
  change 2^(p j)=524288*u at f
  have eq : w j=522858+2^19*(243*u-1) := by unfold w;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[19] 522858=6544 by decide +kernel,
    show shortcutSlope 19 522858=6561 by decide +kernel]
  change 6544+6561*(243*u-1)=1594323*u-17;omega

theorem gate_upper (j : ℕ) : shortcutStep^[27] (9*w j-1)=129140163*2^(p j-27)-5 := by
  let u:=(2:ℕ)^(p j-27)
  have pu : 0<u := Nat.two_pow_pos _
  have f:=splitpow j 27 (by unfold p;omega)
  change 2^(p j)=134217728*u at f
  have eq : 9*w j-1=134204857+2^27*(2187*u-1) := by unfold w;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[27] 134204857=59044 by decide +kernel,
    show shortcutSlope 27 134204857=59049 by decide +kernel]
  change 59044+59049*(2187*u-1)=129140163*u-5;omega

theorem donor_lower (j : ℕ) : shortcutStep^[35] (n j)=1594323*2^(p j-19)-17 := by
  obtain ⟨q,hY,hn⟩:=address j
  have f : (2:ℕ)^(p j-19)=256*2^(p j-27) := by
    rw [show p j-19=8+(p j-27) by unfold p;omega,pow_add];rfl
  have eq : n j=25439089330171+2^35*(2304*q) := by rw [hn];omega
  rw [eq,shortcutIterate_add_pow,
    show shortcutStep^[35] 25439089330171=2581527801583 by decide +kernel,
    show shortcutSlope 35 25439089330171=3486784401 by decide +kernel,f,hY]
  omega

theorem donor_upper (j : ℕ) : shortcutStep^[43] (9*n j-1)=129140163*2^(p j-27)-5 := by
  obtain ⟨q,hY,hn⟩:=address j
  have eq : 9*n j-1=228951803971538+2^43*(81*q) := by rw [hn];omega
  rw [eq,shortcutIterate_add_pow,
    show shortcutStep^[43] 228951803971538=816811530970 by decide +kernel,
    show shortcutSlope 43 228951803971538=31381059609 by decide +kernel,hY]
  omega

/-- The two positive contacts between the donor and the physical gate. -/
theorem contact (j : ℕ) : shortcutStep^[35] (n j)=shortcutStep^[19] (w j) ∧
    shortcutStep^[43] (9*n j-1)=shortcutStep^[27] (9*w j-1) :=
  ⟨(donor_lower j).trans (gate_lower j).symm,(donor_upper j).trans (gate_upper j).symm⟩

theorem row (j : ℕ) : n j%1152=379 ∧ n j%9=1 ∧ (3*n j-1)%128=112 := by
  obtain ⟨q,_,hn⟩:=address j
  rw [hn];omega

theorem fee (j : ℕ) : W (n j)=81000*n j := by
  obtain ⟨a,b,c⟩:=row j
  apply MersenneAdjacentPrice.exact_fee
  right
  refine ⟨by omega,?_,by omega⟩
  rintro ⟨k,h⟩;norm_num at h;omega

theorem small (j : ℕ) : n j<30*2^(p j) := by
  have f : (2:ℕ)^(p j+16)=65536*2^(p j) := by rw [pow_add];ring
  have pos:=Nat.two_pow_pos (p j)
  unfold n;rw [f];omega

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem ofContact {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {i j x y : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have hl := label inv i x
  rw [hit] at hl
  exact hl.trans (label inv j y).symm

/-- Any caller whose actual fee exceeds the donor's buys the gate's tripling
agreement from the genuine callback below that caller. -/
theorem callback {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (j : ℕ) (rich : 2430000*2^(p j)≤ W b) :
    P (w j) ↔ P (9*w j-1) := by
  obtain ⟨_,unit,_⟩:=row j
  have sm:=small j
  have pos : 0<n j := by omega
  have mid : P (n j) ↔ P (9*n j-1) := by
    apply below _ pos unit
    rw [fee j];omega
  obtain ⟨lo,hi⟩:=contact j
  exact (ofContact inv lo).symm.trans (mid.trans (ofContact inv hi))

#print axioms contact
#print axioms callback
end CollatzConjecture.Row303DonorContact
