import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Mathlib.Data.Nat.Factorization.Basic
import Collatz.Community.Ledger.OriginalTwoRowDonation
import Collatz.Community.Ledger.HeightTwoChainFrontier

namespace CollatzConjecture.TernaryRecurrentReversal
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

def donorAt (k : ℕ) := 1675+2304*k

def parentAt (j : ℕ) := 10+27*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%729=531 ∧ (3^n*v)%256=93

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 531*365^n [MOD 729] ∧ v ≡ 93*171^n [MOD 256]} :=
  Nat.chineseRemainder (by decide : (729:ℕ).Coprime 256) (531*365^n) (93*171^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+186624*j

def parent (n v : ℕ) := (3^(n+3)*v+49)/256

def donor (n v : ℕ) := donorAt ((2^n*v)/729)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 729] := by
    change ((cofactorBase n).val+186624*j)%729=(cofactorBase n).val%729
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 256] := by
    change ((cofactorBase n).val+186624*j)%256=(cofactorBase n).val%256
    omega
  exact ⟨phase_mul (by decide : 2*365 ≡ 1 [MOD 729]) (shift1.trans left),
    phase_mul (by decide : 3*171 ≡ 1 [MOD 256]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem firstEight (k : ℕ) :
    shortcutStep^[8] (donorAt k)=3*(531+729*k)-1 ∧
      shortcutStep^[8] (9*donorAt k-1)=531+729*k-1 := by
  have lower : donorAt k=139+2^8*(6+9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=1250+2^8*(9*(6+9*k)) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[8] 139=134 by decide +kernel,
      show shortcutStep^[8] 1250=44 by decide +kernel,
      show shortcutSlope 8 139=243 by decide +kernel,
      show shortcutSlope 8 1250=9 by decide +kernel]
  omega

private theorem suffix (j : ℕ) :
    shortcutStep^[8] (3*(93+256*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[8] (93+256*j-1)=parentAt j := by
  have l : 3*(93+256*j)-1=278+2^8*(3*j) := by omega
  have r : 93+256*j-1=92+2^8*j := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[8] 278=89 by decide +kernel,
      show shortcutStep^[8] 92=10 by decide +kernel,
      show shortcutSlope 8 278=81 by decide +kernel,
      show shortcutSlope 8 92=27 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    let j := (3^n*v)/256
    let k := (2^n*v)/729
    parent n v=parentAt j ∧ 531+729*k=2^n*v ∧ 93+256*j=3^n*v ∧
      256*parent n v=27*3^n*v+49 ∧ 81*donor n v+261=256*2^n*v := by
  obtain ⟨h2,h3⟩ := hit
  let j := (3^n*v)/256
  let k := (2^n*v)/729
  have E2 : 531+729*k=2^n*v := by
    have e := Nat.mod_add_div (2^n*v) 729
    rwa [h2] at e
  have E3 : 93+256*j=3^n*v := by
    have e := Nat.mod_add_div (3^n*v) 256
    rwa [h3] at e
  have exactB : 256*parentAt j=27*3^n*v+49 := by
    calc
      _ = 27*(93+256*j)+49 := by unfold parentAt;ring
      _ = _ := by rw [E3];ring
  have B : parent n v=parentAt j := by
    unfold parent
    rw [pow_add,show (3:ℕ)^3=27 by decide]
    have rewritten : 3^n*27*v+49=256*parentAt j := by
      calc
        _ = 27*3^n*v+49 := by ring
        _ = _ := exactB.symm
    rw [rewritten,Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨B,E2,E3,by rwa [B],?_⟩
  change 81*donorAt k+261=256*2^n*v
  calc
    _ = 256*(531+729*k) := by unfold donorAt;ring
    _ = _ := by rw [E2];ring

theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[8+n+8] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[8+n+8] (9*donor n v-1)=parent n v := by
  let j := (3^n*v)/256
  let k := (2^n*v)/729
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := firstEight k
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffix j
  have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
  have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
  change shortcutStep^[8+n+8] (donorAt k)=9*parent n v-1 ∧
    shortcutStep^[8+n+8] (9*donorAt k-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate_difference {n : ℕ} (large : 10≤n) :
    5308416000*2^n≤133037397*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5308416000:ℕ)*2^10≤133037397*3^10 := by decide +kernel
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  calc
    _ = (5308416000*2^10)*2^t := by rw [pow_add]; ring
    _ ≤ (133037397*3^10)*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

theorem strict_original_fee {n v : ℕ} (large : 10≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have smaller : 81*donor n v<256*2^n*v := by omega
  have cmp := Nat.mul_le_mul_right v (rate_difference large)
  apply Nat.lt_of_mul_lt_mul_left (a:=20736)
  calc
    _ = 20736000*(81*donor n v) := by ring
    _ < 20736000*(256*2^n*v) := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _ = 5308416000*2^n*v := by ring
    _ ≤ 133037397*3^n*v := cmp
    _ = 4927311*(27*3^n*v) := by ring
    _ ≤ 4927311*(256*parent n v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 10≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) := by
  have pos : 0<donor n v := by unfold donor donorAt;omega
  have unit : donor n v%9=1 := by unfold donor donorAt;omega
  have ord : donor n v%144=91 ∧ donor n v%128≠43 := by unfold donor donorAt;omega
  have cost := HeightTwoLiteralPrice.donor (Or.inl ord)
  have fee : W (donor n v)<W (parent n v) := by rw [cost];exact (strict_original_fee large hit).trans_le floor
  have paid := below _ pos unit fee
  obtain ⟨lower,upper⟩ := synchronized hit
  have lo := transport (i:=8+n+8) (j:=0) inv lower
  have hi := transport (i:=8+n+8) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

#print axioms phases
#print axioms synchronized
#print axioms strict_original_fee
#print axioms original
end CollatzConjecture.TernaryRecurrentReversal

namespace CollatzConjecture.TernaryRecurrentStrips
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open TernaryRecurrentReversal (Conditions parent cofactor cofactorBase phases)
open TernaryRecurrentReversal (addresses)

set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

def base (n : ℕ) := parent n (cofactor n 0)

theorem affine (n j : ℕ) : parent n (cofactor n j)=base n+3^(n+9)*j := by
  have h := (addresses (phases n j)).2.2.2.1
  have h0 := (addresses (phases n 0)).2.2.2.1
  change 256*base n=27*3^n*cofactor n 0+49 at h0
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(256:ℕ))
  calc
    _ = 27*3^n*cofactor n j+49 := h
    _ = (27*3^n*cofactor n 0+49)+256*(3^(n+9)*j) := by
      rw [pow_add (3:ℕ) n 9]
      unfold cofactor
      norm_num <;> ring
    _ = _ := by rw [←h0]; ring

theorem bounded_seed {n : ℕ} (large : 10≤n) : base n<3^(n+9) := by
  unfold base parent
  apply (Nat.div_lt_iff_lt_mul (by decide : 0<(256:ℕ))).mpr
  have small : (cofactorBase n).val<186624 :=
    Nat.chineseRemainder_lt_mul (by decide : (729:ℕ).Coprime 256) _ _ (by decide) (by decide)
  have limit : cofactor n 0+1≤186624 := by
    change (cofactorBase n).val+1≤186624
    omega
  have h := Nat.mul_le_mul_left (3^(n+3)) limit
  have big : (81:ℕ)≤3^(n+3) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 4≤n+3 by omega)
  calc
    _ < 3^(n+3)*(cofactor n 0+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    _ ≤ _ := h
    _ = _ := by rw [show n+9=(n+3)+6 by omega,pow_add];norm_num;ring

private theorem exact_cofactor_depth {n v : ℕ} (hit : Conditions n v) : 9∣v ∧ ¬27∣v := by
  have cong : (2:ℕ)^n*v ≡ 531 [MOD 729] := by
    change (2:ℕ)^n*v%729=531%729
    simpa using hit.1
  have step9 := cong.of_dvd (by decide : (9:ℕ)∣729)
  have step27 := cong.of_dvd (by decide : (27:ℕ)∣729)
  have v9 : 9∣v := by
    have prod : 9∣2^n*v := Nat.dvd_of_mod_eq_zero (show (2:ℕ)^n*v%9=0 from step9)
    exact (Nat.Coprime.pow_right n (by decide : (9:ℕ).Coprime 2)).dvd_of_dvd_mul_left prod
  have v27 : ¬27∣v := by
    intro zero
    have dvd : 27∣(2:ℕ)^n*v := Nat.dvd_mul_left_of_dvd zero _
    change (2:ℕ)^n*v%27=18 at step27
    rw [Nat.mod_eq_zero_of_dvd dvd] at step27
    contradiction
  exact ⟨v9,v27⟩

theorem exact_depth {n v : ℕ} (hit : Conditions n v) :
    3^(n+5)∣256*parent n v-49 ∧ ¬3^(n+6)∣256*parent n v-49 := by
  have e := (addresses hit).2.2.2.1
  have eq : 256*parent n v-49=3^(n+3)*v := by
    rw [e,show (3:ℕ)^(n+3)=27*3^n by rw [show n+3=3+n by omega,pow_add];rfl]
    omega
  obtain ⟨lo,hi⟩ := exact_cofactor_depth hit
  rw [eq,show (3:ℕ)^(n+5)=3^(n+3)*9 by rw [show n+5=(n+3)+2 by omega,pow_add];rfl,
    show (3:ℕ)^(n+6)=3^(n+3)*27 by rw [show n+6=(n+3)+3 by omega,pow_add];rfl]
  exact ⟨Nat.mul_dvd_mul_left _ lo,fun bad=>hi (Nat.dvd_of_mul_dvd_mul_left (by positivity) bad)⟩

theorem disjoint {n m j k : ℕ} (eq : parent n (cofactor n j)=parent m (cofactor m k)) : n=m := by
  have proofN := exact_depth (phases n j)
  have proofM := exact_depth (phases m k)
  rw [←eq] at proofM
  by_contra! diff
  rcases lt_or_gt_of_ne diff with lt|lt
  · have order : n + 6 ≤ m + 5 := by omega
    exact proofN.2 ((Nat.pow_dvd_pow 3 order).trans proofM.1)
  · have order : m + 6 ≤ n + 5 := by omega
    exact proofM.2 ((Nat.pow_dvd_pow 3 order).trans proofN.1)

def index (b : ℕ) := (256*b-49).factorization 3 - 5

theorem index_of {n v : ℕ} (hit : Conditions n v) : index (parent n v)=n := by
  obtain ⟨lo,hi⟩ := exact_depth hit
  have positive : 256*parent n v-49≠0 := by intro eq;apply hi;rw [eq];exact dvd_zero _
  have prime : Nat.Prime 3 := by decide
  have lower := (prime.pow_dvd_iff_le_factorization positive).mp lo
  have upper := not_le.mp (fun h=>hi ((prime.pow_dvd_iff_le_factorization positive).mpr h))
  unfold index
  omega

def covered (b : ℕ) : Bool :=
  let n := index b
  decide (10≤n ∧ b%3^(n+9)=base n)

theorem all_covered {n j : ℕ} (large : 10≤n) :
    covered (parent n (cofactor n j))=true := by
  unfold covered
  rw [index_of (phases n j)]
  apply decide_eq_true
  refine ⟨large,?_⟩
  rw [affine,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bounded_seed large)]

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {b : ℕ}
    (bot : Bottom b) (hit : covered b=true) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  let n := index b
  have ⟨large,phase⟩ : 10≤n ∧ b%3^(n+9)=base n := of_decide_eq_true hit
  let j := b/3^(n+9)
  have addr : b=parent n (cofactor n j) := by
    rw [affine]
    have e := Nat.mod_add_div b (3^(n+9))
    rw [phase] at e
    exact e.symm
  have cap := ScaledOuterWallet.floor bot
  rw [addr] at below cap ⊢
  exact TernaryRecurrentReversal.original inv large (phases n j) cap below

#print axioms affine
#print axioms exact_depth
#print axioms disjoint
#print axioms index_of
#print axioms all_covered
#print axioms pay
end CollatzConjecture.TernaryRecurrentStrips

namespace CollatzConjecture.TernaryRecurrentFrontier
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open MixedNamedEvenHelper (a B)

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

def root (b : ℕ) := (TernaryRecurrentStrips.covered b || HeightTwoChainBook.covered b) || HeightTwoLargeFrontier.root b

def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  apply HeightTwoLargeFrontier.extend
    (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
      (MixedSecondGuardedCriterion.refines _)) inv
    (fun b => TernaryRecurrentStrips.covered b || HeightTwoChainBook.covered b)
  intro b bot below hit
  rcases Bool.or_eq_true_iff.mp hit with recurrence|chain
  · exact TernaryRecurrentStrips.pay inv bot recurrence below
  · exact HeightTwoChainBook.pay inv below chain

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoChainFrontier.frontier b := by
  change BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
    ReverseTypedFrontier.size b ⊆ BoundedRepresentativePurchase.guarded
    HeightTwoChainFrontier.root HeightTwoChainWall.callbacks ReverseTypedFrontier.size b
  by_cases hit : TernaryRecurrentStrips.covered b=true
  · simp [BoundedRepresentativePurchase.guarded,root,hit]
  have off : TernaryRecurrentStrips.covered b=false := Bool.eq_false_iff.mpr hit
  simp [BoundedRepresentativePurchase.guarded,root,HeightTwoChainFrontier.root,off]

def parameter (j : ℕ) := 71935981725698+78550278985728*j

def source (j : ℕ) := B (9*parameter j)

def witness (j : ℕ) := MixedSecondTrajectory.d (9*parameter j)

private theorem affine_power {b e stride modulus residue : ℕ}
    (base : Nat.powMod b e modulus=residue) (step : Nat.powMod b stride modulus=1) (t : ℕ) :
    b^(e+stride*t)%modulus=residue := by
  have e0 : b^e%modulus=residue := by rw [←Nat.powMod_def,base]
  have e1 : b^stride ≡ 1 [MOD modulus] := by
    change b^stride%modulus=1%modulus
    rw [←Nat.powMod_def,step]
    rw [←step,Nat.powMod_def,Nat.mod_mod]
  have shift : b^(e+stride*t) ≡ b^e [MOD modulus] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using (Nat.ModEq.refl (b^e)).mul (e1.pow t)
  exact (show b^(e+stride*t)%modulus=b^e%modulus from shift).trans e0

private theorem large (j : ℕ) : 4≤a (9*parameter j) := by unfold a;omega

private theorem shape (j : ℕ) : source j+12=2^(a (9*parameter j)) := by
  have big := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (large j)
  unfold source B
  omega

private theorem coordinate (j : ℕ) : source j%282429536481=8267492701 := by
  have power : (2:ℕ)^(a (9*parameter j))%282429536481=8267492713 := by
    rw [show a (9*parameter j)=3884543013188462+4241715065229312*j by unfold a parameter;omega]
    exact affine_power (by decide +kernel : Nat.powMod 2 3884543013188462 282429536481=8267492713)
      (by decide +kernel : Nat.powMod 2 4241715065229312 282429536481=1) j
  rw [←shape] at power
  omega

theorem new_root (j : ℕ) : TernaryRecurrentStrips.covered (source j)=true := by
  let k := (source j)/282429536481
  have h := Nat.mod_add_div (source j) 282429536481
  rw [coordinate j] at h
  change 8267492701+282429536481*k=source j at h
  have a : TernaryRecurrentReversal.parent 15 (TernaryRecurrentReversal.cofactor 15 k)=source j := by
    rw [TernaryRecurrentStrips.affine,
      show TernaryRecurrentStrips.base 15=8267492701 by decide +kernel]
    exact h
  rw [←a]
  exact TernaryRecurrentStrips.all_covered (by decide)

private theorem physical_row (j : ℕ) : source j%288=244 := by
  have period : (2:ℕ)^(a (9*parameter j))%9=4 := by
    rw [show a (9*parameter j)=770+54*parameter j by unfold a;omega]
    exact affine_power (by decide +kernel : Nat.powMod 2 770 9=4)
      (by decide +kernel : Nat.powMod 2 54 9=1) _
  have phase : (2:ℕ)^(a (9*parameter j))%32=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by unfold a;omega : 5≤a (9*parameter j)))
  rw [←shape] at period phase
  omega

private theorem book_rejected (j : ℕ) : OriginalSingleBook.accepts (parameter j)=false := by
  have residue : parameter j%4782969=3608504 := by unfold parameter;omega
  have cells : OriginalSingleBook.rows.all
      (fun w=>decide (w.period∣4782969 ∧ 3608504%w.period≠w.first))=true := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨w,mem,ok⟩ := List.any_eq_true.mp yes
  obtain ⟨div,off⟩ := of_decide_eq_true (List.all_eq_true.mp cells w mem)
  have declared := beq_iff_eq.mp ok
  rw [←Nat.mod_mod_of_dvd _ div,residue] at declared
  exact off declared

private theorem no_mixed_phase (s : ℕ) : ¬MixedSecondCofinalPurchase.Phase (9*s) := by
  intro hit
  have congr : (2:ℕ)^(MixedSecondTrajectory.m (9*s)+12) ≡ 23987 [MOD 3^186] := by
    change (2:ℕ)^(MixedSecondTrajectory.m (9*s)+12)%3^186=23987%3^186
    rw [Nat.mod_eq_of_lt (by decide +kernel : (23987:ℕ)<3^186)]
    exact hit
  have smaller := congr.of_dvd (Nat.pow_dvd_pow 3 (by decide : 4≤186))
  change (2:ℕ)^(MixedSecondTrajectory.m (9*s)+12)%81=11 at smaller
  have orbit : (2:ℕ)^(MixedSecondTrajectory.m (9*s)+12)%81=20 := by
    rw [show MixedSecondTrajectory.m (9*s)+12=781+54*s by unfold MixedSecondTrajectory.m;omega]
    exact affine_power (by decide +kernel : Nat.powMod 2 781 81=20)
      (by decide +kernel : Nat.powMod 2 54 81=1) s
  rw [orbit] at smaller
  contradiction

theorem previous_root_false (j : ℕ) : HeightTwoChainFrontier.root (source j)=false := by
  let s := parameter j
  let b := source j
  let t:=(9*s-7)/11
  have rem : s%22528=2 := by unfold s parameter;omega
  have eq : 9*s=7+11*t := by unfold t;omega
  have late : 20≤t := by unfold t s parameter;omega
  have addr : b=CommonRankMixedCentre.B t := by
    change B (9*s)=CommonRankMixedCentre.B t
    rw [eq,MixedForwardWall.shape]
  have exactOff := MixedForwardWall.rejected t late
  rw [←addr] at exactOff
  obtain ⟨invOff,sixOff⟩ := MixedCurrentStrict.unrelated s
  obtain ⟨oldOff,tabOff⟩ := OriginalSingleStrict.old_false s rem
  have exp : b+12=2^(a (9*s)) := shape j
  have idx : (a (9*s)-770)/54=s := by unfold a;omega
  have singles : OriginalSinglePurchase.covers b=false := by
    simp [OriginalSinglePurchase.covers,exp,Nat.log2_two_pow,idx,book_rejected j,s]
  have zeroOff : OriginalZeroFrontier.accepts s=false := by
    apply decide_eq_false
    unfold s parameter
    omega
  have zero : OriginalZeroFrontier.covers b=false := by
    simp [OriginalZeroFrontier.covers,exp,Nat.log2_two_pow,idx,zeroOff]
  have row : b%288=244 := physical_row j
  have two : OriginalTwoRowDonation.covered b=false := by
    apply decide_eq_false
    change ¬(b%589824=128971 ∨ b%147456=119602)
    omega
  have more : b%1152≠946 := by omega
  have one : HeightTwoLargePurchase.covered b=false := by simp [HeightTwoLargePurchase.covered,more]
  have both : HeightTwoChainBook.covered b=false := by simp [HeightTwoChainBook.covered,more]
  change HeightTwoChainFrontier.root b=false
  change CommonPredecessorWallet.hit b=false at invOff
  change TernaryDonorGuard.covered b=false at sixOff
  change OriginalPaidCallers.bought b=false at oldOff
  change MixedAllElevenPurchase.covered b=false at tabOff
  simp [HeightTwoChainFrontier.root,HeightTwoLargeFrontier.root,HeightTwoLargeFrontier.previous,
    OriginalZeroFrontier.root,MixedCurrentParentUnion.root,TernaryDonorGuard.root,MixedPredecessorGuard.root,
    exactOff,invOff,sixOff,oldOff,tabOff,singles,zero,two,one,both]

theorem strict (j : ℕ) : frontier (source j)=∅ ∧
    witness j∈HeightTwoChainFrontier.frontier (source j) := by
  let s:=parameter j
  let b:=source j
  let t:=(9*s-7)/11
  have rem : s%22528=2 := by unfold s parameter;omega
  have eq : 9*s=7+11*t := by unfold t;omega
  have late : 20≤t := by unfold t s parameter;omega
  have before := MixedCurrentStrict.physical t late
  have cut : witness j∈BoundedRepresentativePurchase.cut MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size b := by
    change MixedSecondTrajectory.d (9*s)∈BoundedRepresentativePurchase.cut _ _ (B (9*s))
    rw [eq]
    exact before
  obtain ⟨named,inside⟩ := mem_filter.mp cut
  have off : ¬MixedSecondGuardedCriterion.Buy W b (witness j) := by
    rintro ⟨_,test,_⟩
    change MixedSecondCofinalPurchase.Phase
      (MixedSecondGuardedCriterion.index (MixedSecondTrajectory.d (9*s))) at test
    rw [MixedSecondGuardedCriterion.index_d] at test
    exact no_mixed_phase s test
  constructor
  · simp [frontier,root,BoundedRepresentativePurchase.guarded,new_root j]
  change witness j∈BoundedRepresentativePurchase.guarded HeightTwoChainFrontier.root HeightTwoChainWall.callbacks
    ReverseTypedFrontier.size b
  rw [BoundedRepresentativePurchase.guarded,if_neg (by simp [b,previous_root_false j])]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨named,off⟩,inside⟩

#print axioms criterion
#print axioms subset
#print axioms new_root
#print axioms previous_root_false
#print axioms strict
end CollatzConjecture.TernaryRecurrentFrontier
