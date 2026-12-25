import Collatz.Community.Ledger.TernaryRecurrentReversalFull
import Collatz.Community.Ledger.SingleHeightTowerElimination

/-! # Phase-matched recurrent full-cofactor payments at the unchanged height-three rank

Formalizes n-db623a64d3 (part lean-7ea69e6f90fe). For `n v : ℕ` with
`(2^n*v) % 729 = 531` and `(3^n*v) % 8388608 = 6034613`, the donor
`C = 1675 + 2304*((2^n*v)/729)` and the height-three parent
`B = (3^(n+5)*v + 22577)/131072 = 244 + 576*(19 + 27*((3^n*v)/8388608))` satisfy
`T^[n+25] C = 9*B - 1` and `T^[n+25] (9*C - 1) = B` (`T = shortcutStep`).
Under `globalMultiplier L * 2^(n+25) ≤ 3^(n+9)` the donor is strictly cheaper than `B` at
`CollatzSingleHeightReduction.weight L`, so `TriplingAgreementBelowWith (weight L) P B` pays
`Q P B`. The full cofactor class `v = v0 n + 6115295232*q` (all `q`) satisfies the conditions,
its parents form the progression `t0 n + 3^(n+9)*q` of height-three indices, and the fee premise
holds for every `n ≥ 2*(Nat.log 2 M + 26)`.
-/

namespace CollatzConjecture.PhaseMatchedRecurrentHeightThree

open Function TriplingNineStackedThree EvenCoverActualParent
open ThreeLowPairRank (Q)
local notation "SW" => CollatzSingleHeightReduction.weight
open SingleHeightTowerElimination (globalMultiplier weight_le_mul weight_h3)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

def Conditions (n v : ℕ) : Prop := (2^n*v)%729=531 ∧ (3^n*v)%8388608=6034613

def donorAt (k : ℕ) := 1675+2304*k

def donor (n v : ℕ) := donorAt ((2^n*v)/729)

def parent (n v : ℕ) := (3^(n+5)*v+22577)/131072

def cofactorBase (n : ℕ) :
    {v : ℕ // v ≡ 531*365^n [MOD 729] ∧ v ≡ 6034613*2796203^n [MOD 8388608]} :=
  Nat.chineseRemainder (by decide : (729:ℕ).Coprime 8388608) (531*365^n) (6034613*2796203^n)

def cofactor (n q : ℕ) := (cofactorBase n).val+6115295232*q

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n q : ℕ) : Conditions n (cofactor n q) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n q ≡ (cofactorBase n).val [MOD 729] := by
    change ((cofactorBase n).val+6115295232*q)%729=(cofactorBase n).val%729
    omega
  have shift2 : cofactor n q ≡ (cofactorBase n).val [MOD 8388608] := by
    change ((cofactorBase n).val+6115295232*q)%8388608=(cofactorBase n).val%8388608
    omega
  exact ⟨phase_mul (by decide : 2*365 ≡ 1 [MOD 729]) (shift1.trans left),
    phase_mul (by decide : 3*2796203 ≡ 1 [MOD 8388608]) (shift2.trans right)⟩

theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

theorem donor_pos (n v : ℕ) : 0<donor n v := by unfold donor donorAt; omega

theorem donor_unit (n v : ℕ) : donor n v%9=1 := by unfold donor donorAt; omega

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

/-- The new 17-step suffix: parity words `01111000000100001` and `00100101000011000`. -/
theorem suffix (j : ℕ) :
    shortcutStep^[17] (3*(5301+131072*j)-1)=89+2187*j ∧
      shortcutStep^[17] (5301+131072*j-1)=10+243*j := by
  have l : 3*(5301+131072*j)-1=15902+2^17*(3*j) := by omega
  have r : 5301+131072*j-1=5300+2^17*j := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[17] 15902=89 by decide +kernel,
      show shortcutStep^[17] 5300=10 by decide +kernel,
      show shortcutSlope 17 15902=729 by decide +kernel,
      show shortcutSlope 17 5300=243 by decide +kernel]
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    let j := (3^n*v)/8388608
    let k := (2^n*v)/729
    531+729*k=2^n*v ∧ 6034613+8388608*j=3^n*v ∧
      131072*parent n v=3^(n+5)*v+22577 ∧ parent n v=244+576*(19+27*j) ∧
      81*donor n v+261=256*2^n*v := by
  obtain ⟨h2,h3⟩ := hit
  let j := (3^n*v)/8388608
  let k := (2^n*v)/729
  have E2 : 531+729*k=2^n*v := by
    have e := Nat.mod_add_div (2^n*v) 729
    rwa [h2] at e
  have E3 : 6034613+8388608*j=3^n*v := by
    have e := Nat.mod_add_div (3^n*v) 8388608
    rwa [h3] at e
  have p5 : 3^(n+5)*v=243*(3^n*v) := by rw [pow_add]; ring
  have exactB : 131072*(244+576*(19+27*j))=3^(n+5)*v+22577 := by
    rw [p5,←E3]; ring
  have B : parent n v=244+576*(19+27*j) := by
    unfold parent
    rw [←exactB,Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨E2,E3,by rw [B]; exact exactB,B,?_⟩
  change 81*donorAt k+261=256*2^n*v
  calc
    _ = 256*(531+729*k) := by unfold donorAt;ring
    _ = 256*(2^n*v) := by rw [E2]
    _ = _ := by ring

theorem parent_row {n v : ℕ} (hit : Conditions n v) :
    parent n v=244+576*(19+27*((3^n*v)/8388608)) := (addresses hit).2.2.2.1

theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[17+n+8] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[17+n+8] (9*donor n v-1)=parent n v := by
  obtain ⟨E2,E3,_,B,_⟩ := addresses hit
  obtain ⟨x,y⟩ := firstEight ((2^n*v)/729)
  have pos := cofactor_pos hit
  have w : 3^n*v=5301+131072*(46+64*((3^n*v)/8388608)) := by omega
  obtain ⟨doneX,doneY⟩ := suffix (46+64*((3^n*v)/8388608))
  have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
  have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
  have bx : 89+2187*(46+64*((3^n*v)/8388608))=9*parent n v-1 := by rw [B]; omega
  have by' : 10+243*(46+64*((3^n*v)/8388608))=parent n v := by rw [B]; omega
  change shortcutStep^[17+n+8] (donorAt ((2^n*v)/729))=9*parent n v-1 ∧
    shortcutStep^[17+n+8] (9*donorAt ((2^n*v)/729)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,w,doneX,bx]
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,w,doneY,by']

theorem synchronized' {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[n+25] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[n+25] (9*donor n v-1)=parent n v := by
  rw [show n+25=17+n+8 by omega]
  exact synchronized hit

/-- Exact strict fee at the single-height rank, from the premise `M*2^(n+25) ≤ 3^(n+9)`. -/
theorem strict_fee {M n v : ℕ} (hit : Conditions n v) (rate : M*2^(n+25)≤3^(n+9)) :
    M*donor n v<parent n v := by
  obtain ⟨_,_,hB,_,hC⟩ := addresses hit
  have smaller : 81*donor n v≤256*2^n*v := by omega
  have p25 : (2:ℕ)^(n+25)=131072*256*2^n := by rw [pow_add]; norm_num; ring
  have p9 : (3:ℕ)^(n+9)=81*3^(n+5) := by
    rw [show n+9=(n+5)+4 by omega,pow_add]; norm_num; ring
  apply Nat.lt_of_mul_lt_mul_left (a:=81*131072)
  calc
    _ = 131072*M*(81*donor n v) := by ring
    _ ≤ 131072*M*(256*2^n*v) := Nat.mul_le_mul_left _ smaller
    _ = (M*2^(n+25))*v := by rw [p25]; ring
    _ ≤ 3^(n+9)*v := Nat.mul_le_mul_right _ rate
    _ = 81*(3^(n+5)*v) := by rw [p9]; ring
    _ < 81*(3^(n+5)*v+22577) := by omega
    _ = 81*(131072*parent n v) := by rw [hB]
    _ = _ := by ring

private theorem inv_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
      rw [iterate_succ_apply]
      exact (inv n).trans (inv_iterate inv k (shortcutStep n))

/-- Payment at the unchanged height-three rank `CollatzSingleHeightReduction.weight L`. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L n v : ℕ} (lp : 0<L)
    (hit : Conditions n v) (rate : globalMultiplier L*2^(n+25)≤3^(n+9))
    (below : TriplingAgreementBelowWith (SW L) P (parent n v)) : Q P (parent n v) := by
  have row := parent_row hit
  have fee : SW L (donor n v)<SW L (parent n v) := by
    rw [row,weight_h3,←row]
    exact (weight_le_mul lp _).trans_lt (strict_fee hit rate)
  have pay := below _ (donor_pos n v) (donor_unit n v) fee
  obtain ⟨lower,upper⟩ := synchronized hit
  have lo := inv_iterate inv (17+n+8) (donor n v)
  have hi := inv_iterate inv (17+n+8) (9*donor n v-1)
  rw [lower] at lo
  rw [upper] at hi
  exact hi.symm.trans (pay.symm.trans lo)

/-! ## The full cofactor class -/

def base (n : ℕ) := parent n (cofactor n 0)

/-- Height-three index of `B(n, v0 n)`. -/
def t0 (n : ℕ) := (base n-244)/576

theorem parent_affine (n q : ℕ) : parent n (cofactor n q)=base n+64*3^(n+11)*q := by
  have h := (addresses (phases n q)).2.2.1
  have h0 := (addresses (phases n 0)).2.2.1
  change 131072*base n=3^(n+5)*cofactor n 0+22577 at h0
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(131072:ℕ))
  calc
    _ = 3^(n+5)*cofactor n q+22577 := h
    _ = (3^(n+5)*cofactor n 0+22577)+131072*(64*3^(n+11)*q) := by
      rw [show n+11=(n+5)+6 by omega,pow_add (3:ℕ) (n+5) 6]
      unfold cofactor
      norm_num
      ring
    _ = _ := by rw [←h0]; ring

theorem base_row (n : ℕ) : base n=244+576*t0 n := by
  have h := parent_row (phases n 0)
  change base n=_ at h
  unfold t0
  omega

theorem index_affine (n q : ℕ) : parent n (cofactor n q)=244+576*(t0 n+3^(n+9)*q) := by
  rw [parent_affine,base_row,show n+11=(n+9)+2 by omega,pow_add]
  ring

/-- Every member of the full cofactor class is paid, with no upper bound on `q`. -/
theorem all_cofactors_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L n : ℕ}
    (lp : 0<L) (rate : globalMultiplier L*2^(n+25)≤3^(n+9)) (q : ℕ)
    (below : TriplingAgreementBelowWith (SW L) P (244+576*(t0 n+3^(n+9)*q))) :
    Q P (244+576*(t0 n+3^(n+9)*q)) := by
  rw [←index_affine] at below ⊢
  exact paid inv lp (phases n q) rate below

/-! ## An explicit safe threshold for the fee premise -/

private theorem three_pow_ge (m r : ℕ) : 2^(3*m+r)≤3^(2*m+r) := by
  rw [pow_add,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^3≤3^2) m)
    (Nat.pow_le_pow_left (by decide) r)

theorem rate_of_threshold {M n : ℕ} (large : 2*(Nat.log 2 M+26)≤n) :
    M*2^(n+25)≤3^(n+9) := by
  set a := Nat.log 2 M+1 with ha
  have hM : M<2^a := Nat.lt_pow_succ_log_self (by decide) M
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le large
  have key : 2^(3*(a+25)+r)≤3^(2*(a+25)+r) := three_pow_ge (a+25) r
  have e1 : 2*(Nat.log 2 M+26)+r=2*(a+25)+r := by omega
  calc
    M*2^(2*(Nat.log 2 M+26)+r+25) ≤ 2^a*2^(2*(Nat.log 2 M+26)+r+25) :=
      Nat.mul_le_mul_right _ hM.le
    _ = 2^(3*(a+25)+r) := by rw [←pow_add]; congr 1; omega
    _ ≤ 3^(2*(a+25)+r) := key
    _ ≤ 3^(2*(Nat.log 2 M+26)+r+9) := Nat.pow_le_pow_right (by decide) (by omega)

/-- For every `L > 0` and every `n ≥ 2*(log₂ M + 26)`, `M = globalMultiplier L`, the whole
cofactor class `t = t0 n + 3^(n+9)*q` of height-three parents is paid at `weight L`. -/
theorem eventual_full_class_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L n : ℕ}
    (lp : 0<L) (large : 2*(Nat.log 2 (globalMultiplier L)+26)≤n) (q : ℕ)
    (below : TriplingAgreementBelowWith (SW L) P (244+576*(t0 n+3^(n+9)*q))) :
    Q P (244+576*(t0 n+3^(n+9)*q)) :=
  all_cofactors_paid inv lp (rate_of_threshold large) q below

end CollatzConjecture.PhaseMatchedRecurrentHeightThree
