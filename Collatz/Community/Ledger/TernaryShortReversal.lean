import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Mathlib.Data.Nat.Factorization.Basic

/-! Two short recurrent synchronized reversals through the loop `x+1 = 9(y+1)`.
Donor `C` (row 303, tariff 81000) has prefix word 1101111011 (C=667+9216k) or
1101110111 (C=91+9216k). After ten steps the pair is `(9M-1, M-1)`; with `M=2^n v`
both arms take `n` odd steps to `(9w-1, w-1)`, `w=3^n v`; the five-step suffix 01001
(`w=3+32j`) ends at `(9B-1, B)`, `B=1+9j`. Total clock `n+15`; the parent strip is a
pure ternary class modulo `3^(n+10)`, affordable at the floor tariff for `n ≥ 5`
(modulus `3^15`; the earlier recurrent family starts at `3^19`). -/

namespace CollatzConjecture.TernaryShortReversalA
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

/-- Donor `C`: row 303 at the ordinary tariff 81000. -/
def donorAt (k : ℕ) := 667+9216*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%6561=476 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 476*3281^n [MOD 6561] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (6561:ℕ).Coprime 32) (476*3281^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+209952*j

def parent (n v : ℕ) := (3^(n+2)*v+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/6561)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 6561] := by
    change ((cofactorBase n).val+209952*j)%6561=(cofactorBase n).val%6561
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+209952*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*3281 ≡ 1 [MOD 6561]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem firstTen (k : ℕ) :
    shortcutStep^[10] (donorAt k)=9*(476+6561*k)-1 ∧
      shortcutStep^[10] (9*donorAt k-1)=476+6561*k-1 := by
  have lower : donorAt k=667+2^10*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=882+2^10*(5+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[10] 667=4283 by decide +kernel,
      show shortcutStep^[10] 882=70 by decide +kernel,
      show shortcutSlope 10 667=6561 by decide +kernel,
      show shortcutSlope 10 882=81 by decide +kernel]
  omega

private theorem suffix (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*j) := by omega
  have r : 3+32*j-1=2+2^5*j := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    let j := (3^n*v)/32
    let k := (2^n*v)/6561
    parent n v=parentAt j ∧ 476+6561*k=2^n*v ∧ 3+32*j=3^n*v ∧
      32*parent n v=9*3^n*v+5 ∧ 729*donor n v+1181=1024*2^n*v := by
  obtain ⟨h2,h3⟩ := hit
  let j := (3^n*v)/32
  let k := (2^n*v)/6561
  have E2 : 476+6561*k=2^n*v := by
    have e := Nat.mod_add_div (2^n*v) 6561
    rwa [h2] at e
  have E3 : 3+32*j=3^n*v := by
    have e := Nat.mod_add_div (3^n*v) 32
    rwa [h3] at e
  have exactB : 32*parentAt j=9*3^n*v+5 := by
    calc
      _ = 9*(3+32*j)+5 := by unfold parentAt;ring
      _ = _ := by rw [E3];ring
  have B : parent n v=parentAt j := by
    unfold parent
    rw [pow_add,show (3:ℕ)^2=9 by decide]
    have rewritten : 3^n*9*v+5=32*parentAt j := by
      calc
        _ = 9*3^n*v+5 := by ring
        _ = _ := exactB.symm
    rw [rewritten,Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨B,E2,E3,by rwa [B],?_⟩
  change 729*donorAt k+1181=1024*2^n*v
  calc
    _ = 1024*(476+6561*k) := by unfold donorAt;ring
    _ = _ := by rw [E2];ring

/-- Both arms take the same `5+n+10` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+10] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+10] (9*donor n v-1)=parent n v := by
  let j := (3^n*v)/32
  let k := (2^n*v)/6561
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := firstTen k
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffix j
  have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
  have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
  change shortcutStep^[5+n+10] (donorAt k)=9*parent n v-1 ∧
    shortcutStep^[5+n+10] (9*donorAt k-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate_floor {n : ℕ} (large : 5≤n) :
    2654208000*2^n≤399112191*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (2654208000:ℕ)*2^5≤399112191*3^5 := by decide +kernel
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  calc
    _ = (2654208000*2^5)*2^t := by rw [pow_add]; ring
    _ ≤ (399112191*3^5)*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

private theorem rate_same {n : ℕ} (large : 4≤n) :
    32768*2^n≤6561*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (32768:ℕ)*2^4≤6561*3^4 := by decide +kernel
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  calc
    _ = (32768*2^4)*2^t := by rw [pow_add]; ring
    _ ≤ (6561*3^4)*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have smaller : 729*donor n v<1024*2^n*v := by omega
  have cmp := Nat.mul_le_mul_right v (rate_floor large)
  apply Nat.lt_of_mul_lt_mul_left (a:=23328)
  calc
    _ = 2592000*(729*donor n v) := by ring
    _ < 2592000*(1024*2^n*v) := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _ = 2654208000*2^n*v := by ring
    _ ≤ 399112191*3^n*v := cmp
    _ = 44345799*(9*3^n*v) := by ring
    _ ≤ 44345799*(32*parent n v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Equal tariff: the donor is below the parent already from `n = 4`. -/
theorem donor_lt_parent {n v : ℕ} (large : 4≤n) (hit : Conditions n v) :
    donor n v<parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have smaller : 729*donor n v<1024*2^n*v := by omega
  have cmp := Nat.mul_le_mul_right v (rate_same large)
  apply Nat.lt_of_mul_lt_mul_left (a:=23328)
  calc
    _ = 32*(729*donor n v) := by ring
    _ < 32*(1024*2^n*v) := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _ = 32768*2^n*v := by ring
    _ ≤ 6561*3^n*v := cmp
    _ = 729*(9*3^n*v) := by ring
    _ ≤ 729*(32*parent n v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (hit : Conditions n v) (fit : 81000*donor n v<W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) := by
  have pos : 0<donor n v := by unfold donor donorAt;omega
  have unit : donor n v%9=1 := by unfold donor donorAt;omega
  have ord : donor n v%144=91 ∧ donor n v%128≠43 := by unfold donor donorAt;omega
  have cost := HeightTwoLiteralPrice.donor (Or.inl ord)
  have fee : W (donor n v)<W (parent n v) := by rw [cost];exact fit
  have paid := below _ pos unit fee
  obtain ⟨lower,upper⟩ := synchronized hit
  have lo := transport (i:=5+n+10) (j:=0) inv lower
  have hi := transport (i:=5+n+10) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- Callers priced at least `81000 B` (ordinary row 303 and dearer) already from `n = 4`. -/
theorem original_same {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 81000*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((Nat.mul_lt_mul_of_pos_left (donor_lt_parent large hit) (by decide)).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+10))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+10)*j := by
  have h := (addresses (phases n j)).2.2.2.1
  have h0 := (addresses (phases n 0)).2.2.2.1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(32:ℕ))
  calc
    _ = 9*3^n*cofactor n j+5 := h
    _ = (9*3^n*cofactor n 0+5)+32*(3^(n+10)*j) := by
      rw [pow_add (3:ℕ) n 10]
      unfold cofactor
      norm_num <;> ring
    _ = _ := by rw [←h0]; ring

#print axioms phases
#print axioms synchronized
#print axioms strict_original_fee
#print axioms original
#print axioms original_same
#print axioms affine
end CollatzConjecture.TernaryShortReversalA

namespace CollatzConjecture.TernaryShortReversalB
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

/-- Donor `C`: row 303 at the ordinary tariff 81000. -/
def donorAt (k : ℕ) := 91+9216*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%6561=66 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 66*3281^n [MOD 6561] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (6561:ℕ).Coprime 32) (66*3281^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+209952*j

def parent (n v : ℕ) := (3^(n+2)*v+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/6561)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 6561] := by
    change ((cofactorBase n).val+209952*j)%6561=(cofactorBase n).val%6561
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+209952*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*3281 ≡ 1 [MOD 6561]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem firstTen (k : ℕ) :
    shortcutStep^[10] (donorAt k)=9*(66+6561*k)-1 ∧
      shortcutStep^[10] (9*donorAt k-1)=66+6561*k-1 := by
  have lower : donorAt k=91+2^10*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=818+2^10*(0+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[10] 91=593 by decide +kernel,
      show shortcutStep^[10] 818=65 by decide +kernel,
      show shortcutSlope 10 91=6561 by decide +kernel,
      show shortcutSlope 10 818=81 by decide +kernel]
  omega

private theorem suffix (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*j) := by omega
  have r : 3+32*j-1=2+2^5*j := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    let j := (3^n*v)/32
    let k := (2^n*v)/6561
    parent n v=parentAt j ∧ 66+6561*k=2^n*v ∧ 3+32*j=3^n*v ∧
      32*parent n v=9*3^n*v+5 ∧ 729*donor n v+1245=1024*2^n*v := by
  obtain ⟨h2,h3⟩ := hit
  let j := (3^n*v)/32
  let k := (2^n*v)/6561
  have E2 : 66+6561*k=2^n*v := by
    have e := Nat.mod_add_div (2^n*v) 6561
    rwa [h2] at e
  have E3 : 3+32*j=3^n*v := by
    have e := Nat.mod_add_div (3^n*v) 32
    rwa [h3] at e
  have exactB : 32*parentAt j=9*3^n*v+5 := by
    calc
      _ = 9*(3+32*j)+5 := by unfold parentAt;ring
      _ = _ := by rw [E3];ring
  have B : parent n v=parentAt j := by
    unfold parent
    rw [pow_add,show (3:ℕ)^2=9 by decide]
    have rewritten : 3^n*9*v+5=32*parentAt j := by
      calc
        _ = 9*3^n*v+5 := by ring
        _ = _ := exactB.symm
    rw [rewritten,Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨B,E2,E3,by rwa [B],?_⟩
  change 729*donorAt k+1245=1024*2^n*v
  calc
    _ = 1024*(66+6561*k) := by unfold donorAt;ring
    _ = _ := by rw [E2];ring

/-- Both arms take the same `5+n+10` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+10] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+10] (9*donor n v-1)=parent n v := by
  let j := (3^n*v)/32
  let k := (2^n*v)/6561
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := firstTen k
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffix j
  have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
  have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
  change shortcutStep^[5+n+10] (donorAt k)=9*parent n v-1 ∧
    shortcutStep^[5+n+10] (9*donorAt k-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate_floor {n : ℕ} (large : 5≤n) :
    2654208000*2^n≤399112191*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (2654208000:ℕ)*2^5≤399112191*3^5 := by decide +kernel
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  calc
    _ = (2654208000*2^5)*2^t := by rw [pow_add]; ring
    _ ≤ (399112191*3^5)*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

private theorem rate_same {n : ℕ} (large : 4≤n) :
    32768*2^n≤6561*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (32768:ℕ)*2^4≤6561*3^4 := by decide +kernel
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  calc
    _ = (32768*2^4)*2^t := by rw [pow_add]; ring
    _ ≤ (6561*3^4)*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have smaller : 729*donor n v<1024*2^n*v := by omega
  have cmp := Nat.mul_le_mul_right v (rate_floor large)
  apply Nat.lt_of_mul_lt_mul_left (a:=23328)
  calc
    _ = 2592000*(729*donor n v) := by ring
    _ < 2592000*(1024*2^n*v) := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _ = 2654208000*2^n*v := by ring
    _ ≤ 399112191*3^n*v := cmp
    _ = 44345799*(9*3^n*v) := by ring
    _ ≤ 44345799*(32*parent n v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Equal tariff: the donor is below the parent already from `n = 4`. -/
theorem donor_lt_parent {n v : ℕ} (large : 4≤n) (hit : Conditions n v) :
    donor n v<parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have smaller : 729*donor n v<1024*2^n*v := by omega
  have cmp := Nat.mul_le_mul_right v (rate_same large)
  apply Nat.lt_of_mul_lt_mul_left (a:=23328)
  calc
    _ = 32*(729*donor n v) := by ring
    _ < 32*(1024*2^n*v) := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    _ = 32768*2^n*v := by ring
    _ ≤ 6561*3^n*v := cmp
    _ = 729*(9*3^n*v) := by ring
    _ ≤ 729*(32*parent n v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (hit : Conditions n v) (fit : 81000*donor n v<W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) := by
  have pos : 0<donor n v := by unfold donor donorAt;omega
  have unit : donor n v%9=1 := by unfold donor donorAt;omega
  have ord : donor n v%144=91 ∧ donor n v%128≠43 := by unfold donor donorAt;omega
  have cost := HeightTwoLiteralPrice.donor (Or.inl ord)
  have fee : W (donor n v)<W (parent n v) := by rw [cost];exact fit
  have paid := below _ pos unit fee
  obtain ⟨lower,upper⟩ := synchronized hit
  have lo := transport (i:=5+n+10) (j:=0) inv lower
  have hi := transport (i:=5+n+10) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- Callers priced at least `81000 B` (ordinary row 303 and dearer) already from `n = 4`. -/
theorem original_same {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 81000*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((Nat.mul_lt_mul_of_pos_left (donor_lt_parent large hit) (by decide)).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+10))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+10)*j := by
  have h := (addresses (phases n j)).2.2.2.1
  have h0 := (addresses (phases n 0)).2.2.2.1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(32:ℕ))
  calc
    _ = 9*3^n*cofactor n j+5 := h
    _ = (9*3^n*cofactor n 0+5)+32*(3^(n+10)*j) := by
      rw [pow_add (3:ℕ) n 10]
      unfold cofactor
      norm_num <;> ring
    _ = _ := by rw [←h0]; ring

#print axioms phases
#print axioms synchronized
#print axioms strict_original_fee
#print axioms original
#print axioms original_same
#print axioms affine
end CollatzConjecture.TernaryShortReversalB
