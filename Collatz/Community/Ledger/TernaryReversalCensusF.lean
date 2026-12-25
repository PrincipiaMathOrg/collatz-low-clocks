import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Mathlib.Data.Nat.Factorization.Basic

/-! Further one-run recurrent synchronized reversals `prefix 1^n suffix` found by the exact
32-step census (note n-c808d4013e). Same shape as `TernaryShortReversal`: donor `C` in row 303
at tariff 81000, both arms of `(C, 9C-1)` take the same clock to `(9B-1, B)`; each namespace
pays one parent class modulo `3^(n+c)` for every `n` from its threshold on. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

/-! Word `11011111011101011 1^n 01001`: donor `C=676891+1179648k`, loop pair `(9*(M)-1, M-1)`,
clock `n+22`, parent class modulo `3^(n+15)`, floor tariff for `n ≥ 4`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F065
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 676891+1179648*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%1594323=914837 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 914837*797162^n [MOD 1594323] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (1594323:ℕ).Coprime 32) (914837*797162^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+51018336*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/1594323)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 1594323] := by
    change ((cofactorBase n).val+51018336*j)%1594323=(cofactorBase n).val%1594323
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+51018336*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*797162 ≡ 1 [MOD 1594323]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[17] (donorAt k)=9*(914837+1594323*k)-1 ∧
      shortcutStep^[17] (9*donorAt k-1)=914837+1594323*k-1 := by
  have lower : donorAt k=676891+2^17*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=62706+2^17*(46+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[17] 676891=8233532 by decide +kernel,
      show shortcutStep^[17] 62706=9418 by decide +kernel,
      show shortcutSlope 17 676891=1594323 by decide +kernel,
      show shortcutSlope 17 62706=19683 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 914837+1594323*((2^n*v)/1594323)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 177147*donor n v+305287=131072*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+17` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+17] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+17] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/1594323)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+17] (donorAt ((2^n*v)/1594323))=9*parent n v-1 ∧
    shortcutStep^[5+n+17] (9*donorAt ((2^n*v)/1594323)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 4≤n) : 339738624000*2^n+0≤96984262413*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 4` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 4≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 339738624000*(2^n*v)+0≤96984262413*(3^n*v) := calc
    _ ≤ (339738624000*2^n+0)*v := by
      have e : (339738624000*2^n+0)*v=339738624000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (96984262413*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+17) (j:=0) inv lower
  have hi := transport (i:=5+n+17) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 4`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+15))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+15)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+51018336*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+15)*j=14348907*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F065

/-! Word `1101111110010111 1^n 01001`: donor `C=577819+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F066
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 577819+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=520626 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 520626*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (520626*265721^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+17006112*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/531441)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 531441] := by
    change ((cofactorBase n).val+17006112*j)%531441=(cofactorBase n).val%531441
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+17006112*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*265721 ≡ 1 [MOD 531441]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[16] (donorAt k)=9*(520626+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=520626+531441*k-1 := by
  have lower : donorAt k=577819+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=23026+2^16*(79+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 577819=4685633 by decide +kernel,
      show shortcutStep^[16] 23026=2306 by decide +kernel,
      show shortcutSlope 16 577819=531441 by decide +kernel,
      show shortcutSlope 16 23026=6561 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 520626+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+111405=65536*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+16` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+16] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+16] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/531441)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+16] (donorAt ((2^n*v)/531441))=9*parent n v-1 ∧
    shortcutStep^[5+n+16] (9*donorAt ((2^n*v)/531441)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 5≤n) : 169869312000*2^n+0≤32328087471*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 169869312000*(2^n*v)+0≤32328087471*(3^n*v) := calc
    _ ≤ (169869312000*2^n+0)*v := by
      have e : (169869312000*2^n+0)*v=169869312000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (32328087471*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+16) (j:=0) inv lower
  have hi := transport (i:=5+n+16) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+14))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+14)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+17006112*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+14)*j=4782969*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F066

/-! Word `1101111110011 1^n 00001`: donor `C=24859+73728k`, loop pair `(9*(M)-1, M-1)`,
clock `n+18`, parent class modulo `3^(n+11)`, floor tariff for `n ≥ 8`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F067
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 24859+73728*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=19911 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 19911*29525^n [MOD 59049] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (19911*29525^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+1889568*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/59049)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 59049] := by
    change ((cofactorBase n).val+1889568*j)%59049=(cofactorBase n).val%59049
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+1889568*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*29525 ≡ 1 [MOD 59049]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[13] (donorAt k)=9*(19911+59049*k)-1 ∧
      shortcutStep^[13] (9*donorAt k-1)=19911+59049*k-1 := by
  have lower : donorAt k=24859+2^13*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=2546+2^13*(27+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[13] 24859=179198 by decide +kernel,
      show shortcutStep^[13] 2546=227 by decide +kernel,
      show shortcutSlope 13 24859=59049 by decide +kernel,
      show shortcutSlope 13 2546=729 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(9+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (9+32*j-1)=parentAt j := by
  have l : 9*(9+32*j)-1=80+2^5*(9*(j)) := by omega
  have r : 9+32*j-1=8+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 80=8 by decide +kernel,
      show shortcutStep^[5] 8=1 by decide +kernel,
      show shortcutSlope 5 80=3 by decide +kernel,
      show shortcutSlope 5 8=3 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 19911+59049*((2^n*v)/59049)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 6561*donor n v+11013=8192*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+13` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+13] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+13] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/59049)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+13] (donorAt ((2^n*v)/59049))=9*parent n v-1 ∧
    shortcutStep^[5+n+13] (9*donorAt ((2^n*v)/59049)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 8≤n) : 21233664000*2^n+0≤1197336573*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 8` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 8≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 21233664000*(2^n*v)+0≤1197336573*(3^n*v) := calc
    _ ≤ (21233664000*2^n+0)*v := by
      have e : (21233664000*2^n+0)*v=21233664000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (1197336573*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+13) (j:=0) inv lower
  have hi := transport (i:=5+n+13) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 8`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 8≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+11))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+11)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+1889568*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+11)*j=177147*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F067

/-! Word `1101111110100 1^n 01001`: donor `C=15643+73728k`, loop pair `(3*(M)-1, M-1)`,
clock `n+18`, parent class modulo `3^(n+11)`, floor tariff for `n ≥ 8`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F068
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 15643+73728*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=12530 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 12530*29525^n [MOD 59049] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (12530*29525^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+1889568*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/59049)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 59049] := by
    change ((cofactorBase n).val+1889568*j)%59049=(cofactorBase n).val%59049
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+1889568*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*29525 ≡ 1 [MOD 59049]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[13] (donorAt k)=3*(12530+59049*k)-1 ∧
      shortcutStep^[13] (9*donorAt k-1)=12530+59049*k-1 := by
  have lower : donorAt k=15643+2^13*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=1522+2^13*(17+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[13] 15643=37589 by decide +kernel,
      show shortcutStep^[13] 1522=136 by decide +kernel,
      show shortcutSlope 13 15643=19683 by decide +kernel,
      show shortcutSlope 13 1522=729 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (3*(9+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (9+32*j-1)=parentAt j := by
  have l : 3*(9+32*j)-1=26+2^5*(3*(j)) := by omega
  have r : 9+32*j-1=8+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 8=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 8=3 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 12530+59049*((2^n*v)/59049)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 6561*donor n v+12037=8192*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+13` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+13] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+13] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/59049)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+13] (donorAt ((2^n*v)/59049))=9*parent n v-1 ∧
    shortcutStep^[5+n+13] (9*donorAt ((2^n*v)/59049)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
    have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 8≤n) : 21233664000*2^n+0≤1197336573*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 8` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 8≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 21233664000*(2^n*v)+0≤1197336573*(3^n*v) := calc
    _ ≤ (21233664000*2^n+0)*v := by
      have e : (21233664000*2^n+0)*v=21233664000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (1197336573*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+13) (j:=0) inv lower
  have hi := transport (i:=5+n+13) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 8`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 8≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+11))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+11)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+1889568*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+11)*j=177147*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F068

/-! Word `11011111101010111 1^n 01001`: donor `C=494875+1179648k`, loop pair `(9*(M)-1, M-1)`,
clock `n+22`, parent class modulo `3^(n+15)`, floor tariff for `n ≥ 4`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F069
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 494875+1179648*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%1594323=668838 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 668838*797162^n [MOD 1594323] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (1594323:ℕ).Coprime 32) (668838*797162^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+51018336*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/1594323)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 1594323] := by
    change ((cofactorBase n).val+51018336*j)%1594323=(cofactorBase n).val%1594323
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+51018336*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*797162 ≡ 1 [MOD 1594323]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[17] (donorAt k)=9*(668838+1594323*k)-1 ∧
      shortcutStep^[17] (9*donorAt k-1)=668838+1594323*k-1 := by
  have lower : donorAt k=494875+2^17*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=128498+2^17*(33+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[17] 494875=6019541 by decide +kernel,
      show shortcutStep^[17] 128498=19298 by decide +kernel,
      show shortcutSlope 17 494875=1594323 by decide +kernel,
      show shortcutSlope 17 128498=19683 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 668838+1594323*((2^n*v)/1594323)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 177147*donor n v+312711=131072*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+17` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+17] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+17] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/1594323)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+17] (donorAt ((2^n*v)/1594323))=9*parent n v-1 ∧
    shortcutStep^[5+n+17] (9*donorAt ((2^n*v)/1594323)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 4≤n) : 339738624000*2^n+0≤96984262413*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 4` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 4≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 339738624000*(2^n*v)+0≤96984262413*(3^n*v) := calc
    _ ≤ (339738624000*2^n+0)*v := by
      have e : (339738624000*2^n+0)*v=339738624000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (96984262413*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+17) (j:=0) inv lower
  have hi := transport (i:=5+n+17) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 4`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+15))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+15)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+51018336*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+15)*j=14348907*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F069

/-! Word `11011111101011 1^n 00001`: donor `C=126235+147456k`, loop pair `(9*(M)-1, M-1)`,
clock `n+19`, parent class modulo `3^(n+12)`, floor tariff for `n ≥ 7`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F070
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 126235+147456*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=151655 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 151655*88574^n [MOD 177147] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (151655*88574^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+5668704*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/177147)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 177147] := by
    change ((cofactorBase n).val+5668704*j)%177147=(cofactorBase n).val%177147
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+5668704*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*88574 ≡ 1 [MOD 177147]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[14] (donorAt k)=9*(151655+177147*k)-1 ∧
      shortcutStep^[14] (9*donorAt k-1)=151655+177147*k-1 := by
  have lower : donorAt k=126235+2^14*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=5618+2^14*(69+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 126235=1364894 by decide +kernel,
      show shortcutStep^[14] 5618=751 by decide +kernel,
      show shortcutSlope 14 126235=177147 by decide +kernel,
      show shortcutSlope 14 5618=2187 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(9+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (9+32*j-1)=parentAt j := by
  have l : 9*(9+32*j)-1=80+2^5*(9*(j)) := by omega
  have r : 9+32*j-1=8+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 80=8 by decide +kernel,
      show shortcutStep^[5] 8=1 by decide +kernel,
      show shortcutSlope 5 80=3 by decide +kernel,
      show shortcutSlope 5 8=3 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 151655+177147*((2^n*v)/177147)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 19683*donor n v+32015=16384*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+14` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+14] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+14] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/177147)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+14] (donorAt ((2^n*v)/177147))=9*parent n v-1 ∧
    shortcutStep^[5+n+14] (9*donorAt ((2^n*v)/177147)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 7≤n) : 42467328000*2^n+0≤3592009719*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 7` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 7≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 42467328000*(2^n*v)+0≤3592009719*(3^n*v) := calc
    _ ≤ (42467328000*2^n+0)*v := by
      have e : (42467328000*2^n+0)*v=42467328000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (3592009719*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+14) (j:=0) inv lower
  have hi := transport (i:=5+n+14) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 7`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 7≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+12))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+12)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+5668704*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+12)*j=531441*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F070

/-! Word `1101111111000111 1^n 01001`: donor `C=103195+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F071
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 103195+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=92982 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 92982*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (92982*265721^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+17006112*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/531441)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 531441] := by
    change ((cofactorBase n).val+17006112*j)%531441=(cofactorBase n).val%531441
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+17006112*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*265721 ≡ 1 [MOD 531441]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[16] (donorAt k)=9*(92982+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=92982+531441*k-1 := by
  have lower : donorAt k=103195+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=11250+2^16*(14+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 103195=836837 by decide +kernel,
      show shortcutStep^[16] 11250=1127 by decide +kernel,
      show shortcutSlope 16 103195=531441 by decide +kernel,
      show shortcutSlope 16 11250=6561 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 92982+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+106797=65536*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+16` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+16] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+16] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/531441)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+16] (donorAt ((2^n*v)/531441))=9*parent n v-1 ∧
    shortcutStep^[5+n+16] (9*donorAt ((2^n*v)/531441)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 5≤n) : 169869312000*2^n+0≤32328087471*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 169869312000*(2^n*v)+0≤32328087471*(3^n*v) := calc
    _ ≤ (169869312000*2^n+0)*v := by
      have e : (169869312000*2^n+0)*v=169869312000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (32328087471*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+16) (j:=0) inv lower
  have hi := transport (i:=5+n+16) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+14))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+14)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+17006112*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+14)*j=4782969*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F071

/-! Word `1101111111001 1^n 00001`: donor `C=66331+73728k`, loop pair `(9*(M)-1, M-1)`,
clock `n+18`, parent class modulo `3^(n+11)`, floor tariff for `n ≥ 8`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F072
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 66331+73728*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=53126 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 53126*29525^n [MOD 59049] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (53126*29525^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+1889568*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/59049)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 59049] := by
    change ((cofactorBase n).val+1889568*j)%59049=(cofactorBase n).val%59049
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+1889568*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*29525 ≡ 1 [MOD 59049]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[13] (donorAt k)=9*(53126+59049*k)-1 ∧
      shortcutStep^[13] (9*donorAt k-1)=53126+59049*k-1 := by
  have lower : donorAt k=66331+2^13*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=7154+2^13*(72+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[13] 66331=478133 by decide +kernel,
      show shortcutStep^[13] 7154=637 by decide +kernel,
      show shortcutSlope 13 66331=59049 by decide +kernel,
      show shortcutSlope 13 7154=729 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(9+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (9+32*j-1)=parentAt j := by
  have l : 9*(9+32*j)-1=80+2^5*(9*(j)) := by omega
  have r : 9+32*j-1=8+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 80=8 by decide +kernel,
      show shortcutStep^[5] 8=1 by decide +kernel,
      show shortcutSlope 5 80=3 by decide +kernel,
      show shortcutSlope 5 8=3 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 53126+59049*((2^n*v)/59049)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 6561*donor n v+10501=8192*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+13` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+13] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+13] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/59049)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+13] (donorAt ((2^n*v)/59049))=9*parent n v-1 ∧
    shortcutStep^[5+n+13] (9*donorAt ((2^n*v)/59049)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 8≤n) : 21233664000*2^n+0≤1197336573*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 8` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 8≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 21233664000*(2^n*v)+0≤1197336573*(3^n*v) := calc
    _ ≤ (21233664000*2^n+0)*v := by
      have e : (21233664000*2^n+0)*v=21233664000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (1197336573*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+13) (j:=0) inv lower
  have hi := transport (i:=5+n+13) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 8`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 8≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+11))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+11)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+1889568*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+11)*j=177147*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F072

/-! Word `1101111111010011 1^n 01001`: donor `C=453403+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F073
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 453403+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=408525 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 408525*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (408525*265721^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+17006112*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/531441)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 531441] := by
    change ((cofactorBase n).val+17006112*j)%531441=(cofactorBase n).val%531441
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+17006112*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*265721 ≡ 1 [MOD 531441]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[16] (donorAt k)=9*(408525+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=408525+531441*k-1 := by
  have lower : donorAt k=453403+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=17394+2^16*(62+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 453403=3676724 by decide +kernel,
      show shortcutStep^[16] 17394=1742 by decide +kernel,
      show shortcutSlope 16 453403=531441 by decide +kernel,
      show shortcutSlope 16 17394=6561 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 408525+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+100653=65536*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+16` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+16] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+16] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/531441)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+16] (donorAt ((2^n*v)/531441))=9*parent n v-1 ∧
    shortcutStep^[5+n+16] (9*donorAt ((2^n*v)/531441)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 5≤n) : 169869312000*2^n+0≤32328087471*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 169869312000*(2^n*v)+0≤32328087471*(3^n*v) := calc
    _ ≤ (169869312000*2^n+0)*v := by
      have e : (169869312000*2^n+0)*v=169869312000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (32328087471*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+16) (j:=0) inv lower
  have hi := transport (i:=5+n+16) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+14))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+14)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+17006112*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+14)*j=4782969*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F073

/-! Word `11011111110101011 1^n 01001`: donor `C=674587+1179648k`, loop pair `(9*(M)-1, M-1)`,
clock `n+22`, parent class modulo `3^(n+15)`, floor tariff for `n ≥ 4`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F074
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 674587+1179648*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%1594323=911723 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 911723*797162^n [MOD 1594323] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (1594323:ℕ).Coprime 32) (911723*797162^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+51018336*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/1594323)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 1594323] := by
    change ((cofactorBase n).val+51018336*j)%1594323=(cofactorBase n).val%1594323
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+51018336*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*797162 ≡ 1 [MOD 1594323]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[17] (donorAt k)=9*(911723+1594323*k)-1 ∧
      shortcutStep^[17] (9*donorAt k-1)=911723+1594323*k-1 := by
  have lower : donorAt k=674587+2^17*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=41970+2^17*(46+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[17] 674587=8205506 by decide +kernel,
      show shortcutStep^[17] 41970=6304 by decide +kernel,
      show shortcutSlope 17 674587=1594323 by decide +kernel,
      show shortcutSlope 17 41970=19683 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 911723+1594323*((2^n*v)/1594323)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 177147*donor n v+293767=131072*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+17` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+17] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+17] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/1594323)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+17] (donorAt ((2^n*v)/1594323))=9*parent n v-1 ∧
    shortcutStep^[5+n+17] (9*donorAt ((2^n*v)/1594323)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 4≤n) : 339738624000*2^n+0≤96984262413*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 4` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 4≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 339738624000*(2^n*v)+0≤96984262413*(3^n*v) := calc
    _ ≤ (339738624000*2^n+0)*v := by
      have e : (339738624000*2^n+0)*v=339738624000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (96984262413*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+17) (j:=0) inv lower
  have hi := transport (i:=5+n+17) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 4`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+15))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+15)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+51018336*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+15)*j=14348907*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F074

/-! Word `1101111111011001 1^n 01001`: donor `C=490267+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F075
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 490267+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=441740 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 441740*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (441740*265721^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+17006112*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/531441)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 531441] := by
    change ((cofactorBase n).val+17006112*j)%531441=(cofactorBase n).val%531441
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+17006112*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*265721 ≡ 1 [MOD 531441]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[16] (donorAt k)=9*(441740+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=441740+531441*k-1 := by
  have lower : donorAt k=490267+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=21490+2^16*(67+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 490267=3975659 by decide +kernel,
      show shortcutStep^[16] 21490=2152 by decide +kernel,
      show shortcutSlope 16 490267=531441 by decide +kernel,
      show shortcutSlope 16 21490=6561 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 441740+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+96557=65536*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+16` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+16] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+16] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/531441)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+16] (donorAt ((2^n*v)/531441))=9*parent n v-1 ∧
    shortcutStep^[5+n+16] (9*donorAt ((2^n*v)/531441)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 5≤n) : 169869312000*2^n+0≤32328087471*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 169869312000*(2^n*v)+0≤32328087471*(3^n*v) := calc
    _ ≤ (169869312000*2^n+0)*v := by
      have e : (169869312000*2^n+0)*v=169869312000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (32328087471*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+16) (j:=0) inv lower
  have hi := transport (i:=5+n+16) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+14))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+14)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+17006112*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+14)*j=4782969*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F075

/-! Word `1101111111100111 1^n 00001`: donor `C=93979+589824k`, loop pair `(27*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F076
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 93979+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=84678 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 84678*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (84678*265721^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+17006112*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/531441)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 531441] := by
    change ((cofactorBase n).val+17006112*j)%531441=(cofactorBase n).val%531441
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+17006112*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*265721 ≡ 1 [MOD 531441]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[16] (donorAt k)=27*(84678+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=84678+531441*k-1 := by
  have lower : donorAt k=93979+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=59378+2^16*(12+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 93979=2286305 by decide +kernel,
      show shortcutStep^[16] 59378=5945 by decide +kernel,
      show shortcutSlope 16 93979=1594323 by decide +kernel,
      show shortcutSlope 16 59378=6561 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (27*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 27*(3+32*j)-1=80+2^5*(27*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 80=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 80=3 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 84678+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+91437=65536*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+16` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+16] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+16] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/531441)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+16] (donorAt ((2^n*v)/531441))=9*parent n v-1 ∧
    shortcutStep^[5+n+16] (9*donorAt ((2^n*v)/531441)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 27*(2^n*v)=2^n*(27*v) := by ring
    have ypow : 3^n*(27*v)=27*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<27*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 5≤n) : 169869312000*2^n+0≤32328087471*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 5` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 5≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 169869312000*(2^n*v)+0≤32328087471*(3^n*v) := calc
    _ ≤ (169869312000*2^n+0)*v := by
      have e : (169869312000*2^n+0)*v=169869312000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (32328087471*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+16) (j:=0) inv lower
  have hi := transport (i:=5+n+16) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+14))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+14)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+17006112*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+14)*j=4782969*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F076

/-! Word `11011111111100011 1^n 01001`: donor `C=1144603+1179648k`, loop pair `(9*(M)-1, M-1)`,
clock `n+22`, parent class modulo `3^(n+15)`, floor tariff for `n ≥ 4`. -/
namespace CollatzConjecture.TernaryReversalCensusF.F077
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 1144603+1179648*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%1594323=1546961 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 1546961*797162^n [MOD 1594323] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (1594323:ℕ).Coprime 32) (1546961*797162^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+51018336*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/1594323)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 1594323] := by
    change ((cofactorBase n).val+51018336*j)%1594323=(cofactorBase n).val%1594323
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+51018336*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*797162 ≡ 1 [MOD 1594323]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[17] (donorAt k)=9*(1546961+1594323*k)-1 ∧
      shortcutStep^[17] (9*donorAt k-1)=1546961+1594323*k-1 := by
  have lower : donorAt k=1144603+2^17*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=77810+2^17*(78+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[17] 1144603=13922648 by decide +kernel,
      show shortcutStep^[17] 77810=11686 by decide +kernel,
      show shortcutSlope 17 1144603=1594323 by decide +kernel,
      show shortcutSlope 17 77810=19683 by decide +kernel]
  omega

private theorem suffixRun (j : ℕ) :
    shortcutStep^[5] (9*(3+32*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[5] (3+32*j-1)=parentAt j := by
  have l : 9*(3+32*j)-1=26+2^5*(9*(j)) := by omega
  have r : 3+32*j-1=2+2^5*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 26=8 by decide +kernel,
      show shortcutStep^[5] 2=1 by decide +kernel,
      show shortcutSlope 5 26=9 by decide +kernel,
      show shortcutSlope 5 2=9 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/32) ∧ 1546961+1594323*((2^n*v)/1594323)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 177147*donor n v+284551=131072*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+17` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+17] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+17] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/1594323)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+17] (donorAt ((2^n*v)/1594323))=9*parent n v-1 ∧
    shortcutStep^[5+n+17] (9*donorAt ((2^n*v)/1594323)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 4≤n) : 339738624000*2^n+0≤96984262413*3^n := by
  obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le large
  have h0 : (5435817984000:ℕ)≤7855725255453 := by decide
  have scale := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) t
  have one : 1≤2^t := Nat.one_le_two_pow
  have grow := Nat.mul_le_mul_left 0 one
  calc
    _ = 5435817984000*2^t+0 := by rw [pow_add]; ring
    _ ≤ 5435817984000*2^t := by omega
    _ ≤ 7855725255453*3^t := Nat.mul_le_mul h0 scale
    _ = _ := by rw [pow_add]; ring

/-- Floor tariff: every loop length `n ≥ 4` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 4≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 339738624000*(2^n*v)+0≤96984262413*(3^n*v) := calc
    _ ≤ (339738624000*2^n+0)*v := by
      have e : (339738624000*2^n+0)*v=339738624000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (96984262413*3^n)*v := Nat.mul_le_mul_right v (rate large)
    _ = _ := by ring
  omega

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
  have lo := transport (i:=5+n+17) (j:=0) inv lower
  have hi := transport (i:=5+n+17) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 4`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+15))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+15)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+51018336*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+15)*j=14348907*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusF.F077
