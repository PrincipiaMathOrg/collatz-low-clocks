import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Mathlib.Data.Nat.Factorization.Basic

/-! Further one-run recurrent synchronized reversals `prefix 1^n suffix` found by the exact
32-step census (note n-c808d4013e). Same shape as `TernaryShortReversal`: donor `C` in row 303
at tariff 81000, both arms of `(C, 9C-1)` take the same clock to `(9B-1, B)`; each namespace
pays one parent class modulo `3^(n+c)` for every `n` from its threshold on. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

/-! Word `110111011001 1^n 01001`: donor `C=13915+36864k`, loop pair `(3*(M)-1, M-1)`,
clock `n+17`, parent class modulo `3^(n+10)`, floor tariff for `n ≥ 9`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F052
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 13915+36864*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%19683=7431 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 7431*9842^n [MOD 19683] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (19683:ℕ).Coprime 32) (7431*9842^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+629856*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/19683)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 19683] := by
    change ((cofactorBase n).val+629856*j)%19683=(cofactorBase n).val%19683
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+629856*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*9842 ≡ 1 [MOD 19683]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[12] (donorAt k)=3*(7431+19683*k)-1 ∧
      shortcutStep^[12] (9*donorAt k-1)=7431+19683*k-1 := by
  have lower : donorAt k=13915+2^12*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=2354+2^12*(30+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[12] 13915=22292 by decide +kernel,
      show shortcutStep^[12] 2354=140 by decide +kernel,
      show shortcutSlope 12 13915=6561 by decide +kernel,
      show shortcutSlope 12 2354=243 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 7431+19683*((2^n*v)/19683)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 2187*donor n v+5271=4096*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+12` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+12] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+12] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/19683)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+12] (donorAt ((2^n*v)/19683))=9*parent n v-1 ∧
    shortcutStep^[5+n+12] (9*donorAt ((2^n*v)/19683)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
    have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 9≤n) : 10616832000*2^n+0≤399112191*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 9` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 9≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 10616832000*(2^n*v)+0≤399112191*(3^n*v) := calc
    _ ≤ (10616832000*2^n+0)*v := by
      have e : (10616832000*2^n+0)*v=10616832000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (399112191*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+12) (j:=0) inv lower
  have hi := transport (i:=5+n+12) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 9`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 9≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+10))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+10)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+629856*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+10)*j=59049*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusE.F052

/-! Word `1101110110110111 1^n 01001`: donor `C=115291+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F053
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 115291+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=103881 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 103881*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (103881*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=9*(103881+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=103881+531441*k-1 := by
  have lower : donorAt k=115291+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=54578+2^16*(15+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 115291=934928 by decide +kernel,
      show shortcutStep^[16] 54578=5465 by decide +kernel,
      show shortcutSlope 16 115291=531441 by decide +kernel,
      show shortcutSlope 16 54578=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 103881+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+126957=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F053

/-! Word `1101110110111 1^n 00001`: donor `C=4699+73728k`, loop pair `(9*(M)-1, M-1)`,
clock `n+18`, parent class modulo `3^(n+11)`, floor tariff for `n ≥ 8`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F054
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 4699+73728*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=3765 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 3765*29525^n [MOD 59049] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (3765*29525^n) (9*11^n)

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
    shortcutStep^[13] (donorAt k)=9*(3765+59049*k)-1 ∧
      shortcutStep^[13] (9*donorAt k-1)=3765+59049*k-1 := by
  have lower : donorAt k=4699+2^13*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=1330+2^13*(5+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[13] 4699=33884 by decide +kernel,
      show shortcutStep^[13] 1330=119 by decide +kernel,
      show shortcutSlope 13 4699=59049 by decide +kernel,
      show shortcutSlope 13 1330=729 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 3765+59049*((2^n*v)/59049)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 6561*donor n v+12741=8192*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F054

/-! Word `110111100110111 1^n 01001`: donor `C=237979+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F055
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 237979+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=142950 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 142950*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (142950*88574^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+5668704*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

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
    shortcutStep^[15] (donorAt k)=9*(142950+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=142950+177147*k-1 := by
  have lower : donorAt k=237979+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=11890+2^15*(65+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 237979=1286549 by decide +kernel,
      show shortcutStep^[15] 11890=794 by decide +kernel,
      show shortcutSlope 15 237979=177147 by decide +kernel,
      show shortcutSlope 15 11890=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 142950+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+44943=32768*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+15` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+15] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+15] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/177147)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+15] (donorAt ((2^n*v)/177147))=9*parent n v-1 ∧
    shortcutStep^[5+n+15] (9*donorAt ((2^n*v)/177147)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 6≤n) : 84934656000*2^n+0≤10776029157*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 6` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 6≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 84934656000*(2^n*v)+0≤10776029157*(3^n*v) := calc
    _ ≤ (84934656000*2^n+0)*v := by
      have e : (84934656000*2^n+0)*v=84934656000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (10776029157*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+15) (j:=0) inv lower
  have hi := transport (i:=5+n+15) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 6`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 6≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+13))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+13)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+5668704*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+13)*j=1594323*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusE.F055

/-! Word `110111100111011 1^n 01001`: donor `C=293275+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F056
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 293275+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=176165 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 176165*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (176165*88574^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+5668704*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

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
    shortcutStep^[15] (donorAt k)=9*(176165+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=176165+177147*k-1 := by
  have lower : donorAt k=293275+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=18034+2^15*(80+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 293275=1585484 by decide +kernel,
      show shortcutStep^[15] 18034=1204 by decide +kernel,
      show shortcutSlope 15 293275=177147 by decide +kernel,
      show shortcutSlope 15 18034=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 176165+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+42895=32768*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+15` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+15] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+15] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/177147)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+15] (donorAt ((2^n*v)/177147))=9*parent n v-1 ∧
    shortcutStep^[5+n+15] (9*donorAt ((2^n*v)/177147)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 6≤n) : 84934656000*2^n+0≤10776029157*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 6` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 6≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 84934656000*(2^n*v)+0≤10776029157*(3^n*v) := calc
    _ ≤ (84934656000*2^n+0)*v := by
      have e : (84934656000*2^n+0)*v=84934656000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (10776029157*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+15) (j:=0) inv lower
  have hi := transport (i:=5+n+15) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 6`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 6≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+13))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+13)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+5668704*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+13)*j=1594323*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusE.F056

/-! Word `110111101001 1^n 01001`: donor `C=32923+36864k`, loop pair `(3*(M)-1, M-1)`,
clock `n+17`, parent class modulo `3^(n+10)`, floor tariff for `n ≥ 9`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F057
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 32923+36864*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%19683=17580 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 17580*9842^n [MOD 19683] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (19683:ℕ).Coprime 32) (17580*9842^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+629856*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/19683)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 19683] := by
    change ((cofactorBase n).val+629856*j)%19683=(cofactorBase n).val%19683
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+629856*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*9842 ≡ 1 [MOD 19683]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[12] (donorAt k)=3*(17580+19683*k)-1 ∧
      shortcutStep^[12] (9*donorAt k-1)=17580+19683*k-1 := by
  have lower : donorAt k=32923+2^12*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=1394+2^12*(72+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[12] 32923=52739 by decide +kernel,
      show shortcutStep^[12] 1394=83 by decide +kernel,
      show shortcutSlope 12 32923=6561 by decide +kernel,
      show shortcutSlope 12 1394=243 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 17580+19683*((2^n*v)/19683)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 2187*donor n v+5079=4096*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+12` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+12] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+12] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/19683)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+12] (donorAt ((2^n*v)/19683))=9*parent n v-1 ∧
    shortcutStep^[5+n+12] (9*donorAt ((2^n*v)/19683)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
    have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 9≤n) : 10616832000*2^n+0≤399112191*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 9` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 9≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 10616832000*(2^n*v)+0≤399112191*(3^n*v) := calc
    _ ≤ (10616832000*2^n+0)*v := by
      have e : (10616832000*2^n+0)*v=10616832000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (399112191*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+12) (j:=0) inv lower
  have hi := transport (i:=5+n+12) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 9`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 9≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+10))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+10)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+629856*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+10)*j=59049*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusE.F057

/-! Word `1101111010110111 1^n 01001`: donor `C=466075+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F058
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 466075+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=419943 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 419943*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (419943*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=9*(419943+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=419943+531441*k-1 := by
  have lower : donorAt k=466075+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=370+2^16*(64+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 466075=3779486 by decide +kernel,
      show shortcutStep^[16] 370=38 by decide +kernel,
      show shortcutSlope 16 466075=531441 by decide +kernel,
      show shortcutSlope 16 370=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 419943+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+121773=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F058

/-! Word `1101111010111 1^n 00001`: donor `C=60571+73728k`, loop pair `(9*(M)-1, M-1)`,
clock `n+18`, parent class modulo `3^(n+11)`, floor tariff for `n ≥ 8`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F059
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 60571+73728*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=48513 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 48513*29525^n [MOD 59049] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (48513*29525^n) (9*11^n)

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
    shortcutStep^[13] (donorAt k)=9*(48513+59049*k)-1 ∧
      shortcutStep^[13] (9*donorAt k-1)=48513+59049*k-1 := by
  have lower : donorAt k=60571+2^13*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=4466+2^13*(66+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[13] 60571=436616 by decide +kernel,
      show shortcutStep^[13] 4466=398 by decide +kernel,
      show shortcutSlope 13 60571=59049 by decide +kernel,
      show shortcutSlope 13 4466=729 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 48513+59049*((2^n*v)/59049)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 6561*donor n v+12165=8192*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F059

/-! Word `110111110011011 1^n 01001`: donor `C=110107+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F060
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 110107+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=66140 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 66140*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (66140*88574^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+5668704*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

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
    shortcutStep^[15] (donorAt k)=9*(66140+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=66140+177147*k-1 := by
  have lower : donorAt k=110107+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=7922+2^15*(30+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 110107=595259 by decide +kernel,
      show shortcutStep^[15] 7922=529 by decide +kernel,
      show shortcutSlope 15 110107=177147 by decide +kernel,
      show shortcutSlope 15 7922=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 66140+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+39439=32768*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+15` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+15] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+15] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/177147)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+15] (donorAt ((2^n*v)/177147))=9*parent n v-1 ∧
    shortcutStep^[5+n+15] (9*donorAt ((2^n*v)/177147)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 6≤n) : 84934656000*2^n+0≤10776029157*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 6` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 6≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 84934656000*(2^n*v)+0≤10776029157*(3^n*v) := calc
    _ ≤ (84934656000*2^n+0)*v := by
      have e : (84934656000*2^n+0)*v=84934656000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (10776029157*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+15) (j:=0) inv lower
  have hi := transport (i:=5+n+15) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 6`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 6≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+13))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+13)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+5668704*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+13)*j=1594323*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusE.F060

/-! Word `110111110100111 1^n 01001`: donor `C=170011+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F061
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 170011+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=102123 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 102123*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (102123*88574^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+5668704*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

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
    shortcutStep^[15] (donorAt k)=9*(102123+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=102123+177147*k-1 := by
  have lower : donorAt k=170011+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=22770+2^15*(46+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 170011=919106 by decide +kernel,
      show shortcutStep^[15] 22770=1520 by decide +kernel,
      show shortcutSlope 15 170011=177147 by decide +kernel,
      show shortcutSlope 15 22770=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 102123+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+39951=32768*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+15` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+15] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+15] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/177147)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+15] (donorAt ((2^n*v)/177147))=9*parent n v-1 ∧
    shortcutStep^[5+n+15] (9*donorAt ((2^n*v)/177147)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 6≤n) : 84934656000*2^n+0≤10776029157*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 6` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 6≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 84934656000*(2^n*v)+0≤10776029157*(3^n*v) := calc
    _ ≤ (84934656000*2^n+0)*v := by
      have e : (84934656000*2^n+0)*v=84934656000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (10776029157*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+15) (j:=0) inv lower
  have hi := transport (i:=5+n+15) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 6`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 6≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+13))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+13)*j := by
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+5668704*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+13)*j=1594323*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusE.F061

/-! Word `1101111101101011 1^n 01001`: donor `C=142363+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F062
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 142363+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=128273 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 128273*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (128273*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=9*(128273+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=128273+531441*k-1 := by
  have lower : donorAt k=142363+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=36082+2^16*(19+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 142363=1154456 by decide +kernel,
      show shortcutStep^[16] 36082=3613 by decide +kernel,
      show shortcutSlope 16 142363=531441 by decide +kernel,
      show shortcutSlope 16 36082=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 128273+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+106541=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F062

/-! Word `1101111101101111 1^n 00001`: donor `C=216091+589824k`, loop pair `(27*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F063
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 216091+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=194703 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 194703*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (194703*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=27*(194703+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=194703+531441*k-1 := by
  have lower : donorAt k=216091+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=44274+2^16*(29+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 216091=5256980 by decide +kernel,
      show shortcutStep^[16] 44274=4433 by decide +kernel,
      show shortcutSlope 16 216091=1594323 by decide +kernel,
      show shortcutSlope 16 44274=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 194703+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+98349=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F063

/-! Word `1101111101110011 1^n 01001`: donor `C=455707+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusE.F064
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 455707+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=410601 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 410601*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (410601*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=9*(410601+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=410601+531441*k-1 := by
  have lower : donorAt k=455707+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=38130+2^16*(62+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 455707=3695408 by decide +kernel,
      show shortcutStep^[16] 38130=3818 by decide +kernel,
      show shortcutSlope 16 455707=531441 by decide +kernel,
      show shortcutSlope 16 38130=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 410601+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+104493=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusE.F064
