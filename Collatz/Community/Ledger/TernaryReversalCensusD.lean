import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Mathlib.Data.Nat.Factorization.Basic

/-! Further one-run recurrent synchronized reversals `prefix 1^n suffix` found by the exact
32-step census (note n-c808d4013e). Same shape as `TernaryShortReversal`: donor `C` in row 303
at tariff 81000, both arms of `(C, 9C-1)` take the same clock to `(9B-1, B)`; each namespace
pays one parent class modulo `3^(n+c)` for every `n` from its threshold on. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

/-! Word `1101011111101011 1^n 01001`: donor `C=306667+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F039
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 306667+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=276314 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 276314*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (276314*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=9*(276314+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=276314+531441*k-1 := by
  have lower : donorAt k=306667+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=7490+2^16*(42+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 306667=2486825 by decide +kernel,
      show shortcutStep^[16] 7490=751 by decide +kernel,
      show shortcutSlope 16 306667=531441 by decide +kernel,
      show shortcutSlope 16 7490=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 276314+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+134621=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F039

/-! Word `110101111111001 1^n 01001`: donor `C=30187+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F040
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 30187+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=18134 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 18134*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (18134*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(18134+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=18134+177147*k-1 := by
  have lower : donorAt k=30187+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=9538+2^15*(8+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 30187=163205 by decide +kernel,
      show shortcutStep^[15] 9538=637 by decide +kernel,
      show shortcutSlope 15 30187=177147 by decide +kernel,
      show shortcutSlope 15 9538=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 18134+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+44191=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F040

/-! Word `11011001110111 1^n 01001`: donor `C=30907+147456k`, loop pair `(9*(M)-1, M-1)`,
clock `n+19`, parent class modulo `3^(n+12)`, floor tariff for `n ≥ 7`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F041
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 30907+147456*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=12378 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 12378*29525^n [MOD 59049] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (12378*29525^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+1889568*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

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
    shortcutStep^[14] (donorAt k)=9*(12378+59049*k)-1 ∧
      shortcutStep^[14] (9*donorAt k-1)=12378+59049*k-1 := by
  have lower : donorAt k=30907+2^14*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=16018+2^14*(16+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 30907=111401 by decide +kernel,
      show shortcutStep^[14] 16018=713 by decide +kernel,
      show shortcutSlope 14 30907=59049 by decide +kernel,
      show shortcutSlope 14 16018=729 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 12378+59049*((2^n*v)/59049)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 6561*donor n v+20325=16384*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+14` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+14] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+14] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/59049)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+14] (donorAt ((2^n*v)/59049))=9*parent n v-1 ∧
    shortcutStep^[5+n+14] (9*donorAt ((2^n*v)/59049)-1)=parent n v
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
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+1889568*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+12)*j=531441*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusD.F041

/-! Word `11011001111011 1^n 01001`: donor `C=113851+147456k`, loop pair `(9*(M)-1, M-1)`,
clock `n+19`, parent class modulo `3^(n+12)`, floor tariff for `n ≥ 7`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F042
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 113851+147456*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=45593 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 45593*29525^n [MOD 59049] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (45593*29525^n) (3*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+1889568*j

def parent (n v : ℕ) := (9*(3^n*v)+5)/32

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
    shortcutStep^[14] (donorAt k)=9*(45593+59049*k)-1 ∧
      shortcutStep^[14] (9*donorAt k-1)=45593+59049*k-1 := by
  have lower : donorAt k=113851+2^14*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=8850+2^14*(62+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 113851=410336 by decide +kernel,
      show shortcutStep^[14] 8850=394 by decide +kernel,
      show shortcutSlope 14 113851=59049 by decide +kernel,
      show shortcutSlope 14 8850=729 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 45593+59049*((2^n*v)/59049)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 6561*donor n v+19301=16384*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+14` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+14] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+14] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/59049)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+14] (donorAt ((2^n*v)/59049))=9*parent n v-1 ∧
    shortcutStep^[5+n+14] (9*donorAt ((2^n*v)/59049)-1)=parent n v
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
  have h : 32*parent n (cofactor n j)=9*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=9*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+1889568*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+12)*j=531441*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusD.F042

/-! Word `110110111010111 1^n 01001`: donor `C=123643+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F043
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 123643+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=74271 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 74271*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (74271*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(74271+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=74271+177147*k-1 := by
  have lower : donorAt k=123643+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=31442+2^15*(33+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 123643=668438 by decide +kernel,
      show shortcutStep^[15] 31442=2099 by decide +kernel,
      show shortcutSlope 15 123643=177147 by decide +kernel,
      show shortcutSlope 15 31442=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 74271+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+46959=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F043

/-! Word `110110111011 1^n 00001`: donor `C=31483+36864k`, loop pair `(9*(M)-1, M-1)`,
clock `n+17`, parent class modulo `3^(n+10)`, floor tariff for `n ≥ 9`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F044
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 31483+36864*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%19683=16811 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 16811*9842^n [MOD 19683] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (19683:ℕ).Coprime 32) (16811*9842^n) (9*11^n)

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
    shortcutStep^[12] (donorAt k)=9*(16811+19683*k)-1 ∧
      shortcutStep^[12] (9*donorAt k-1)=16811+19683*k-1 := by
  have lower : donorAt k=31483+2^12*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=722+2^12*(69+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[12] 31483=151298 by decide +kernel,
      show shortcutStep^[12] 722=43 by decide +kernel,
      show shortcutSlope 12 31483=19683 by decide +kernel,
      show shortcutSlope 12 722=243 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 16811+19683*((2^n*v)/19683)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 2187*donor n v+4535=4096*(2^n*v) := by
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
    have xpow : 9*(2^n*v)=2^n*(9*v) := by ring
    have ypow : 3^n*(9*v)=9*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<9*v),ypow,←E3,B]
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
end CollatzConjecture.TernaryReversalCensusD.F044

/-! Word `110110111101111 1^n 00001`: donor `C=109819+294912k`, loop pair `(27*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F045
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 109819+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=65967 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 65967*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (65967*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=27*(65967+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=65967+177147*k-1 := by
  have lower : donorAt k=109819+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=5330+2^15*(30+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 109819=1781108 by decide +kernel,
      show shortcutStep^[15] 5330=356 by decide +kernel,
      show shortcutSlope 15 109819=531441 by decide +kernel,
      show shortcutSlope 15 5330=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 65967+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+39279=32768*(2^n*v) := by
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
    have xpow : 27*(2^n*v)=2^n*(27*v) := by ring
    have ypow : 3^n*(27*v)=27*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<27*v),ypow,←E3,B]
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
end CollatzConjecture.TernaryReversalCensusD.F045

/-! Word `110110111110011 1^n 01001`: donor `C=174331+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F046
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 174331+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=104718 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 104718*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (104718*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(104718+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=104718+177147*k-1 := by
  have lower : donorAt k=174331+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=28882+2^15*(47+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 174331=942461 by decide +kernel,
      show shortcutStep^[15] 28882=1928 by decide +kernel,
      show shortcutSlope 15 174331=177147 by decide +kernel,
      show shortcutSlope 15 28882=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 104718+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+42351=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F046

/-! Word `1101101111101011 1^n 01001`: donor `C=211195+589824k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F047
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 211195+589824*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%531441=190292 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 190292*265721^n [MOD 531441] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (531441:ℕ).Coprime 32) (190292*265721^n) (3*11^n)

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
    shortcutStep^[16] (donorAt k)=9*(190292+531441*k)-1 ∧
      shortcutStep^[16] (9*donorAt k-1)=190292+531441*k-1 := by
  have lower : donorAt k=211195+2^16*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=210+2^16*(29+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[16] 211195=1712627 by decide +kernel,
      show shortcutStep^[16] 210=22 by decide +kernel,
      show shortcutSlope 16 211195=531441 by decide +kernel,
      show shortcutSlope 16 210=6561 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 190292+531441*((2^n*v)/531441)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 59049*donor n v+122957=65536*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F047

/-! Word `110110111111001 1^n 01001`: donor `C=229627+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F048
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 229627+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=137933 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 137933*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (137933*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(137933+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=137933+177147*k-1 := by
  have lower : donorAt k=229627+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=2258+2^15*(63+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 229627=1241396 by decide +kernel,
      show shortcutStep^[15] 2258=151 by decide +kernel,
      show shortcutSlope 15 229627=177147 by decide +kernel,
      show shortcutSlope 15 2258=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 137933+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+40303=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F048

/-! Word `11011100011 1^n 01001`: donor `C=8155+18432k`, loop pair `(3*(M)-1, M-1)`,
clock `n+16`, parent class modulo `3^(n+9)`, floor tariff for `n ≥ 10`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F049
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 8155+18432*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%6561=2904 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 2904*3281^n [MOD 6561] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (6561:ℕ).Coprime 32) (2904*3281^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+209952*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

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

private theorem prefixRun (k : ℕ) :
    shortcutStep^[11] (donorAt k)=3*(2904+6561*k)-1 ∧
      shortcutStep^[11] (9*donorAt k-1)=2904+6561*k-1 := by
  have lower : donorAt k=8155+2^11*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=1714+2^11*(35+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[11] 8155=8711 by decide +kernel,
      show shortcutStep^[11] 1714=68 by decide +kernel,
      show shortcutSlope 11 8155=2187 by decide +kernel,
      show shortcutSlope 11 1714=81 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 2904+6561*((2^n*v)/6561)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 729*donor n v+2397=2048*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+11` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+11] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+11] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/6561)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+11] (donorAt ((2^n*v)/6561))=9*parent n v-1 ∧
    shortcutStep^[5+n+11] (9*donorAt ((2^n*v)/6561)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
    have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 10≤n) : 5308416000*2^n+0≤133037397*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 10` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 10≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 5308416000*(2^n*v)+0≤133037397*(3^n*v) := calc
    _ ≤ (5308416000*2^n+0)*v := by
      have e : (5308416000*2^n+0)*v=5308416000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (133037397*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+11) (j:=0) inv lower
  have hi := transport (i:=5+n+11) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 10`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 10≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+9))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+9)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+209952*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+9)*j=19683*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusD.F049

/-! Word `110111010110111 1^n 01001`: donor `C=182107+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F050
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 182107+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=109389 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 109389*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (109389*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(109389+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=109389+177147*k-1 := by
  have lower : donorAt k=182107+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=562+2^15*(50+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 182107=984500 by decide +kernel,
      show shortcutStep^[15] 562=38 by decide +kernel,
      show shortcutSlope 15 182107=177147 by decide +kernel,
      show shortcutSlope 15 562=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 109389+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+46671=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F050

/-! Word `110111010111011 1^n 01001`: donor `C=237403+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusD.F051
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 237403+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=142604 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 142604*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (142604*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(142604+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=142604+177147*k-1 := by
  have lower : donorAt k=237403+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=6706+2^15*(65+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 237403=1283435 by decide +kernel,
      show shortcutStep^[15] 6706=448 by decide +kernel,
      show shortcutSlope 15 237403=177147 by decide +kernel,
      show shortcutSlope 15 6706=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 142604+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+44623=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusD.F051
