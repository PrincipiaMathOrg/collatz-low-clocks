import Collatz.Community.Ledger.HeightTwoLiteralPrice
import Collatz.Community.Ledger.MixedPhaseSixOrbit
import Mathlib.Data.Nat.Factorization.Basic

/-! Further one-run recurrent synchronized reversals `prefix 1^n suffix` found by the exact
32-step census (note n-c808d4013e). Same shape as `TernaryShortReversal`: donor `C` in row 303
at tariff 81000, both arms of `(C, 9C-1)` take the same clock to `(9B-1, B)`; each namespace
pays one parent class modulo `3^(n+c)` for every `n` from its threshold on. -/
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

/-! Word `11011111101011 1^n 01101001`: donor `C=126235+147456k`, loop pair `(9*(M)-1, M-1)`,
clock `n+22`, parent class modulo `3^(n+15)`, floor tariff for `n ≥ 4`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F026
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 126235+147456*k

def parentAt (j : ℕ) := 10+81*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=151655 ∧ (3^n*v)%256=31

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 151655*88574^n [MOD 177147] ∧ v ≡ 31*171^n [MOD 256]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 256) (151655*88574^n) (31*171^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+45349632*j

def parent (n v : ℕ) := (81*(3^n*v)+49)/256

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
    change ((cofactorBase n).val+45349632*j)%177147=(cofactorBase n).val%177147
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 256] := by
    change ((cofactorBase n).val+45349632*j)%256=(cofactorBase n).val%256
    omega
  exact ⟨phase_mul (by decide : 2*88574 ≡ 1 [MOD 177147]) (shift1.trans left),
    phase_mul (by decide : 3*171 ≡ 1 [MOD 256]) (shift2.trans right)⟩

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
    shortcutStep^[8] (9*(31+256*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[8] (31+256*j-1)=parentAt j := by
  have l : 9*(31+256*j)-1=278+2^8*(9*(j)) := by omega
  have r : 31+256*j-1=30+2^8*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[8] 278=89 by decide +kernel,
      show shortcutStep^[8] 30=10 by decide +kernel,
      show shortcutSlope 8 278=81 by decide +kernel,
      show shortcutSlope 8 30=81 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/256) ∧ 151655+177147*((2^n*v)/177147)=2^n*v ∧ 31+256*((3^n*v)/256)=3^n*v ∧
      256*parent n v=81*(3^n*v)+49 ∧ 19683*donor n v+32015=16384*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `8+n+14` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[8+n+14] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[8+n+14] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/177147)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/256)
  change shortcutStep^[8+n+14] (donorAt ((2^n*v)/177147))=9*parent n v-1 ∧
    shortcutStep^[8+n+14] (9*donorAt ((2^n*v)/177147)-1)=parent n v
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
  have lo := transport (i:=8+n+14) (j:=0) inv lower
  have hi := transport (i:=8+n+14) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 4`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 4≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+15))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+15)*j := by
  have h : 256*parent n (cofactor n j)=81*(3^n*cofactor n j)+49 := (addresses (phases n j)).2.2.2.1
  have h0 : 256*parent n (cofactor n 0)=81*(3^n*cofactor n 0)+49 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+45349632*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+15)*j=14348907*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusC.F026

/-! Word `1101111111001 1^n 01101001`: donor `C=66331+73728k`, loop pair `(9*(M)-1, M-1)`,
clock `n+21`, parent class modulo `3^(n+14)`, floor tariff for `n ≥ 5`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F027
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 66331+73728*k

def parentAt (j : ℕ) := 10+81*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=53126 ∧ (3^n*v)%256=31

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 53126*29525^n [MOD 59049] ∧ v ≡ 31*171^n [MOD 256]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 256) (53126*29525^n) (31*171^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+15116544*j

def parent (n v : ℕ) := (81*(3^n*v)+49)/256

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
    change ((cofactorBase n).val+15116544*j)%59049=(cofactorBase n).val%59049
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 256] := by
    change ((cofactorBase n).val+15116544*j)%256=(cofactorBase n).val%256
    omega
  exact ⟨phase_mul (by decide : 2*29525 ≡ 1 [MOD 59049]) (shift1.trans left),
    phase_mul (by decide : 3*171 ≡ 1 [MOD 256]) (shift2.trans right)⟩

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
    shortcutStep^[8] (9*(31+256*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[8] (31+256*j-1)=parentAt j := by
  have l : 9*(31+256*j)-1=278+2^8*(9*(j)) := by omega
  have r : 31+256*j-1=30+2^8*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[8] 278=89 by decide +kernel,
      show shortcutStep^[8] 30=10 by decide +kernel,
      show shortcutSlope 8 278=81 by decide +kernel,
      show shortcutSlope 8 30=81 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/256) ∧ 53126+59049*((2^n*v)/59049)=2^n*v ∧ 31+256*((3^n*v)/256)=3^n*v ∧
      256*parent n v=81*(3^n*v)+49 ∧ 6561*donor n v+10501=8192*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `8+n+13` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[8+n+13] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[8+n+13] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/59049)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/256)
  change shortcutStep^[8+n+13] (donorAt ((2^n*v)/59049))=9*parent n v-1 ∧
    shortcutStep^[8+n+13] (9*donorAt ((2^n*v)/59049)-1)=parent n v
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
  have lo := transport (i:=8+n+13) (j:=0) inv lower
  have hi := transport (i:=8+n+13) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 5`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 5≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+14))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+14)*j := by
  have h : 256*parent n (cofactor n j)=81*(3^n*cofactor n j)+49 := (addresses (phases n j)).2.2.2.1
  have h0 : 256*parent n (cofactor n 0)=81*(3^n*cofactor n 0)+49 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+15116544*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+14)*j=4782969*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusC.F027

/-! Word `1101110111 1^n 011100001`: donor `C=91+9216k`, loop pair `(9*(M)-1, M-1)`,
clock `n+19`, parent class modulo `3^(n+12)`, floor tariff for `n ≥ 7`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F028
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 91+9216*k

def parentAt (j : ℕ) := 19+81*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%6561=66 ∧ (3^n*v)%512=119

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 66*3281^n [MOD 6561] ∧ v ≡ 119*171^n [MOD 512]} :=
  Nat.chineseRemainder (by decide : (6561:ℕ).Coprime 512) (66*3281^n) (119*171^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+3359232*j

def parent (n v : ℕ) := (81*(3^n*v)+89)/512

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
    change ((cofactorBase n).val+3359232*j)%6561=(cofactorBase n).val%6561
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 512] := by
    change ((cofactorBase n).val+3359232*j)%512=(cofactorBase n).val%512
    omega
  exact ⟨phase_mul (by decide : 2*3281 ≡ 1 [MOD 6561]) (shift1.trans left),
    phase_mul (by decide : 3*171 ≡ 1 [MOD 512]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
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

private theorem suffixRun (j : ℕ) :
    shortcutStep^[9] (9*(119+512*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[9] (119+512*j-1)=parentAt j := by
  have l : 9*(119+512*j)-1=1070+2^9*(9*(j)) := by omega
  have r : 119+512*j-1=118+2^9*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[9] 1070=170 by decide +kernel,
      show shortcutStep^[9] 118=19 by decide +kernel,
      show shortcutSlope 9 1070=81 by decide +kernel,
      show shortcutSlope 9 118=81 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/512) ∧ 66+6561*((2^n*v)/6561)=2^n*v ∧ 119+512*((3^n*v)/512)=3^n*v ∧
      512*parent n v=81*(3^n*v)+89 ∧ 729*donor n v+1245=1024*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `9+n+10` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[9+n+10] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[9+n+10] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/6561)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/512)
  change shortcutStep^[9+n+10] (donorAt ((2^n*v)/6561))=9*parent n v-1 ∧
    shortcutStep^[9+n+10] (9*donorAt ((2^n*v)/6561)-1)=parent n v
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
  have lo := transport (i:=9+n+10) (j:=0) inv lower
  have hi := transport (i:=9+n+10) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 7`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 7≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+12))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+12)*j := by
  have h : 512*parent n (cofactor n j)=81*(3^n*cofactor n j)+89 := (addresses (phases n j)).2.2.2.1
  have h0 : 512*parent n (cofactor n 0)=81*(3^n*cofactor n 0)+89 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+3359232*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+12)*j=531441*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusC.F028

/-! Word `1101111011 1^n 011100001`: donor `C=667+9216k`, loop pair `(9*(M)-1, M-1)`,
clock `n+19`, parent class modulo `3^(n+12)`, floor tariff for `n ≥ 7`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F029
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 667+9216*k

def parentAt (j : ℕ) := 19+81*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%6561=476 ∧ (3^n*v)%512=119

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 476*3281^n [MOD 6561] ∧ v ≡ 119*171^n [MOD 512]} :=
  Nat.chineseRemainder (by decide : (6561:ℕ).Coprime 512) (476*3281^n) (119*171^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+3359232*j

def parent (n v : ℕ) := (81*(3^n*v)+89)/512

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
    change ((cofactorBase n).val+3359232*j)%6561=(cofactorBase n).val%6561
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 512] := by
    change ((cofactorBase n).val+3359232*j)%512=(cofactorBase n).val%512
    omega
  exact ⟨phase_mul (by decide : 2*3281 ≡ 1 [MOD 6561]) (shift1.trans left),
    phase_mul (by decide : 3*171 ≡ 1 [MOD 512]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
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

private theorem suffixRun (j : ℕ) :
    shortcutStep^[9] (9*(119+512*j)-1)=9*parentAt j-1 ∧
      shortcutStep^[9] (119+512*j-1)=parentAt j := by
  have l : 9*(119+512*j)-1=1070+2^9*(9*(j)) := by omega
  have r : 119+512*j-1=118+2^9*(j) := by omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[9] 1070=170 by decide +kernel,
      show shortcutStep^[9] 118=19 by decide +kernel,
      show shortcutSlope 9 1070=81 by decide +kernel,
      show shortcutSlope 9 118=81 by decide +kernel]
  unfold parentAt
  omega

theorem addresses {n v : ℕ} (hit : Conditions n v) :
    parent n v=parentAt ((3^n*v)/512) ∧ 476+6561*((2^n*v)/6561)=2^n*v ∧ 119+512*((3^n*v)/512)=3^n*v ∧
      512*parent n v=81*(3^n*v)+89 ∧ 729*donor n v+1181=1024*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `9+n+10` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[9+n+10] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[9+n+10] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/6561)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/512)
  change shortcutStep^[9+n+10] (donorAt ((2^n*v)/6561))=9*parent n v-1 ∧
    shortcutStep^[9+n+10] (9*donorAt ((2^n*v)/6561)-1)=parent n v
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
  have lo := transport (i:=9+n+10) (j:=0) inv lower
  have hi := transport (i:=9+n+10) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 7`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 7≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+12))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+12)*j := by
  have h : 512*parent n (cofactor n j)=81*(3^n*cofactor n j)+89 := (addresses (phases n j)).2.2.2.1
  have h0 : 512*parent n (cofactor n 0)=81*(3^n*cofactor n 0)+89 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+3359232*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+12)*j=531441*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusC.F029

/-! Word `1101001011 1^n 01001`: donor `C=2827+9216k`, loop pair `(3*(M)-1, M-1)`,
clock `n+15`, parent class modulo `3^(n+8)`, floor tariff for `n ≥ 11`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F030
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 2827+9216*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%2187=672 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 672*1094^n [MOD 2187] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (2187:ℕ).Coprime 32) (672*1094^n) (9*11^n)

def cofactor (n j : ℕ) := (cofactorBase n).val+69984*j

def parent (n v : ℕ) := (3*(3^n*v)+5)/32

def donor (n v : ℕ) := donorAt ((2^n*v)/2187)

private theorem phase_mul {b inv n v m c : ℕ} (undo : b*inv ≡ 1 [MOD m])
    (address : v ≡ c*inv^n [MOD m]) : b^n*v ≡ c [MOD m] := calc
  _ ≡ b^n*(c*inv^n) [MOD m] := address.mul_left _
  _ = c*(b*inv)^n := by rw [mul_pow]; ring
  _ ≡ c*1^n [MOD m] := (undo.pow _).mul_left _
  _ = _ := by simp

theorem phases (n j : ℕ) : Conditions n (cofactor n j) := by
  obtain ⟨left,right⟩ := (cofactorBase n).property
  have shift1 : cofactor n j ≡ (cofactorBase n).val [MOD 2187] := by
    change ((cofactorBase n).val+69984*j)%2187=(cofactorBase n).val%2187
    omega
  have shift2 : cofactor n j ≡ (cofactorBase n).val [MOD 32] := by
    change ((cofactorBase n).val+69984*j)%32=(cofactorBase n).val%32
    omega
  exact ⟨phase_mul (by decide : 2*1094 ≡ 1 [MOD 2187]) (shift1.trans left),
    phase_mul (by decide : 3*11 ≡ 1 [MOD 32]) (shift2.trans right)⟩

private theorem cofactor_pos {n v : ℕ} (hit : Conditions n v) : 0<v := by
  by_contra! no
  obtain rfl : v=0 := by omega
  simp [Conditions] at hit

private theorem prefixRun (k : ℕ) :
    shortcutStep^[10] (donorAt k)=3*(672+2187*k)-1 ∧
      shortcutStep^[10] (9*donorAt k-1)=672+2187*k-1 := by
  have lower : donorAt k=2827+2^10*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=866+2^10*(24+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[10] 2827=2015 by decide +kernel,
      show shortcutStep^[10] 866=23 by decide +kernel,
      show shortcutSlope 10 2827=729 by decide +kernel,
      show shortcutSlope 10 866=27 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 672+2187*((2^n*v)/2187)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 243*donor n v+1167=1024*(2^n*v) := by
  obtain ⟨h2,h3⟩ := hit
  unfold parent parentAt donor donorAt
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Both arms take the same `5+n+10` shortcut steps: `C ↦ 9B-1` and `9C-1 ↦ B`. -/
theorem synchronized {n v : ℕ} (hit : Conditions n v) :
    shortcutStep^[5+n+10] (donor n v)=9*parent n v-1 ∧
      shortcutStep^[5+n+10] (9*donor n v-1)=parent n v := by
  obtain ⟨B,E2,E3,_,_⟩ := addresses hit
  obtain ⟨x,y⟩ := prefixRun ((2^n*v)/2187)
  have pos := cofactor_pos hit
  obtain ⟨doneX,doneY⟩ := suffixRun ((3^n*v)/32)
  change shortcutStep^[5+n+10] (donorAt ((2^n*v)/2187))=9*parent n v-1 ∧
    shortcutStep^[5+n+10] (9*donorAt ((2^n*v)/2187)-1)=parent n v
  constructor
  · simp only [iterate_add_apply]
    have xpow : 3*(2^n*v)=2^n*(3*v) := by ring
    have ypow : 3^n*(3*v)=3*(3^n*v) := by ring
    rw [x,E2,xpow,run _ _ (by omega : 0<3*v),ypow,←E3,B]
    exact doneX
  · simp only [iterate_add_apply]
    rw [y,E2,run _ _ pos,←E3,B]
    exact doneY

private theorem rate {n : ℕ} (large : 11≤n) : 2654208000*2^n+0≤44345799*3^n := by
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

/-- Floor tariff: every loop length `n ≥ 11` is affordable for every bottom caller. -/
theorem strict_original_fee {n v : ℕ} (large : 11≤n) (hit : Conditions n v) :
    81000*donor n v<60831*parent n v := by
  obtain ⟨_,_,_,hB,hC⟩ := addresses hit
  have pos := cofactor_pos hit
  have grow := Nat.mul_le_mul_left 0 pos
  have cmp : 2654208000*(2^n*v)+0≤44345799*(3^n*v) := calc
    _ ≤ (2654208000*2^n+0)*v := by
      have e : (2654208000*2^n+0)*v=2654208000*(2^n*v)+0*v := by ring
      omega
    _ ≤ (44345799*3^n)*v := Nat.mul_le_mul_right v (rate large)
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
  have lo := transport (i:=5+n+10) (j:=0) inv lower
  have hi := transport (i:=5+n+10) (j:=0) inv upper
  exact hi.symm.trans (paid.symm.trans lo)

/-- Every caller at the floor tariff `60831 B ≤ W B` in the strip of loop length `n ≥ 11`. -/
theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {n v : ℕ}
    (large : 11≤n) (hit : Conditions n v) (floor : 60831*parent n v≤W (parent n v))
    (below : TriplingAgreementBelowWith W P (parent n v)) : Q P (parent n v) :=
  pay inv hit ((strict_original_fee large hit).trans_le floor) below

/-- The strip is the pure ternary class `B ≡ base n (mod 3^(n+8))`. -/
theorem affine (n j : ℕ) : parent n (cofactor n j)=parent n (cofactor n 0)+3^(n+8)*j := by
  have h : 32*parent n (cofactor n j)=3*(3^n*cofactor n j)+5 := (addresses (phases n j)).2.2.2.1
  have h0 : 32*parent n (cofactor n 0)=3*(3^n*cofactor n 0)+5 := (addresses (phases n 0)).2.2.2.1
  have e : 3^n*cofactor n j=3^n*cofactor n 0+69984*(3^n*j) := by unfold cofactor; ring
  have pw : 3^(n+8)*j=6561*(3^n*j) := by rw [pow_add]; ring
  omega

#print axioms original
#print axioms affine
end CollatzConjecture.TernaryReversalCensusC.F030

/-! Word `11010110111011 1^n 01001`: donor `C=82027+147456k`, loop pair `(9*(M)-1, M-1)`,
clock `n+19`, parent class modulo `3^(n+12)`, floor tariff for `n ≥ 7`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F031
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 82027+147456*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%59049=32849 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 32849*29525^n [MOD 59049] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (59049:ℕ).Coprime 32) (32849*29525^n) (3*11^n)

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
    shortcutStep^[14] (donorAt k)=9*(32849+59049*k)-1 ∧
      shortcutStep^[14] (9*donorAt k-1)=32849+59049*k-1 := by
  have lower : donorAt k=82027+2^14*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=962+2^14*(45+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 82027=295640 by decide +kernel,
      show shortcutStep^[14] 962=43 by decide +kernel,
      show shortcutSlope 14 82027=59049 by decide +kernel,
      show shortcutSlope 14 962=729 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 32849+59049*((2^n*v)/59049)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 6561*donor n v+18869=16384*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F031

/-! Word `11010111001 1^n 01001`: donor `C=4843+18432k`, loop pair `(3*(M)-1, M-1)`,
clock `n+16`, parent class modulo `3^(n+9)`, floor tariff for `n ≥ 10`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F032
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 4843+18432*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%6561=1725 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 1725*3281^n [MOD 6561] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (6561:ℕ).Coprime 32) (1725*3281^n) (9*11^n)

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
    shortcutStep^[11] (donorAt k)=3*(1725+6561*k)-1 ∧
      shortcutStep^[11] (9*donorAt k-1)=1725+6561*k-1 := by
  have lower : donorAt k=4843+2^11*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=578+2^11*(21+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[11] 4843=5174 by decide +kernel,
      show shortcutStep^[11] 578=23 by decide +kernel,
      show shortcutSlope 11 4843=2187 by decide +kernel,
      show shortcutSlope 11 578=81 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 1725+6561*((2^n*v)/6561)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 729*donor n v+2253=2048*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F032

/-! Word `110101110110111 1^n 01001`: donor `C=46315+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F033
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 46315+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=27822 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 27822*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (27822*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(27822+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=27822+177147*k-1 := by
  have lower : donorAt k=46315+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=23618+2^15*(12+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 46315=250397 by decide +kernel,
      show shortcutStep^[15] 23618=1577 by decide +kernel,
      show shortcutSlope 15 46315=177147 by decide +kernel,
      show shortcutSlope 15 23618=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 27822+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+53151=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F033

/-! Word `110101110111 1^n 00001`: donor `C=27883+36864k`, loop pair `(9*(M)-1, M-1)`,
clock `n+17`, parent class modulo `3^(n+10)`, floor tariff for `n ≥ 9`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F034
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 27883+36864*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%19683=14889 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 14889*9842^n [MOD 19683] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (19683:ℕ).Coprime 32) (14889*9842^n) (9*11^n)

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
    shortcutStep^[12] (donorAt k)=9*(14889+19683*k)-1 ∧
      shortcutStep^[12] (9*donorAt k-1)=14889+19683*k-1 := by
  have lower : donorAt k=27883+2^12*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=1090+2^12*(61+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[12] 27883=134000 by decide +kernel,
      show shortcutStep^[12] 1090=65 by decide +kernel,
      show shortcutSlope 12 27883=19683 by decide +kernel,
      show shortcutSlope 12 1090=243 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 14889+19683*((2^n*v)/19683)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 2187*donor n v+5223=4096*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F034

/-! Word `110101111010111 1^n 01001`: donor `C=219115+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F035
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 219115+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=131619 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 131619*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (131619*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(131619+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=131619+177147*k-1 := by
  have lower : donorAt k=219115+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=5954+2^15*(60+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 219115=1184570 by decide +kernel,
      show shortcutStep^[15] 5954=398 by decide +kernel,
      show shortcutSlope 15 219115=177147 by decide +kernel,
      show shortcutSlope 15 5954=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 131619+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+50847=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F035

/-! Word `110101111011 1^n 00001`: donor `C=16363+36864k`, loop pair `(9*(M)-1, M-1)`,
clock `n+17`, parent class modulo `3^(n+10)`, floor tariff for `n ≥ 9`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F036
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 16363+36864*k

def parentAt (j : ℕ) := 1+3*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%19683=8738 ∧ (3^n*v)%32=9

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 8738*9842^n [MOD 19683] ∧ v ≡ 9*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (19683:ℕ).Coprime 32) (8738*9842^n) (9*11^n)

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
    shortcutStep^[12] (donorAt k)=9*(8738+19683*k)-1 ∧
      shortcutStep^[12] (9*donorAt k-1)=8738+19683*k-1 := by
  have lower : donorAt k=16363+2^12*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=3906+2^12*(35+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[12] 16363=78641 by decide +kernel,
      show shortcutStep^[12] 3906=232 by decide +kernel,
      show shortcutSlope 12 16363=19683 by decide +kernel,
      show shortcutSlope 12 3906=243 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 8738+19683*((2^n*v)/19683)=2^n*v ∧ 9+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=3*(3^n*v)+5 ∧ 2187*donor n v+4967=4096*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F036

/-! Word `110101111101111 1^n 00001`: donor `C=205291+294912k`, loop pair `(27*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F037
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 205291+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=123315 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 123315*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (123315*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=27*(123315+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=123315+177147*k-1 := by
  have lower : donorAt k=205291+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=12610+2^15*(56+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 205291=3329504 by decide +kernel,
      show shortcutStep^[15] 12610=842 by decide +kernel,
      show shortcutSlope 15 205291=531441 by decide +kernel,
      show shortcutSlope 15 12610=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 123315+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+43167=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F037

/-! Word `110101111110011 1^n 01001`: donor `C=269803+294912k`, loop pair `(9*(M)-1, M-1)`,
clock `n+20`, parent class modulo `3^(n+13)`, floor tariff for `n ≥ 6`. -/
namespace CollatzConjecture.TernaryReversalCensusC.F038
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private transport from Collatz.Community.Ledger.MixedPhaseSixOrbit

def donorAt (k : ℕ) := 269803+294912*k

def parentAt (j : ℕ) := 1+9*j

def Conditions (n v : ℕ) : Prop := (2^n*v)%177147=162066 ∧ (3^n*v)%32=3

def cofactorBase (n : ℕ) : {v : ℕ // v ≡ 162066*88574^n [MOD 177147] ∧ v ≡ 3*11^n [MOD 32]} :=
  Nat.chineseRemainder (by decide : (177147:ℕ).Coprime 32) (162066*88574^n) (3*11^n)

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
    shortcutStep^[15] (donorAt k)=9*(162066+177147*k)-1 ∧
      shortcutStep^[15] (9*donorAt k-1)=162066+177147*k-1 := by
  have lower : donorAt k=269803+2^15*(9*k) := by unfold donorAt; omega
  have upper : 9*donorAt k-1=3394+2^15*(74+81*k) := by rw [lower]; omega
  rw [upper,lower,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[15] 269803=1458593 by decide +kernel,
      show shortcutStep^[15] 3394=227 by decide +kernel,
      show shortcutSlope 15 269803=177147 by decide +kernel,
      show shortcutSlope 15 3394=2187 by decide +kernel]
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
    parent n v=parentAt ((3^n*v)/32) ∧ 162066+177147*((2^n*v)/177147)=2^n*v ∧ 3+32*((3^n*v)/32)=3^n*v ∧
      32*parent n v=9*(3^n*v)+5 ∧ 19683*donor n v+46239=32768*(2^n*v) := by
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
end CollatzConjecture.TernaryReversalCensusC.F038
