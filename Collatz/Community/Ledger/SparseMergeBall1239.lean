import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.TriplingMersenneSupport

/-!
# The k ≡ 1239 (mod 2048) merge ball of the sparse set S

Write a parent as `c = 10+144*k`.  On the class `k ≡ 1239 (mod 2048)`, i.e. `c ≡ 178426 (mod 294912)`,
both arms merge after exactly 15 shortcut steps: `T^15 c = T^15 (9c-1)` (`merge`).
So for every shortcut-invariant label `P`, `Q P c` holds there outright (`stepOn_A`), and Step on S is
equivalent to Step on the residual `R = S \ A` (`residual_iff`, via `OneFamilyResidual.stepOnS_of_residual`).

* `A` is decidable; `R` is proper: `S 6076666 ∧ A 6076666` (`witness`, paper ray 355, t = 6).
* `R` is infinite: every Mersenne parent `10+144*parentIndex j` lies in `S` with `parentIndex j ≡ 1972 (mod 2048)`
  (`residual_unbounded`).
* Not proved here: that `S ∩ A` is infinite.
-/

namespace CollatzConjecture.SparseMergeBall1239
open OneFamilyChainEndToEnd OneFamilyResidual

/-- The merge ball: `c = 10+144*k` with `k ≡ 1239 (mod 2048)`. -/
def A (c : ℕ) : Prop := c % 294912 = 178426

instance : DecidablePred A := fun c => inferInstanceAs (Decidable (c % 294912 = 178426))

theorem A_iff (c : ℕ) : A c ↔ ∃ k, c = 10+144*k ∧ k % 2048 = 1239 := by
  unfold A
  constructor
  · intro h
    exact ⟨(c-10)/144,by omega,by omega⟩
  · rintro ⟨k,rfl,hk⟩
    omega

/-- The residual `R = S \ A`. -/
def R (c : ℕ) : Prop := TriplingMersenneSupport.S c ∧ ¬A c

private theorem step_def (n : ℕ) : shortcutStep n = if Even n then n/2 else (3*n+1)/2 := rfl

private theorem step_even {a b z : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    shortcutStep (a+b*z) = a/2+b/2*z := by
  obtain ⟨a,rfl⟩ : ∃ a', a = 2*a' := ⟨a/2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b', b = 2*b' := ⟨b/2,by omega⟩
  have e : 2*a+2*b*z = 2*(a+b*z) := by ring
  rw [e,step_def,if_pos (even_two_mul _)]
  simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] <;> ring

private theorem step_odd {a b z : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) :
    shortcutStep (a+b*z) = (3*a+1)/2+3*b/2*z := by
  obtain ⟨a,rfl⟩ : ∃ a', a = 2*a'+1 := ⟨a/2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b', b = 2*b' := ⟨b/2,by omega⟩
  have odd : ¬Even (2*a+1+2*b*z) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨a+b*z,by ring⟩
  rw [step_def,if_neg odd]
  have e1 : 3*(2*a+1+2*b*z)+1 = 2*(3*a+2+3*b*z) := by ring
  have e2 : 3*(2*a+1)+1 = 2*(3*a+2) := by ring
  have e3 : 3*(2*b) = 2*(3*b) := by ring
  rw [e1,e2,e3]
  simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] <;> ring

/-- Both arms merge after exactly 15 shortcut steps on the ball. -/
theorem merge (z : ℕ) :
    shortcutStep^[15] (178426+294912*z) = shortcutStep^[15] (1605833+2654208*z) := by
  have l1 : shortcutStep (178426+294912*z) = 89213+147456*z := by
    rw [step_even (a:=178426) (b:=294912) (by norm_num) (by norm_num)] <;> norm_num
  have l2 : shortcutStep (89213+147456*z) = 133820+221184*z := by
    rw [step_odd (a:=89213) (b:=147456) (by norm_num) (by norm_num)] <;> norm_num
  have l3 : shortcutStep (133820+221184*z) = 66910+110592*z := by
    rw [step_even (a:=133820) (b:=221184) (by norm_num) (by norm_num)] <;> norm_num
  have l4 : shortcutStep (66910+110592*z) = 33455+55296*z := by
    rw [step_even (a:=66910) (b:=110592) (by norm_num) (by norm_num)] <;> norm_num
  have l5 : shortcutStep (33455+55296*z) = 50183+82944*z := by
    rw [step_odd (a:=33455) (b:=55296) (by norm_num) (by norm_num)] <;> norm_num
  have l6 : shortcutStep (50183+82944*z) = 75275+124416*z := by
    rw [step_odd (a:=50183) (b:=82944) (by norm_num) (by norm_num)] <;> norm_num
  have l7 : shortcutStep (75275+124416*z) = 112913+186624*z := by
    rw [step_odd (a:=75275) (b:=124416) (by norm_num) (by norm_num)] <;> norm_num
  have l8 : shortcutStep (112913+186624*z) = 169370+279936*z := by
    rw [step_odd (a:=112913) (b:=186624) (by norm_num) (by norm_num)] <;> norm_num
  have l9 : shortcutStep (169370+279936*z) = 84685+139968*z := by
    rw [step_even (a:=169370) (b:=279936) (by norm_num) (by norm_num)] <;> norm_num
  have l10 : shortcutStep (84685+139968*z) = 127028+209952*z := by
    rw [step_odd (a:=84685) (b:=139968) (by norm_num) (by norm_num)] <;> norm_num
  have l11 : shortcutStep (127028+209952*z) = 63514+104976*z := by
    rw [step_even (a:=127028) (b:=209952) (by norm_num) (by norm_num)] <;> norm_num
  have l12 : shortcutStep (63514+104976*z) = 31757+52488*z := by
    rw [step_even (a:=63514) (b:=104976) (by norm_num) (by norm_num)] <;> norm_num
  have l13 : shortcutStep (31757+52488*z) = 47636+78732*z := by
    rw [step_odd (a:=31757) (b:=52488) (by norm_num) (by norm_num)] <;> norm_num
  have l14 : shortcutStep (47636+78732*z) = 23818+39366*z := by
    rw [step_even (a:=47636) (b:=78732) (by norm_num) (by norm_num)] <;> norm_num
  have l15 : shortcutStep (23818+39366*z) = 11909+19683*z := by
    rw [step_even (a:=23818) (b:=39366) (by norm_num) (by norm_num)] <;> norm_num
  have r1 : shortcutStep (1605833+2654208*z) = 2408750+3981312*z := by
    rw [step_odd (a:=1605833) (b:=2654208) (by norm_num) (by norm_num)] <;> norm_num
  have r2 : shortcutStep (2408750+3981312*z) = 1204375+1990656*z := by
    rw [step_even (a:=2408750) (b:=3981312) (by norm_num) (by norm_num)] <;> norm_num
  have r3 : shortcutStep (1204375+1990656*z) = 1806563+2985984*z := by
    rw [step_odd (a:=1204375) (b:=1990656) (by norm_num) (by norm_num)] <;> norm_num
  have r4 : shortcutStep (1806563+2985984*z) = 2709845+4478976*z := by
    rw [step_odd (a:=1806563) (b:=2985984) (by norm_num) (by norm_num)] <;> norm_num
  have r5 : shortcutStep (2709845+4478976*z) = 4064768+6718464*z := by
    rw [step_odd (a:=2709845) (b:=4478976) (by norm_num) (by norm_num)] <;> norm_num
  have r6 : shortcutStep (4064768+6718464*z) = 2032384+3359232*z := by
    rw [step_even (a:=4064768) (b:=6718464) (by norm_num) (by norm_num)] <;> norm_num
  have r7 : shortcutStep (2032384+3359232*z) = 1016192+1679616*z := by
    rw [step_even (a:=2032384) (b:=3359232) (by norm_num) (by norm_num)] <;> norm_num
  have r8 : shortcutStep (1016192+1679616*z) = 508096+839808*z := by
    rw [step_even (a:=1016192) (b:=1679616) (by norm_num) (by norm_num)] <;> norm_num
  have r9 : shortcutStep (508096+839808*z) = 254048+419904*z := by
    rw [step_even (a:=508096) (b:=839808) (by norm_num) (by norm_num)] <;> norm_num
  have r10 : shortcutStep (254048+419904*z) = 127024+209952*z := by
    rw [step_even (a:=254048) (b:=419904) (by norm_num) (by norm_num)] <;> norm_num
  have r11 : shortcutStep (127024+209952*z) = 63512+104976*z := by
    rw [step_even (a:=127024) (b:=209952) (by norm_num) (by norm_num)] <;> norm_num
  have r12 : shortcutStep (63512+104976*z) = 31756+52488*z := by
    rw [step_even (a:=63512) (b:=104976) (by norm_num) (by norm_num)] <;> norm_num
  have r13 : shortcutStep (31756+52488*z) = 15878+26244*z := by
    rw [step_even (a:=31756) (b:=52488) (by norm_num) (by norm_num)] <;> norm_num
  have r14 : shortcutStep (15878+26244*z) = 7939+13122*z := by
    rw [step_even (a:=15878) (b:=26244) (by norm_num) (by norm_num)] <;> norm_num
  have r15 : shortcutStep (7939+13122*z) = 11909+19683*z := by
    rw [step_odd (a:=7939) (b:=13122) (by norm_num) (by norm_num)] <;> norm_num
  have k1 : shortcutStep^[1] (178426+294912*z) = 89213+147456*z := by
    rw [Function.iterate_one,l1]
  have k2 : shortcutStep^[2] (178426+294912*z) = 133820+221184*z := by
    rw [Function.iterate_succ_apply',k1,l2]
  have k3 : shortcutStep^[3] (178426+294912*z) = 66910+110592*z := by
    rw [Function.iterate_succ_apply',k2,l3]
  have k4 : shortcutStep^[4] (178426+294912*z) = 33455+55296*z := by
    rw [Function.iterate_succ_apply',k3,l4]
  have k5 : shortcutStep^[5] (178426+294912*z) = 50183+82944*z := by
    rw [Function.iterate_succ_apply',k4,l5]
  have k6 : shortcutStep^[6] (178426+294912*z) = 75275+124416*z := by
    rw [Function.iterate_succ_apply',k5,l6]
  have k7 : shortcutStep^[7] (178426+294912*z) = 112913+186624*z := by
    rw [Function.iterate_succ_apply',k6,l7]
  have k8 : shortcutStep^[8] (178426+294912*z) = 169370+279936*z := by
    rw [Function.iterate_succ_apply',k7,l8]
  have k9 : shortcutStep^[9] (178426+294912*z) = 84685+139968*z := by
    rw [Function.iterate_succ_apply',k8,l9]
  have k10 : shortcutStep^[10] (178426+294912*z) = 127028+209952*z := by
    rw [Function.iterate_succ_apply',k9,l10]
  have k11 : shortcutStep^[11] (178426+294912*z) = 63514+104976*z := by
    rw [Function.iterate_succ_apply',k10,l11]
  have k12 : shortcutStep^[12] (178426+294912*z) = 31757+52488*z := by
    rw [Function.iterate_succ_apply',k11,l12]
  have k13 : shortcutStep^[13] (178426+294912*z) = 47636+78732*z := by
    rw [Function.iterate_succ_apply',k12,l13]
  have k14 : shortcutStep^[14] (178426+294912*z) = 23818+39366*z := by
    rw [Function.iterate_succ_apply',k13,l14]
  have k15 : shortcutStep^[15] (178426+294912*z) = 11909+19683*z := by
    rw [Function.iterate_succ_apply',k14,l15]
  have m1 : shortcutStep^[1] (1605833+2654208*z) = 2408750+3981312*z := by
    rw [Function.iterate_one,r1]
  have m2 : shortcutStep^[2] (1605833+2654208*z) = 1204375+1990656*z := by
    rw [Function.iterate_succ_apply',m1,r2]
  have m3 : shortcutStep^[3] (1605833+2654208*z) = 1806563+2985984*z := by
    rw [Function.iterate_succ_apply',m2,r3]
  have m4 : shortcutStep^[4] (1605833+2654208*z) = 2709845+4478976*z := by
    rw [Function.iterate_succ_apply',m3,r4]
  have m5 : shortcutStep^[5] (1605833+2654208*z) = 4064768+6718464*z := by
    rw [Function.iterate_succ_apply',m4,r5]
  have m6 : shortcutStep^[6] (1605833+2654208*z) = 2032384+3359232*z := by
    rw [Function.iterate_succ_apply',m5,r6]
  have m7 : shortcutStep^[7] (1605833+2654208*z) = 1016192+1679616*z := by
    rw [Function.iterate_succ_apply',m6,r7]
  have m8 : shortcutStep^[8] (1605833+2654208*z) = 508096+839808*z := by
    rw [Function.iterate_succ_apply',m7,r8]
  have m9 : shortcutStep^[9] (1605833+2654208*z) = 254048+419904*z := by
    rw [Function.iterate_succ_apply',m8,r9]
  have m10 : shortcutStep^[10] (1605833+2654208*z) = 127024+209952*z := by
    rw [Function.iterate_succ_apply',m9,r10]
  have m11 : shortcutStep^[11] (1605833+2654208*z) = 63512+104976*z := by
    rw [Function.iterate_succ_apply',m10,r11]
  have m12 : shortcutStep^[12] (1605833+2654208*z) = 31756+52488*z := by
    rw [Function.iterate_succ_apply',m11,r12]
  have m13 : shortcutStep^[13] (1605833+2654208*z) = 15878+26244*z := by
    rw [Function.iterate_succ_apply',m12,r13]
  have m14 : shortcutStep^[14] (1605833+2654208*z) = 7939+13122*z := by
    rw [Function.iterate_succ_apply',m13,r14]
  have m15 : shortcutStep^[15] (1605833+2654208*z) = 11909+19683*z := by
    rw [Function.iterate_succ_apply',m14,r15]
  rw [k15,m15]

/-- Step holds outright on the merge ball. -/
theorem stepOn_A : StepOn A := by
  intro P hp B _ _ hA _
  obtain ⟨z,rfl⟩ : ∃ z, B = 178426+294912*z := ⟨B/294912,by unfold A at hA; omega⟩
  show P _ ↔ P (9*(178426+294912*z)-1)
  rw [show 9*(178426+294912*z)-1 = 1605833+2654208*z by omega]
  calc P (178426+294912*z) ↔ P (shortcutStep^[15] (178426+294912*z)) := label_iterate hp 15 _
    _ ↔ P (shortcutStep^[15] (1605833+2654208*z)) := by rw [merge z]
    _ ↔ P (1605833+2654208*z) := (label_iterate hp 15 _).symm

/-- Step on S is exactly Step on the residual `R = S \ A`. -/
theorem residual_iff : StepOn (fun c => ¬A c) ↔ StepOnS := by
  constructor
  · intro on
    exact stepOnS_of_residual (R := fun c => ¬A c)
      (fun P hp B pB hS h below => stepOn_A P hp B pB hS (not_not.mp h) below) on
  · intro h P hp B pB hS _ below
    exact h P hp B pB hS below

/-- With the ball paid, Step on the residual is equivalent to the conjecture. -/
theorem collatz_iff_residual : (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun c => ¬A c) :=
  collatz_iff_stepOn_residual (R := fun c => ¬A c)
    (fun P hp B pB hS h below => stepOn_A P hp B pB hS (not_not.mp h) below)

/-- `R` is a proper part of `S`: an explicit member of `S ∩ A` (paper ray 355, t = 6, source 3600987). -/
theorem witness : TriplingMersenneSupport.S 6076666 ∧ A 6076666 := by
  refine ⟨?_,by unfold A; norm_num⟩
  delta TriplingMersenneSupport.S
  decide +kernel

theorem proper : ∃ c, TriplingMersenneSupport.S c ∧ ¬R c :=
  ⟨6076666,witness.1,fun h => h.2 witness.2⟩

/-- `R` is infinite: the Mersenne parents lie in `S` and in the class `k ≡ 1972 (mod 2048)`. -/
theorem residual_unbounded (N : ℕ) : ∃ c, N ≤ c ∧ R c := by
  refine ⟨10+144*TriplingMersenneArithmetic.parentIndex N,?_,TriplingMersenneSupport.in_sparse N,?_⟩
  all_goals have pw := TriplingMersenneArithmetic.power_eq N
  all_goals rw [show TriplingMersenneArithmetic.exponent N = 253+4374*N from rfl] at pw
  · have h1 : 2^(N+5) ≤ 2^(253+4374*N+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : N < 2^N := by
      clear * -
      induction N with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]
        generalize 2^n = X at *
        omega
    have h3 : 2^(N+5) = 32*2^N := by rw [pow_add]; ring
    generalize 2^(253+4374*N+1) = X at *
    generalize 2^N = Y at *
    generalize 2^(N+5) = Z at *
    omega
  · have hd : 2^11 ∣ 2^(253+4374*N+1) := pow_dvd_pow 2 (by omega)
    rw [pw,show (2:ℕ)^11 = 2048 by norm_num] at hd
    unfold A
    omega

#print axioms merge
#print axioms stepOn_A
#print axioms residual_iff
#print axioms collatz_iff_residual
#print axioms witness
#print axioms proper
#print axioms residual_unbounded
end CollatzConjecture.SparseMergeBall1239
