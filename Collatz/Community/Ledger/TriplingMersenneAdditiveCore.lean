import Collatz.Community.Ledger.TriplingMersenneClockCore

/-! # Arithmetic and clock comparisons for the additive Mersenne obstruction

The center calculation follows @adriendeliege (Principia n-0fd29b698e). The mixed and post-center comparisons implement n-01ab4e007f. -/


namespace CollatzConjecture.TriplingMersenneAdditiveArithmetic
open TriplingMersenneArithmetic

theorem large_of_dvd {L j : ℕ} (h : 2^(L+2) ∣ 125+2187*j) :
    2*L+128 ≤ exponent j := by
  have lower := Nat.le_of_dvd (show 0<125+2187*j by omega) h
  have growth := Nat.lt_two_pow_self (n := L)
  rw [pow_add] at lower
  norm_num at lower
  unfold exponent
  omega

/-- Squaring 1+2^(n+3)*t gains a factor of two in its difference from one. -/
private theorem nine_power (n : ℕ) :
    ∃ t : ℕ, 9^(2^n) = 1+2^(n+3)*t := by
  induction n with
  | zero => exact ⟨1,by decide⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(n+2)*t^2,?_⟩
    rw [pow_succ 2 n, pow_mul, ht]
    simp only [pow_succ]
    ring

theorem center_mod_of_dvd {L j : ℕ} (h : 2^(L+2) ∣ 125+2187*j) :
    3^(exponent j-3) ≡ 1 [MOD 2^(L+5)] := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨t,ht⟩ := nine_power (L+2)
  have base : 9^(2^(L+2)) ≡ 1 [MOD 2^(L+5)] := by
    rw [ht]
    change (1+2^(L+5)*t)%(2^(L+5)) = 1%(2^(L+5))
    exact Nat.add_mul_mod_self_left _ _ _
  rw [show exponent j-3=2*(125+2187*j) by unfold exponent; omega, pow_mul,
      show (3:ℕ)^2=9 by decide, hk, pow_mul]
  simpa only [one_pow] using base.pow k

def familyQ (n : ℕ) : ℕ := 69+1458*n

def familyIndex (n : ℕ) : ℕ := (2^(familyQ n)-125)/2187

set_option exponentiation.threshold 1500 in
private theorem period : 2^1458 ≡ 1 [MOD 2187] := by decide +kernel

theorem family_d_eq (n : ℕ) : 125+2187*(familyIndex n) = 2^(familyQ n) := by
  have base : 2^69 ≡ 125 [MOD 2187] := by decide
  have residue : 2^(familyQ n) ≡ 125 [MOD 2187] := by
    rw [familyQ, pow_add, pow_mul]
    simpa only [one_pow, Nat.mul_one] using base.mul (period.pow n)
  change 2^(familyQ n)%2187=125%2187 at residue
  unfold familyIndex
  generalize e : 2^(familyQ n)=p at residue ⊢
  omega

theorem family_exponent (n : ℕ) : exponent (familyIndex n)-3=2^(familyQ n+1) := by
  rw [pow_succ, ←family_d_eq]
  unfold exponent
  omega

theorem family_log (n : ℕ) :
    Nat.log2 (exponent (familyIndex n)-3)-3 = familyQ n-2 := by
  rw [family_exponent, Nat.log2_two_pow]
  omega

theorem family_dvd (n : ℕ) :
    2^(familyQ n-2+2) ∣ 125+2187*(familyIndex n) := by
  rw [family_d_eq, show familyQ n-2+2=familyQ n by unfold familyQ; omega]

theorem family_dvd_log (n : ℕ) :
    2^(Nat.log2 (exponent (familyIndex n)-3)-3+2) ∣ 125+2187*(familyIndex n) := by
  rw [family_log]
  exact family_dvd n

#print axioms large_of_dvd
#print axioms center_mod_of_dvd
#print axioms family_d_eq
#print axioms family_exponent
#print axioms family_dvd
#print axioms family_dvd_log
end CollatzConjecture.TriplingMersenneAdditiveArithmetic

/-! Pre-center clock formulas for the sparse Mersenne family.  The signed
prefixes in the clock core and the center itself are from @adriendeliege's
variable-clock analysis (findings n-0fd29b698e). -/
namespace CollatzConjecture.TriplingMersenneCenters

open TriplingMersenneOffsets TriplingMersenneNoMeet

theorem left_prefix {J u i : ℕ} (eqn : 3*u+17=2^(J+4)) (lo : 4 ≤ i) (hi : i ≤ J+4) :
    shortcutStep^[i] u + 1 = 2^(J+4-i)*3^(i-4) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  have l := lift (A:=1) (by simpa using eqn) (4+t) hi
  rw [(left_tail t).1, (left_tail t).2, pow_add] at l
  simp only [one_mul, pow_one] at l
  rw [show 4+t-4=t by omega, Nat.mul_comm]
  rw [Nat.mul_assoc] at l
  omega

theorem right_prefix {J u g : ℕ} (eqn : 3*u+17=2^(J+4)) (lo : 12 ≤ g) (hi : g ≤ J+4) :
    shortcutStep^[g] (81*u) + 1 = 2^(J+4-g)*3^(g-7) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  have startR : 3*(81*u)+1377 = 81*2^(J+4) := by
    calc 3*(81*u)+1377 = 81*(3*u+17) := by ring
         _ = 81*2^(J+4) := by rw [eqn]
  have r := lift startR (12+t) hi
  rw [(right_tail t).1, (right_tail t).2, pow_add] at r
  rw [show 12+t-7=5+t by omega, pow_add, Nat.mul_comm]
  norm_num at r ⊢
  ring_nf at r ⊢
  omega

theorem center_pair {J u : ℕ} (hj : 8 ≤ J) (eqn : 3*u+17=2^(J+4)) :
    shortcutStep^[J+4] u = 27*3^(J-3)-1 ∧
    shortcutStep^[J+4] (81*u) = 3^(J-3)-1 := by
  have hl := left_prefix eqn (i:=J+4) (by omega) le_rfl
  have hr := right_prefix eqn (g:=J+4) (by omega) le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel] at hl hr
  rw [show J+4-7=J-3 by omega] at hr
  have mul : (3:ℕ)^J = 27*3^(J-3) := by
    conv_lhs => rw [show J=3+(J-3) by omega, pow_add]
    rfl
  omega

private theorem iterate_growth (i n : ℕ) : shortcutStep^[i] n ≤ 2^i*n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_right_comm]
    have bound (x : ℕ) : shortcutStep x ≤ 2*x := by
      unfold shortcutStep
      split  <;> omega
    exact (bound _).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

theorem early_bound {J u i : ℕ} (eqn : 3*u+17=2^(J+4)) (hi : i ≤ 11) :
    shortcutStep^[i] u < 2^(J+22) ∧ shortcutStep^[i] (81*u) < 2^(J+22) := by
  have h : (2:ℕ)^i ≤ 2048 := Nat.pow_le_pow_right (by decide) hi
  have hl := (iterate_growth i u).trans (Nat.mul_le_mul_right u h)
  have hr := (iterate_growth i (81*u)).trans (Nat.mul_le_mul_right _ h)
  rw [pow_add] at eqn ⊢
  norm_num at eqn ⊢
  omega

private theorem exponential_gap {J : ℕ} (large : 128 ≤ J) :
    (2:ℕ)^(J+23) ≤ 3^(J-18) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [show 128+t+23=151+t by omega, show 128+t-18=110+t by omega, pow_add, pow_add]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) t)

theorem near_bound {J u i : ℕ} (large : 128 ≤ J) (eqn : 3*u+17=2^(J+4))
    (near : J+4 < i+16) (hi : i ≤ J+4) :
    2^(J+22) ≤ shortcutStep^[i] u ∧ 2^(J+22) ≤ shortcutStep^[i] (81*u) := by
  have l := left_prefix eqn (show 4 ≤ i by omega) hi
  have r := right_prefix eqn (show 12 ≤ i by omega) hi
  have el : (3:ℕ)^(J-18) ≤ 3^(i-4) := Nat.pow_le_pow_right (by decide) (by omega)
  have er : (3:ℕ)^(J-18) ≤ 3^(i-7) := Nat.pow_le_pow_right (by decide) (by omega)
  have pl := Nat.le_mul_of_pos_left (3^(i-4)) (Nat.two_pow_pos (J+4-i))
  have pr := Nat.le_mul_of_pos_left (3^(i-7)) (Nat.two_pow_pos (J+4-i))
  have gap := exponential_gap large
  rw [show J+23=(J+22)+1 by omega, pow_succ] at gap
  have pos := Nat.two_pow_pos (J+22)
  omega

private theorem stable_separated {J u i g : ℕ} (eqn : 3*u+17=2^(J+4))
    (il : 4 ≤ i) (iu : i ≤ J+4) (gl : 12 ≤ g) (gu : g ≤ J+4) :
    shortcutStep^[i] u ≠ shortcutStep^[g] (81*u) := by
  have l := left_prefix eqn il iu
  have r := right_prefix eqn gl gu
  intro meet
  rw [meet] at l
  have same := l.symm.trans r
  have sync : i=g := by
    rcases lt_trichotomy i g with h|h|h
    · exfalso
      apply adaptive_not_dvd_of_short (show J+4-g < J+4-i by omega)
        ((show Odd (3:ℕ) by decide).pow (n:=g-7))
      rw [←same]
      exact dvd_mul_right _ _
    · exact h
    · exfalso
      apply adaptive_not_dvd_of_short (show J+4-i < J+4-g by omega)
        ((show Odd (3:ℕ) by decide).pow (n:=i-4))
      rw [same]
      exact dvd_mul_right _ _
  subst g
  have coeff := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (J+4-i)) same
  have lt : (3:ℕ)^(i-7) < 3^(i-4) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- The two arms have no meeting at independent clocks through the center. -/
theorem pre_separated {J u i g : ℕ} (large : 128 ≤ J) (eqn : 3*u+17=2^(J+4))
    (hi : i ≤ J+4) (hg : g ≤ J+4) : shortcutStep^[i] u ≠ shortcutStep^[g] (81*u) := by
  by_cases il : 4 ≤ i
  · by_cases gl : 12 ≤ g
    · exact stable_separated eqn il hi gl hg
    · by_cases near : J+4 < i+16
      · have bound := (near_bound large eqn near hi).1
        have early := (early_bound eqn (i:=g) (by omega)).2
        omega
      · exact no_meet (H:=max i g) (by omega) eqn (le_max_left ..) (le_max_right ..)
  · by_cases near : J+4 < g+16
    · have bound := (near_bound large eqn near hg).2
      have early := (early_bound eqn (i:=i) (by omega)).1
      omega
    · exact no_meet (H:=max i g) (by omega) eqn (le_max_left ..) (le_max_right ..)

#print axioms pre_separated
#print axioms center_pair
end CollatzConjecture.TriplingMersenneCenters

/-! Dyadic congruences after a shortcut clock, applied to the two ordinary
post-center arms in n-01ab4e007f. -/

namespace CollatzConjecture.TriplingMersenneCenterShadow

open Function

private theorem reduce_start (a d m : ℕ) :
    shortcutStep^[d] a ≡ shortcutStep^[d] (a % 2^(d+m)) [MOD 2^m] := by
  set M : ℕ := 2^(d+m)
  have decomp : a%M + 2^d*(2^m*(a/M)) = a := by
    rw [← Nat.mul_assoc, ← pow_add]
    exact Nat.mod_add_div a M
  calc
    shortcutStep^[d] a ≡ shortcutStep^[d] (a%M + 2^d*(2^m*(a/M))) [MOD 2^m] := by
      rw [decomp]
    _ ≡ shortcutStep^[d] (a%M) [MOD 2^m] := by
      rw [shortcutIterate_add_pow]
      have div : 2^m ∣ shortcutSlope d (a%M) * (2^m*(a/M)) :=
        dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      simpa using (Nat.modEq_zero_iff_dvd.mpr div).add_left (shortcutStep^[d] (a%M))

/-- Agreement modulo 2^(L+m) leaves at least m common low bits at any
clock d ≤ L, for arbitrary nonnegative starting values. -/
theorem dyadic_shadow {a b L d m : ℕ} (hab : a ≡ b [MOD 2^(L+m)]) (hd : d ≤ L) :
    shortcutStep^[d] a ≡ shortcutStep^[d] b [MOD 2^m] := by
  have h : a % 2^(d+m) = b % 2^(d+m) := hab.of_dvd (pow_dvd_pow 2 (by omega))
  have left := reduce_start a d m
  rw [h] at left
  exact left.trans (reduce_start b d m).symm

private theorem large_modulus (L : ℕ) : 1 < (2:ℕ)^(L+5) := by
  exact one_lt_pow₀ (by decide) (by omega)

private theorem center_congruence {L x : ℕ} (hx : x % 2^(L+5)=1) :
    x ≡ 1 [MOD 2^(L+5)] := by
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (large_modulus L)] using hx

theorem post_left {L x d : ℕ} (hx : x%2^(L+5)=1) (hd : d≤L) :
    (shortcutStep^[d] (27*x-1))%32 = (shortcutStep^[d] 26)%32 := by
  have pos : 0<x := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
  have mul := (center_congruence hx).mul_left 27
  have h : 27*x-1 ≡ 26 [MOD 2^(L+5)] :=
    Nat.ModEq.sub_right (by omega) (by decide : 1≤27*1) mul
  exact dyadic_shadow h hd

theorem post_right {L x e : ℕ} (hx : x%2^(L+5)=1) (he : e≤L) :
    (shortcutStep^[e] (x-1))%32 = 0 := by
  have pos : 0<x := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
  have h : x-1 ≡ 0 [MOD 2^(L+5)] :=
    Nat.ModEq.sub_right pos (by decide : 1≤1) (center_congruence hx)
  have shadow := dyadic_shadow h he
  have zero (n : ℕ) : shortcutStep^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih]; decide
  simpa only [Nat.ModEq, zero, Nat.zero_mod, show (2:ℕ)^5=32 by decide] using shadow

/-- The ordinary orbit of 26 is contained in these nine actual integers. -/
theorem orbit26 (d : ℕ) : shortcutStep^[d] 26 ∈ ([26,13,20,10,5,8,4,2,1] : List ℕ) := by
  let S : List ℕ := [26,13,20,10,5,8,4,2,1]
  have closed : S.all (fun y => decide (shortcutStep y ∈ S)) = true := by decide
  change shortcutStep^[d] 26 ∈ S
  induction d with
  | zero => decide
  | succ d ih =>
    rw [iterate_succ_apply']
    exact of_decide_eq_true (List.all_eq_true.mp closed _ ih)

theorem left_residues {L x d : ℕ} (hx : x%2^(L+5)=1) (hd : d≤L) :
    (shortcutStep^[d] (27*x-1))%32 ∈ ([26,13,20,10,5,8,4,2,1] : List ℕ) := by
  rw [post_left hx hd]
  have h := orbit26 d
  have small : shortcutStep^[d] 26 < 32 := by simp at h; omega
  rwa [Nat.mod_eq_of_lt small]

/-- These tests exclude zero and the penultimate right-center residue. The
last test bounds the two-adic valuation of the state plus one by one. -/
theorem left_tests {L x d : ℕ} (hx : x%2^(L+5)=1) (hd : d≤L) :
    let y := shortcutStep^[d] (27*x-1)
    y%32 ≠ 0 ∧ y%32 ≠ 21 ∧ (y+1)%4 ≠ 0 := by
  dsimp only
  have h := left_residues hx hd
  simp at h
  omega

theorem post_separate {L x d e : ℕ} (hx : x%2^(L+5)=1) (hd : d≤L) (he : e≤L) :
    shortcutStep^[d] (27*x-1) ≠ shortcutStep^[e] (x-1) := by
  intro eqn
  exact (left_tests hx hd).1 (eqn ▸ post_right hx he)

#print axioms dyadic_shadow
#print axioms left_residues
#print axioms left_tests
#print axioms post_separate

end CollatzConjecture.TriplingMersenneCenterShadow

/-! Mixed-clock residue exclusions for the two sparse Mersenne arms. -/
namespace CollatzConjecture.TriplingMersenneStableCross

/-- Every stable point of the left arm before the center is odd. The center
itself has residue 26 modulo 32. Both cases exclude the right shadow. -/
theorem left_pre_ne_right_post {J i x y z : ℕ} (hJ : 3 ≤ J) (hi : i ≤ J+4)
    (center : x = 3^(J-3)) (res : x%32 = 1)
    (pre : y+1 = 2^(J+4-i)*3^(i-4)) (post : z%32 = 0) : y ≠ z := by
  rintro rfl
  by_cases atCenter : i = J+4
  · subst i
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel] at pre
    have h : 3^J = 27*x := by
      rw [center]
      conv_lhs => rw [show J = (J-3)+3 by omega, pow_add]
      ring
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show J+4-i ≠ 0 by omega)
    rw [hd, pow_succ] at pre
    have ev : y+1 = 2 * (2^d*3^(i-4)) := by rw [pre]; ring
    omega

/-- Stable pre-center states on the right either lie at the center, lie one
step before it, or have `4 ∣ y+1`. The left shadow excludes each possibility. -/
theorem left_post_ne_right_pre {J g x z y : ℕ} (hJ : 4 ≤ J) (hg : g ≤ J+4)
    (center : x = 3^(J-3)) (res : x%32 = 1)
    (pre : y+1 = 2^(J+4-g)*3^(g-7))
    (post0 : z%32 ≠ 0) (post21 : z%32 ≠ 21) (post4 : (z+1)%4 ≠ 0) : z ≠ y := by
  rintro rfl
  by_cases atCenter : g = J+4
  · subst g
    simp only [Nat.sub_self, pow_zero, one_mul] at pre
    rw [show J+4-7 = J-3 by omega, ←center] at pre
    omega
  by_cases oneBack : g+1 = J+4
  · rw [show J+4-g = 1 by omega, pow_one] at pre
    have hx : x = 3^(g-7) * 3 := by
      rw [center, show J-3 = (g-7)+1 by omega, pow_succ]
    omega
  · let d := J+4-g-2
    have hd : J+4-g = d+2 := by dsimp [d]; omega
    rw [hd, pow_add] at pre
    have divfour : z+1 = 4 * (2^d * 3^(g-7)) := by rw [pre]; ring
    omega

#print axioms left_pre_ne_right_post
#print axioms left_post_ne_right_pre
end CollatzConjecture.TriplingMersenneStableCross

/-! Size separation for the initial and post-center clocks of the sparse Mersenne pair. -/
namespace CollatzConjecture.TriplingMersenneEarlyLate

private theorem step_bounds (n : ℕ) : shortcutStep n ≤ 2*n ∧ n ≤ 2*shortcutStep n := by
  unfold shortcutStep
  split <;> rename_i h
  · rw [Nat.even_iff] at h
    omega
  · omega

theorem iter_bounds (n d : ℕ) : shortcutStep^[d] n ≤ 2^d*n ∧ n ≤ 2^d*shortcutStep^[d] n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have sb := step_bounds (shortcutStep^[d] n)
    constructor
    · calc shortcutStep (shortcutStep^[d] n) ≤ 2*shortcutStep^[d] n := sb.1
           _ ≤ 2*(2^d*n) := Nat.mul_le_mul_left 2 ih.1
           _ = _ := by ring
    · calc n ≤ 2^d*shortcutStep^[d] n := ih.2
           _ ≤ 2^d*(2*shortcutStep (shortcutStep^[d] n)) := Nat.mul_le_mul_left _ sb.2
           _ = _ := by ring

private theorem power_gap {J L : ℕ} (h : 2*L+128 ≤ J) :
    2^(J+L+25) ≤ 3^(J-3) := by
  let t := (J-3)/2
  have he : J+L+25 ≤ 3*t := by dsimp [t]; omega
  have ht : 2*t ≤ J-3 := by dsimp [t]; omega
  calc (2:ℕ)^(J+L+25) ≤ 2^(3*t) := Nat.pow_le_pow_right (by decide) he
       _ = 8^t := by rw [pow_mul]; norm_num
       _ ≤ 9^t := Nat.pow_le_pow_left (by decide) t
       _ = 3^(2*t) := by rw [pow_mul]; norm_num
       _ ≤ 3^(J-3) := Nat.pow_le_pow_right (by decide) ht

/-- Every one of the first twelve clock values from either starting arm is strictly
smaller than every allowed post-center value from either arm. -/
theorem early_lt_post {J L u n m i d : ℕ} (large : 2*L+128 ≤ J)
    (start : 3*u+17=2^(J+4)) (small : n≤81*u) (lower : 3^(J-3) - 1 ≤ m)
    (hi : i<12) (hd : d≤L) : shortcutStep^[i] n < shortcutStep^[d] m := by
  have hu : u ≤ 2^(J+4) := by omega
  have hi' : (2:ℕ)^i ≤ 2^11 := Nat.pow_le_pow_right (by decide) (by omega)
  have hd' : (2:ℕ)^d ≤ 2^L := Nat.pow_le_pow_right (by decide) hd
  have early : shortcutStep^[i] n ≤ 2^(J+22) := calc
    shortcutStep^[i] n ≤ 2^i*n := (iter_bounds n i).1
    _ ≤ 2^11*(81*2^(J+4)) := Nat.mul_le_mul hi' (small.trans (Nat.mul_le_mul_left 81 hu))
    _ ≤ 2^(J+22) := by rw [pow_add, pow_add]; norm_num; omega
  have late := (iter_bounds m d).2
  have gap := power_gap large
  by_contra! he
  have ub : 2^d * shortcutStep^[d] m ≤ 2^(J+L+22) := calc
    2^d*shortcutStep^[d] m ≤ 2^L*2^(J+22) := Nat.mul_le_mul hd' (he.trans early)
    _ = 2^(J+L+22) := by rw [← pow_add]; congr 1; omega
  have leap : (2:ℕ)^(J+L+25) = 2^(J+L+22)*8 := by
    rw [show J+L+25=J+L+22+3 by omega,pow_add]; norm_num
  have pos : 0 < (2:ℕ)^(J+L+22) := by positivity
  omega

#print axioms early_lt_post
end CollatzConjecture.TriplingMersenneEarlyLate
