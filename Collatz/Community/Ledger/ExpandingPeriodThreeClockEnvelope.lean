import Collatz.Community.Ledger.ExpandingPeriodThreeClockSupport
import Collatz.Community.Ledger.Profile214GapThreeF6Fixed

/-! Uniform bounds on the expanding laps and on periodic endpoints. -/
namespace CollatzConjecture.ExpandingPeriodThreeClockEnvelope

open Function
open ExpandingPeriodThreeClockSupport
open Profile214GapThreeF6Fixed (le_pow_mul_iterate)
open FullHorizonOccupancy (affine_identity)

private theorem step_double (x : ℕ) : shortcutStep x ≤ 2*x := by
  by_cases even : x%2=0
  · rw [TowerJumpIsCollatz.ss_even _ even]
    omega
  · rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega

private theorem iterate_double (i x : ℕ) : shortcutStep^[i] x ≤ 2^i*x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (step_double _))

private theorem ratio_after {a b m n : ℕ} (after : m ≤ n) (atStart : a*8^m < b*9^m) :
    a*8^n < b*9^n := by
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le after
  rw [eq,pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right atStart (by positivity)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (8:ℕ)≤9) _))

private theorem q_pos_lower (m : ℕ) {u : ℕ} (hu : 0 < u) : 2187 ≤ Q m u := by
  rw [Q_shape]
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (9:ℕ)^m)).trans (Nat.le_mul_of_pos_right _ hu)

/-- Before the last 64 laps, every arm lies strictly below the late bound. -/
theorem early_small (a : Arm) {m u i : ℕ} (many : 1000 ≤ m) (hu : 0 < u)
    (early : i ≤ H m-192) : 256*shortcutStep^[i] (a.start m u) < Q m u := by
  by_cases ini : i < 15
  · have power := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show i ≤ 14 by omega)
    have shape : a.start m u ≤ 9*32768*8^m*u := by
      unfold Arm.start
      rw [pow_start]
      calc
        _ ≤ 32768*8^m*u*a.scale := Nat.sub_le _ _
        _ ≤ 32768*8^m*u*9 := Nat.mul_le_mul_left _ a.scale_le
        _ = _ := by ring
    have value := (iterate_double i _).trans (Nat.mul_le_mul power shape)
    have base : (256*2^14*9*32768:ℕ)*8^1000 < 2187*9^1000 := by decide +kernel
    have bound := Nat.mul_lt_mul_of_pos_right (ratio_after many base) hu
    apply (Nat.mul_le_mul_left 256 value).trans_lt
    rw [Q_shape]
    convert bound using 1
    ring
  let l := (i-15)/3
  let r := (i-15)%3
  have time : i=r+(15+3*l) := by dsimp [r,l]; omega
  have short : r ≤ 2 := by dsimp [r]; omega
  have lm : l+64 ≤ m := by dsimp [H,l] at *; omega
  let d := m-l
  have big : 64 ≤ d := by dsimp [d]; omega
  let mass := 2187*9^l*u
  have mp : 0 < mass := by dsimp [mass]; positivity
  have qeq : Q m u=mass*9^d := by
    have split : m=l+d := by dsimp [d]; omega
    rw [Q_shape]
    conv_lhs => rw [split,pow_add]
    dsimp [mass]
    ring
  have cp : shortcutStep^[15+3*l] (a.start m u) ≤ mass*8^d := by
    have eq := lap_checkpoint a m l hu (by omega)
    dsimp [mass,d]
    rw [show 2187*9^l*u*8^(m-l)=2187*9^l*8^(m-l)*u by ring]
    omega
  have value : shortcutStep^[i] (a.start m u) ≤ 4*(mass*8^d) := by
    rw [time,iterate_add_apply]
    exact (iterate_double r _).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) short) cp)
  have cost := Nat.mul_le_mul_left 256 value
  have gap : (1024:ℕ)*8^64 < 1*9^64 := by decide +kernel
  have comparison := Nat.mul_lt_mul_of_pos_left (ratio_after big gap) mp
  apply cost.trans_lt
  rw [qeq]
  rw [show 256*(4*(mass*8^d))=mass*(1024*8^d) by ring]
  simpa only [one_mul] using comparison

private theorem late_from {a : Arm} {m u i t d C : ℕ} (atMost : i-t ≤ d)
    (before : t ≤ i) (size : Q m u ≤ C*shortcutStep^[t] (a.start m u)) :
    Q m u ≤ (C*2^d)*shortcutStep^[i] (a.start m u) := by
  have halves := le_pow_mul_iterate (i-t) (shortcutStep^[t] (a.start m u))
  rw [←iterate_add_apply,Nat.sub_add_cancel before] at halves
  exact size.trans ((Nat.mul_le_mul_left _ halves).trans
    (by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) atMost))))

/-- From the start of the last two laps through the seven-step exit, the
entire prefix stays in the same large range. -/
theorem late_large (a : Arm) {m u i : ℕ} (many : 1000 ≤ m) (hu : 0 < u)
    (first : H m-6 ≤ i) (last : i ≤ H m+7) :
    Q m u ≤ 256*shortcutStep^[i] (a.start m u) := by
  have qbig := q_pos_lower m hu
  have small := a.lap_le
  by_cases during : i ≤ H m
  · let l := m-2
    let t := 15+3*l
    have shift : H m-6=t := by dsimp [H,l,t]; omega
    have checkpoint := lap_checkpoint a m l hu (by dsimp [l]; omega)
    have mass_relation : 81*(2187*9^l*8^(m-l)*u)=64*Q m u := by
      have split : m=l+2 := by dsimp [l]; omega
      have extra : m-l=2 := by omega
      rw [extra,Q_shape,split,pow_add]
      ring
    have initial : Q m u ≤ 4*shortcutStep^[t] (a.start m u) := by
      change shortcutStep^[t] (a.start m u)+a.lap=2187*9^l*8^(m-l)*u at checkpoint
      omega
    exact late_from (d := 6) (by dsimp [H,l,t] at *; omega) (by omega) initial
  · have checkpoint := lap_checkpoint a m m hu le_rfl
    rw [Nat.sub_self,pow_zero,mul_one,←Q_shape] at checkpoint
    have initial : Q m u ≤ 2*shortcutStep^[H m] (a.start m u) := by
      change shortcutStep^[H m] (a.start m u)+a.lap=Q m u at checkpoint
      omega
    exact late_from (d := 7) (by omega) (by omega) initial

set_option exponentiation.threshold 3000 in
theorem large_mass {m u : ℕ} (many : 1000 ≤ m) (hu : 0 < u) :
    256*6^200 < Q m u :=
  (show (256:ℕ)*6^200 < 3^2007 by decide +kernel).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 2007 ≤ 7+2*m)).trans
      (Nat.le_mul_of_pos_right _ hu))

/-- A positive period bounds the endpoint by its affine offset. -/
theorem periodic_bound {d z : ℕ} (dp : 0 < d) (zp : 0 < z) (period : shortcutStep^[d] z=z) :
    z ≤ 6^d := by
  let b := 3^(shortcutOddCount d z)
  have affine := affine_identity d z
  rw [period,shortcutSlope_eq_three_pow] at affine
  change 2^d*z=b*z+FullHorizonOccupancy.offset d z at affine
  have low : b ≤ 2^d := Nat.le_of_mul_le_mul_right (by omega) zp
  have odd : Odd b := (by decide : Odd (3:ℕ)).pow
  have even : Even ((2:ℕ)^d) := even_iff_two_dvd.mpr (Nat.pow_dvd_pow 2 dp)
  have ne : b ≠ 2^d := by
    intro eq
    have oddMod := Nat.odd_iff.mp odd
    have evenMod := Nat.dvd_iff_mod_eq_zero.mp (even_iff_two_dvd.mp (eq.symm ▸ even : Even b))
    omega
  have before : (b+1)*z ≤ 2^d*z := Nat.mul_le_mul_right _ (by omega)
  have after := (shortcutIterate_add_one_bounds d z).2
  rw [period,shortcutSlope_eq_three_pow,Nat.mul_add,Nat.mul_one] at after
  change 2^d*z+2^d ≤ b*z+3^d at after
  rw [Nat.add_mul,Nat.one_mul] at before
  have raw : z ≤ 3^d := by have nonnegative := Nat.zero_le ((2:ℕ)^d); omega
  exact raw.trans (Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 6) _)

#print axioms early_small
#print axioms late_large
#print axioms periodic_bound

end CollatzConjecture.ExpandingPeriodThreeClockEnvelope
