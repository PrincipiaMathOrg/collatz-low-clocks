import Collatz.Community.Ledger.PureEveryMod2187Slice675

namespace CollatzConjecture.PureMod2187PolynomialShrink
open TriplingNineStackedThree

set_option exponentiation.threshold 1024

theorem arbitrarilyLate (r : Fin 2187) (H : ℕ) :
    ∃ t C : ℕ,
      let B := 2^(812+66*t)-12
      H<t ∧ t%2187=r.val ∧ 0<C ∧ 4*C<B ∧
      t^31*(4*C)^84 < (2*3^30)^31 * B^84 ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let k := 812 + 66*H
  let M := 4 * (3:ℕ)^(31*k)
  have budget : M*(2:ℕ)^(84*k) ≤ 4*3^(84*k) := by
    have block : (3:ℕ)^31 * 2^84 ≤ 3^84 := by decide +kernel
    calc
      M*2^(84*k) = 4*(((3:ℕ)^31)^k * ((2:ℕ)^84)^k) := by
        change 4*(3:ℕ)^(31*k)*2^(84*k) = _
        rw [pow_mul (3:ℕ) 31 k, pow_mul (2:ℕ) 84 k, mul_assoc]
      _ = 4*((3:ℕ)^31 * 2^84)^k :=
        congrArg (fun n : ℕ => 4*n) (mul_pow ((3:ℕ)^31) ((2:ℕ)^84) k).symm
      _ ≤ 4*((3:ℕ)^84)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left block k)
      _ = 4*(3:ℕ)^(84*k) := by rw [pow_mul (3:ℕ) 84 k]
  obtain ⟨t, period, _, periodBound, _, tBound, cert⟩ :=
    PureEveryMod2187Slice675.everyResidue r M (84*k) (by dsimp [M]; positivity) budget
  obtain ⟨C, phase, cp, size, purchases⟩ := cert 0
  simp only [mul_zero, add_zero] at phase size purchases
  let B := 2^(812+66*t)-12
  change M*C < B at size
  have after : H<t := by
    by_contra! early
    have limit : (2:ℕ)^(812+66*t) ≤ 3^(31*k) := calc
      _ ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
      _ ≤ (3:ℕ)^k := Nat.pow_le_pow_left (by decide) k
      _ ≤ (3:ℕ)^(31*k) := Nat.pow_le_pow_right (by decide) (by omega)
    have lower : (3:ℕ)^(31*k) ≤ M*C := by
      dsimp [M]
      calc
        _ = (3:ℕ)^(31*k)*1 := by simp
        _ ≤ (3:ℕ)^(31*k)*(4*C) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ac_rfl
    dsimp [B] at size
    omega
  have quarter : 4*C<B := by
    have factor : 4≤M := by
      dsimp [M]
      have p : 0<(3:ℕ)^(31*k) := by positivity
      omega
    exact (Nat.mul_le_mul_right C factor).trans_lt size
  have ceiling : t ≤ (2*3^30)*((3:ℕ)^k)^84 := calc
    t ≤ 2*period := tBound.le
    _ ≤ 2*(3:ℕ)^(30+84*k) := Nat.mul_le_mul_left _ periodBound
    _ = _ := by rw [pow_add, show 84*k=k*84 by omega, pow_mul (3:ℕ) k 84]; ring
  have contraction : (4*C)^84*(((3:ℕ)^k)^84)^31 < B^84 := calc
    _ = (M*C)^84 := by
      dsimp [M]
      rw [show 31*k=k*31 by omega, pow_mul (3:ℕ) k 31,
        mul_pow (4*((3:ℕ)^k)^31) C 84, mul_pow (4:ℕ) (((3:ℕ)^k)^31) 84]
      rw [←pow_mul ((3:ℕ)^k) 84 31, ←pow_mul ((3:ℕ)^k) 31 84]
      norm_num
      ring
    _ < B^84 := by gcongr
  have rate : t^31*(4*C)^84 < (2*3^30)^31 * B^84 := calc
    _ ≤ ((2*3^30)*((3:ℕ)^k)^84)^31*(4*C)^84 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ceiling 31)
    _ = (2*3^30)^31*((4*C)^84*(((3:ℕ)^k)^84)^31) := by rw [mul_pow]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left contraction (by positivity)
  exact ⟨t, C, after, phase, cp, quarter, rate, purchases⟩

#print axioms arbitrarilyLate
end CollatzConjecture.PureMod2187PolynomialShrink
