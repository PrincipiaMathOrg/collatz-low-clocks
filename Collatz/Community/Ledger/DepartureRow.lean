import Mathlib
import Collatz.Community.Ledger.RowSum
import Collatz.Community.Ledger.SmallReach

/-!
# Departure-only row bounds

`RowExcess.row_excess`, `RowQuadratic.row_quadratic` and `RowSum.survival_of_upper` assume
`16 ≤ T^i z` for all `i ≤ 64 m`, the final endpoint included. In n-a9bd8a5d1a the row stops at the
first entry into `[1,15]`, which may fall exactly on a block boundary (point raised in general chat
by fabianfranz). Here only departures `i < 64 m` are assumed, plus `1 ≤ z`; the endpoint is only
`≥ 1` (`SmallReach.pos_iter`).

* `count'`: `2^ℓ 48^J ≤ 147^J 2^L`.
* `linear'`: `619 ℓ ≤ 1000 J + 619 L`.
* `row_excess'`: `15232 m - 1238 L ≤ 1000 ∑_j W_j`.
* `row_quadratic'`: `76640 m - 24760 L ≤ 1000 P(z, m)`.
* `survival_of_upper'`: if `∑_i P(z_i, m_i) ≤ B` then `76640 ∑ m_i ≤ 1000 B + 24760 L #s`:
  the same aggregate inequality as `RowSum.survival_of_upper`, now with departure-only hypotheses.
-/

namespace CollatzConjecture.DepartureRow


open Finset CollatzConjecture.SignedPrefixGate

theorem count' {ℓ z L : ℕ} (hz1 : 1 ≤ z) (h : ∀ i < ℓ, 16 ≤ shortcutStep^[i] z)
    (hz : z ≤ 2 ^ L) : 2 ^ ℓ * 48 ^ oddCount ℓ z ≤ 147 ^ oddCount ℓ z * 2 ^ L := by
  have hs := SurviveOdd.survive ℓ z h
  have hl := SmallReach.pos_iter ℓ hz1
  calc 2 ^ ℓ * 48 ^ oddCount ℓ z = 2 ^ ℓ * 48 ^ oddCount ℓ z * 1 := by ring
    _ ≤ 2 ^ ℓ * 48 ^ oddCount ℓ z * shortcutStep^[ℓ] z := Nat.mul_le_mul_left _ hl
    _ ≤ 147 ^ oddCount ℓ z * z := hs
    _ ≤ 147 ^ oddCount ℓ z * 2 ^ L := Nat.mul_le_mul_left _ hz

theorem linear' {ℓ z L : ℕ} (hz1 : 1 ≤ z) (h : ∀ i < ℓ, 16 ≤ shortcutStep^[i] z)
    (hz : z ≤ 2 ^ L) : 619 * ℓ ≤ 1000 * oddCount ℓ z + 619 * L := by
  have hc := count' hz1 h hz
  generalize oddCount ℓ z = J at hc ⊢
  have h1 := Nat.pow_le_pow_left hc 619
  have k : 147 ^ 619 ≤ 48 ^ 619 * 2 ^ 1000 := by decide +kernel
  have k2 : (147 ^ 619) ^ J ≤ (48 ^ 619 * 2 ^ 1000) ^ J := Nat.pow_le_pow_left k J
  have e1 : (2 ^ ℓ * 48 ^ J) ^ 619 = 2 ^ (619 * ℓ) * 48 ^ (619 * J) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ, mul_comm J]
  have e2 : (147 ^ J * 2 ^ L) ^ 619 = (147 ^ 619) ^ J * 2 ^ (619 * L) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm J, mul_comm L]
  have e3 : (48 ^ 619 * 2 ^ 1000) ^ J * 2 ^ (619 * L) =
      2 ^ (1000 * J + 619 * L) * 48 ^ (619 * J) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ac_rfl
  rw [e1, e2] at h1
  have h2 : 2 ^ (619 * ℓ) * 48 ^ (619 * J) ≤ 2 ^ (1000 * J + 619 * L) * 48 ^ (619 * J) :=
    le_trans h1 (by rw [← e3]; exact Nat.mul_le_mul_right _ k2)
  have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

theorem row_excess' {z L m : ℕ} (hz1 : 1 ≤ z) (h : ∀ i < 64 * m, 16 ≤ shortcutStep^[i] z)
    (hz : z ≤ 2 ^ L) :
    (15232 * m : ℤ) - 1238 * L ≤
      1000 * ∑ j ∈ range m, ((2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64) := by
  have hl := linear' hz1 h hz
  have hs := RowExcess.blocks_sum z m
  have : ∑ j ∈ range m, ((2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64) =
      2 * (oddCount (64 * m) z : ℤ) - 64 * m := by
    rw [sum_sub_distrib, ← mul_sum, ← hs, Nat.cast_sum]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [this]
  have hl' : (619 : ℤ) * (64 * m) ≤ 1000 * oddCount (64 * m) z + 619 * L := by
    exact_mod_cast hl
  linarith

theorem row_quadratic' {z L m : ℕ} (hm : 0 < m) (hz1 : 1 ≤ z)
    (h : ∀ i < 64 * m, 16 ≤ shortcutStep^[i] z) (hz : z ≤ 2 ^ L) :
    (76640 * m : ℤ) - 24760 * L ≤ 1000 * RowSum.P z m := by
  have hr := row_excess' hz1 h hz
  unfold RowSum.P
  set W : ℕ → ℤ := fun j => (2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64 with hW
  have hcs : (∑ j ∈ range m, W j) ^ 2 ≤ (m : ℤ) * ∑ j ∈ range m, W j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℤ)) W
    simpa using this
  have hsum : ∑ j ∈ range m, (W j ^ 2 - 128) = ∑ j ∈ range m, W j ^ 2 - 128 * m := by
    rw [sum_sub_distrib]; simp only [sum_const, card_range, nsmul_eq_mul]; ring
  change (15232 * m : ℤ) - 1238 * L ≤ 1000 * ∑ j ∈ range m, W j at hr
  change (76640 * m : ℤ) - 24760 * L ≤ 1000 * ∑ j ∈ range m, (W j ^ 2 - 128)
  rw [hsum]
  generalize ∑ j ∈ range m, W j = S at hr hcs
  generalize ∑ j ∈ range m, W j ^ 2 = Q at hcs ⊢
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 : (0 : ℤ) ≤ (m : ℤ) * (Q - 20 * S + 100 * m) := by nlinarith [sq_nonneg (S - 10 * m)]
  have h2 : (0 : ℤ) ≤ Q - 20 * S + 100 * m := (mul_nonneg_iff_of_pos_left hm').mp h1
  linarith

theorem survival_of_upper' {ι : Type*} (s : Finset ι) (z m : ι → ℕ) (L : ℕ) (B : ℤ)
    (hm : ∀ i ∈ s, 0 < m i) (hz1 : ∀ i ∈ s, 1 ≤ z i)
    (h : ∀ i ∈ s, ∀ t < 64 * m i, 16 ≤ shortcutStep^[t] (z i))
    (hz : ∀ i ∈ s, z i ≤ 2 ^ L) (hB : ∑ i ∈ s, RowSum.P (z i) (m i) ≤ B) :
    76640 * (∑ i ∈ s, m i : ℤ) ≤ 1000 * B + 24760 * L * s.card := by
  have h1 : ∑ i ∈ s, ((76640 * m i : ℤ) - 24760 * L) ≤ ∑ i ∈ s, 1000 * RowSum.P (z i) (m i) :=
    sum_le_sum fun i hi => row_quadratic' (hm i hi) (hz1 i hi) (h i hi) (hz i hi)
  have e : ∑ i ∈ s, ((76640 * m i : ℤ) - 24760 * L) =
      76640 * ∑ i ∈ s, (m i : ℤ) - 24760 * L * s.card := by
    rw [sum_sub_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul]
    ring
  rw [e, ← mul_sum] at h1
  linarith

end CollatzConjecture.DepartureRow
