import Collatz.Community.Ledger.PhysicalShadowClockCharts
import Collatz.Community.Ledger.PhysicalLargeEndpoint
import Collatz.Community.Ledger.PhysicalPeriodicSize

/-! # Independent clock rigidity on the high fixed-point shells -/
namespace CollatzConjecture.PhysicalShadowHighClocks

open Function

open private lag_period from Collatz.Community.Ledger.PhysicalLargeEndpoint

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem first_of_square {B F : ℕ}
    (final : shortcutStep^[F+1] B = shortcutStep^[F+1] (9*B-1))
    (prior : shortcutStep^[F] B ≠ shortcutStep^[F] (9*B-1))
    (large : 8^(F+1) < (shortcutStep^[F+1] B)^2) :
    ThreePhysicalFirstMeetings.First B (F+1) := by
  refine ⟨final, ?_⟩
  intro i j hi hj meet
  let z := shortcutStep^[F+1] B
  have hz : 0 < z := by
    by_contra! h
    have hzero : z = 0 := Nat.eq_zero_of_le_zero h
    have hlarge : 8^(F+1) < z^2 := large
    simp [hzero] at hlarge
  have noPeriod {d : ℕ} (hd : 0 < d) (hs : d ≤ F+1)
      (period : shortcutStep^[d] z = z) : False :=
    (not_le_of_gt large) ((PhysicalPeriodicSize.square_le_eight_pow hz hd period).trans
      (Nat.pow_le_pow_right (by decide) hs))
  have eq : i = j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (noPeriod (d := j-i) (by omega) (by omega) (lag_period lt.le hj meet final)).elim
    · exact eq
    · have loop := lag_period gt.le hi meet.symm final.symm
      rw [← final] at loop
      exact (noPeriod (d := i-j) (by omega) (by omega) loop).elim
  subst j
  have corner : i = F+1 := by
    by_contra ne
    have le : i ≤ F := by omega
    apply prior
    calc
      _ = shortcutStep^[F-i] (shortcutStep^[i] B) := by rw [← iterate_add_apply, Nat.sub_add_cancel le]
      _ = _ := by rw [meet, ← iterate_add_apply, Nat.sub_add_cancel le]
  exact ⟨corner, corner⟩

private theorem shell_growth (J t e h0 h : ℕ) (high : h0 ≤ h)
    (base : 4^t * 8^(J+h0+t) < 9^(h0+e)) :
    4^t * 8^(J+h+t) < 9^(h+e) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le high
  exact calc
    _ = (4^t * 8^(J+h0+t)) * 8^n := by
      rw [show J+(h0+n)+t = J+h0+t+n by omega, pow_add, Nat.mul_assoc]
    _ < 9^(h0+e) * 8^n := Nat.mul_lt_mul_of_pos_right base (by positivity)
    _ ≤ 9^(h0+e) * 9^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, show h0+e+n = h0+n+e by omega]

private theorem endpoint_square (h e t F u z : ℕ) (hu : 0 < u)
    (mass : 3^(h+e)*u ≤ 2^t*z) (growth : 4^t*8^F < 9^(h+e)) :
    8^F < z^2 := by
  have bound : 3^(h+e) ≤ 2^t*z := (Nat.le_mul_of_pos_right _ hu).trans mass
  have square : 9^(h+e) ≤ 4^t*z^2 := calc
    _ = (3^(h+e))^2 := by rw [← pow_mul, Nat.mul_comm (h+e) 2, pow_mul]; rfl
    _ ≤ (2^t*z)^2 := Nat.pow_le_pow_left bound 2
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm t 2, pow_mul]; rfl
  exact lt_of_not_ge fun contra => (not_lt_of_ge (Nat.mul_le_mul_left _ contra)) (growth.trans_le square)

/-- Every positive cofactor with the exit phase has the exact first meeting at this height. -/
theorem row224 (h u : ℕ) (high : 1357 ≤ h) (hu : 0 < u)
    (phase : (3^(h+26)*u) % 2^32 = 818748825) :
    ThreePhysicalFirstMeetings.First (2^(51+h)*u-908) (51+h+32) :=
  first_of_square (F := 51+h+31)
    (PhysicalShadowClockCharts.row224 h u hu phase)
    (PhysicalShadowClockCharts.row224_apart h u hu phase)
    (endpoint_square h 26 32 (51+h+32) u _ hu
      (PhysicalShadowClockCharts.row224_endpoint_lower h u hu)
      (shell_growth 51 32 26 1357 h high (by decide +kernel)))

/-- Every positive cofactor with the exit phase has the exact first meeting at this height. -/
theorem row303 (h u : ℕ) (high : 976 ≤ h) (hu : 0 < u)
    (phase : (3^(h+31)*u) % 2^18 = 7971) :
    ThreePhysicalFirstMeetings.First (2^(58+h)*u-485) (58+h+18) :=
  first_of_square (F := 58+h+17)
    (PhysicalShadowClockCharts.row303 h u hu phase)
    (PhysicalShadowClockCharts.row303_apart h u hu phase)
    (endpoint_square h 31 18 (58+h+18) u _ hu
      (PhysicalShadowClockCharts.row303_endpoint_lower h u hu)
      (shell_growth 58 18 31 976 h high (by decide +kernel)))

/-- Every positive cofactor with the exit phase has the exact first meeting at this height. -/
theorem row314 (h u : ℕ) (high : 2216 ≤ h) (hu : 0 < u)
    (phase : (3^(h+44)*u) % 2^54 = 5054203067273963) :
    ThreePhysicalFirstMeetings.First (2^(82+h)*u-5102) (82+h+54) :=
  first_of_square (F := 82+h+53)
    (PhysicalShadowClockCharts.row314 h u hu phase)
    (PhysicalShadowClockCharts.row314_apart h u hu phase)
    (endpoint_square h 44 54 (82+h+54) u _ hu
      (PhysicalShadowClockCharts.row314_endpoint_lower h u hu)
      (shell_growth 82 54 44 2216 h high (by decide +kernel)))

#print axioms row224
#print axioms row303
#print axioms row314

end CollatzConjecture.PhysicalShadowHighClocks
