import Collatz.Community.Ledger.PhysicalShadowClockCharts
import Collatz.Community.Ledger.ThreePhysicalFirstMeetings
import Collatz.Community.Ledger.PhysicalLargeEndpoint

/-! # Exact independent clocks on the three explicit fixed-point charts -/
namespace CollatzConjecture.PhysicalShadowExactClocks

open PhysicalLargeEndpoint

private theorem endpoint_ge (h e t F u z k : ℕ)
    (hpow : F ≤ h+e+k) (hu : 2^t * 3^k ≤ u)
    (hz : 3^(h+e)*u ≤ 2^t*z) : 3^F ≤ z := by
  exact Nat.le_of_mul_le_mul_left (by
    calc
      2^t * 3^F ≤ 2^t * 3^(h+e+k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hpow)
      _ = 3^(h+e) * (2^t * 3^k) := by rw [pow_add]; ring
      _ ≤ 3^(h+e) * u := Nat.mul_le_mul_left _ hu
      _ ≤ 2^t * z := hz) (by positivity)

/-- The explicit row 224 chart has one meeting in its independent clock square. -/
theorem row224 (h u : ℕ) (hu : 2^32 * 3^58 ≤ u)
    (phase : (3^(h+26)*u) % 2^32 = 818748825) :
    ThreePhysicalFirstMeetings.First (2^(51+h)*u-908) (51+h+32) := by
  exact
    have pos : 0 < u := lt_of_lt_of_le (by positivity) hu
    first_of_large (F := 51+h+31)
      (PhysicalShadowClockCharts.row224 h u pos phase)
      (PhysicalShadowClockCharts.row224_apart h u pos phase)
      (endpoint_ge h 26 32 (51+h+32) u _ 58 (by omega) hu
        (PhysicalShadowClockCharts.row224_endpoint_lower h u pos))

/-- The explicit row 303 chart has one meeting in its independent clock square. -/
theorem row303 (h u : ℕ) (hu : 2^18 * 3^46 ≤ u)
    (phase : (3^(h+31)*u) % 2^18 = 7971) :
    ThreePhysicalFirstMeetings.First (2^(58+h)*u-485) (58+h+18) := by
  exact
    have pos : 0 < u := lt_of_lt_of_le (by positivity) hu
    first_of_large (F := 58+h+17)
      (PhysicalShadowClockCharts.row303 h u pos phase)
      (PhysicalShadowClockCharts.row303_apart h u pos phase)
      (endpoint_ge h 31 18 (58+h+18) u _ 46 (by omega) hu
        (PhysicalShadowClockCharts.row303_endpoint_lower h u pos))

/-- The explicit row 314 chart has one meeting in its independent clock square. -/
theorem row314 (h u : ℕ) (hu : 2^54 * 3^93 ≤ u)
    (phase : (3^(h+44)*u) % 2^54 = 5054203067273963) :
    ThreePhysicalFirstMeetings.First (2^(82+h)*u-5102) (82+h+54) := by
  exact
    have pos : 0 < u := lt_of_lt_of_le (by positivity) hu
    first_of_large (F := 82+h+53)
      (PhysicalShadowClockCharts.row314 h u pos phase)
      (PhysicalShadowClockCharts.row314_apart h u pos phase)
      (endpoint_ge h 44 54 (82+h+54) u _ 93 (by omega) hu
        (PhysicalShadowClockCharts.row314_endpoint_lower h u pos))

#print axioms row224
#print axioms row303
#print axioms row314

end CollatzConjecture.PhysicalShadowExactClocks
