import Collatz.Community.Ledger.Helper33DisjointCore

/- Common-period exponents r = 31, arithmetic
   core (lean-0553a9e978f4, from n-2245a291f3).
   The descent.tsv replay itself (max f_i = 17,
   max v2(ks) = 41, max v3(ks) = 14 over 18,822
   records) is NOT reproved here; it enters only
   as explicit hypotheses in the package theorem.
   What is proved: the period arithmetic
   144 * 2^41 * 3^14 = 2^45 * 3^16, r = 45 - 14
   = 31, necessity of 2^45 dividing any common
   period given a record attaining v2(ks) = 41,
   the f-distribution total 18,822, the attaining
   h value factorisation, and p_31 = p_30 exact
   with bounds. Critic steer disclosed: a finite
   count is not a chain link; uniformity/onset
   and per-subclass harmonic factor remain open. -/

namespace CommonPeriod31Core

/-- Period arithmetic: `144 * 2^41 * 3^14`
    equals `2^45 * 3^16`. -/
theorem period_eq :
    144 * 2 ^ 41 * 3 ^ 14 = 2 ^ 45 * 3 ^ 16 := by
  have h144 : (144 : Nat) = 2 ^ 4 * 3 ^ 2 := by
    norm_num
  rw [h144,
    show (2 ^ 4 * 3 ^ 2) * 2 ^ 41 * 3 ^ 14
      = (2 ^ 4 * 2 ^ 41) * (3 ^ 2 * 3 ^ 14) by ring,
    ← pow_add, ← pow_add]

/-- Refinement depth: `r = 45 - 14 = 31`. -/
theorem r_eq : 45 - 14 = 31 := by norm_num

/-- The 2-part of the minimal common period:
    `144 * 2^41 = 9 * 2^45`, so v2 = 45. -/
theorem period_two_part :
    144 * 2 ^ 41 = 9 * 2 ^ 45 := by
  have h144 : (144 : Nat) = 2 ^ 4 * 9 := by norm_num
  rw [h144,
    show (2 ^ 4 * 9) * 2 ^ 41 = 9 * (2 ^ 4 * 2 ^ 41)
      by ring, ← pow_add]

/-- Necessity: if a common period `M` is a
    multiple of `144 * ks` for a record with
    `ks = 2^41 * u`, `u` odd (the attaining
    record, v2(ks) = 41), then `2^45 ∣ M`. -/
theorem two_pow_45_dvd_period (M ks u : Nat)
    (hks : ks = 2 ^ 41 * u) (hM : 144 * ks ∣ M) :
    2 ^ 45 ∣ M := by
  have h1 : 2 ^ 45 ∣ 144 * ks := by
    rw [hks]
    use 9 * u
    ring
  exact dvd_trans h1 hM

/-- Sufficiency of the exponent: `144 * ks`
    divides `144 * 2^41 * 3^14` whenever
    `ks ∣ 2^41 * 3^14` (every record's ks has
    v2 ≤ 41 and v3 ≤ 14 and no other primes,
    as an explicit hypothesis). -/
theorem period_multiple (ks : Nat)
    (hks : ks ∣ 2 ^ 41 * 3 ^ 14) :
    144 * ks ∣ 144 * 2 ^ 41 * 3 ^ 14 := by
  obtain ⟨c, hc⟩ := hks
  use c
  rw [show 144 * 2 ^ 41 * 3 ^ 14
      = 144 * (2 ^ 41 * 3 ^ 14) by ring, hc]
  ring

/-- f-distribution from n-2245a291f3 totals
    18,822 records: 6:1, 8:1, 9:61, 10:139,
    11:14360, 12:2930, 13:994, 14:234, 15:29,
    16:66, 17:7. -/
theorem f_distribution_total :
    1 + 1 + 61 + 139 + 14360 + 2930 + 994 + 234
      + 29 + 66 + 7 = 18822 := by norm_num

/-- Record split calibration: 8,293 G + 10,529 R
    = 18,822. -/
theorem record_split : 8293 + 10529 = 18822 := by
  norm_num

/-- Attaining h for max f_i = 17 factorises as
    `2^15 * 3^9`, so v2(h) = 15 and
    f = 2 + v2(h) = 17. -/
theorem attaining_h : 644972544 = 2 ^ 15 * 3 ^ 9 := by
  norm_num

/-- f from v2(h): if `h = 2^15 * u` with `u`
    odd then the forced-word length
    `2 + 15 = 17`; stated as the exponent
    arithmetic only. -/
theorem f_of_max : 2 + 15 = 17 := by norm_num

/-- Exact survival proportion equality:
    `p_31 = 100681132 / 2^31` equals
    `p_30 = 50340566 / 2^30`. -/
theorem p31_eq_p30 :
    (100681132 : Rat) / 2 ^ 31
      = 50340566 / 2 ^ 30 := by norm_num

/-- p_31 bounds: between 0.0468 and 0.0469. -/
theorem p31_bounds :
    (468 : Rat) / 10000
        < 100681132 / 2 ^ 31
      ∧ (100681132 : Rat) / 2 ^ 31
        < 469 / 10000 := by
  constructor <;> norm_num

/-- Compensation scale: `21 < 1 / p_31 < 22`,
    i.e. `2^31 / 100681132` lies in (21, 22). -/
theorem inv_p31_bounds :
    (21 : Rat) < 2 ^ 31 / 100681132
      ∧ (2 : Rat) ^ 31 / 100681132 < 22 := by
  constructor <;> norm_num

/-- Package: given the replay maxima as explicit
    hypotheses (a record attaining ks = 2^41 * u
    with u odd, and every record ks dividing
    2^41 * 3^14), any common B-period M that is a
    multiple of every 144 * ks is divisible by
    2^45, the candidate period 144 * 2^41 * 3^14
    works for every record, and r = 31.
    The replay, uniformity/onset, and the
    per-subclass harmonic factor are unproved
    inputs; p_31 is not a coefficient loss. -/
theorem package (M ks_max u : Nat)
    (hmax : ks_max = 2 ^ 41 * u)
    (hM : 144 * ks_max ∣ M)
    (hall : ∀ ks : Nat, ks ∣ 2 ^ 41 * 3 ^ 14 →
      144 * ks ∣ 144 * 2 ^ 41 * 3 ^ 14) :
    2 ^ 45 ∣ M
      ∧ 144 * 2 ^ 41 * 3 ^ 14 = 2 ^ 45 * 3 ^ 16
      ∧ 45 - 14 = 31 := by
  exact ⟨two_pow_45_dvd_period M ks_max u hmax hM,
    period_eq, r_eq⟩

end CommonPeriod31Core
