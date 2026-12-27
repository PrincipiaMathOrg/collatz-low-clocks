import Collatz.Community.Ledger.CommonPeriod31Core

/- Common-period exponents, uniform slice
   (lean-0553a9e978f4). Critic steer
   disclosed: a finite count is not a chain
   link; this is the uniform statement the
   r = 31 finite check would feed. For every
   exponent pair (a, b), the candidate common
   period 144 * 2^a * 3^b has 2-part
   exponent a + 4 and 3-part exponent b + 2,
   refinement depth r = (a + 4) - b, necessity of 2^(a+4) dividing
   any common period given an attaining
   record, sufficiency for every record with
   ks dividing 2^a * 3^b, and minimality:
   the candidate divides every common period
   when a record attains ks = 2^a * 3^b * u.
   Specialising a = 41, b = 14 recovers
   r = 31. NOT proved: descent.tsv replay
   maxima, p_31 DP definition, onset; those
   remain explicit unproved inputs. -/

namespace CommonPeriodUniformCore

/-- Uniform period arithmetic for all
    exponents: `144 * 2^a * 3^b` equals
    `2^(a+4) * 3^(b+2)`. -/
theorem period_eq_uniform (a b : Nat) :
    144 * 2 ^ a * 3 ^ b
      = 2 ^ (a + 4) * 3 ^ (b + 2) := by
  have h144 : (144 : Nat) = 2 ^ 4 * 3 ^ 2 := by
    norm_num
  rw [h144,
    show (2 ^ 4 * 3 ^ 2) * 2 ^ a * 3 ^ b
      = (2 ^ 4 * 2 ^ a) * (3 ^ 2 * 3 ^ b) by ring,
    ← pow_add, ← pow_add]
  congr 1 <;> congr 1 <;> omega

/-- Uniform refinement depth: when
    depth `(a + 4) - b` (2-part exponent
    minus the record 3-exponent). -/
theorem depth_uniform {a b : Nat}
    (h : b ≤ a + 4) :
    ((a + 4) - b) + b = a + 4 := by omega

/-- Uniform necessity: a common period `M`
    that is a multiple of `144 * ks` for an
    attaining record `ks = 2^a * u` is
    divisible by `2^(a+4)`. -/
theorem two_pow_dvd_period_uniform
    (a M ks u : Nat)
    (hks : ks = 2 ^ a * u)
    (hM : 144 * ks ∣ M) :
    2 ^ (a + 4) ∣ M := by
  have h1 : 2 ^ (a + 4) ∣ 144 * ks := by
    rw [hks]
    refine ⟨9 * u, ?_⟩
    rw [pow_add]
    ring
  exact dvd_trans h1 hM

/-- Uniform sufficiency: `144 * ks` divides
    the candidate period whenever
    `ks ∣ 2^a * 3^b`. -/
theorem period_multiple_uniform
    (a b ks : Nat)
    (hks : ks ∣ 2 ^ a * 3 ^ b) :
    144 * ks ∣ 144 * 2 ^ a * 3 ^ b := by
  obtain ⟨c, hc⟩ := hks
  refine ⟨c, ?_⟩
  rw [show 144 * 2 ^ a * 3 ^ b
      = 144 * (2 ^ a * 3 ^ b) by ring, hc]
  ring

/-- Uniform minimality: if a record attains
    `ks = 2^a * 3^b * u`, the candidate
    period divides every common period `M`
    that is a multiple of `144 * ks`. -/
theorem candidate_dvd_period_uniform
    (a b M ks u : Nat)
    (hks : ks = 2 ^ a * 3 ^ b * u)
    (hM : 144 * ks ∣ M) :
    144 * 2 ^ a * 3 ^ b ∣ M := by
  have h1 : 144 * 2 ^ a * 3 ^ b ∣ 144 * ks := by
    rw [hks]
    refine ⟨u, ?_⟩
    ring
  exact dvd_trans h1 hM

/-- Depth is monotone in the 2-exponent and
    antitone in the 3-exponent, uniformly:
    raising `a` by one raises the depth by
    one; raising `b` by one lowers it by
    one (in the regime `b <= a + 4`). -/
theorem depth_step (a b : Nat)
    (h : b ≤ a + 4) :
    ((a + 1) + 4) - b
        = ((a + 4) - b) + 1 ∧
      (a + 4) - (b + 1)
        = ((a + 4) - b) - 1 := by
  constructor <;> omega

/-- Specialisation to the finite check:
    `a = 41`, `b = 14` gives period
    `2^45 * 3^16` and depth `31`, matching
    the landed `CommonPeriod31Core`. -/
theorem specialize_41_14 :
    144 * 2 ^ 41 * 3 ^ 14 = 2 ^ 45 * 3 ^ 16 ∧
      (41 + 4) - 14 = 31 :=
  ⟨period_eq_uniform 41 14, by norm_num⟩

/-- Package: given the replay maxima as
    explicit hypotheses at uniform exponents
    (attaining record and every record
    dividing `2^a * 3^b`), the candidate
    period works for every record, divides
    every common period, and has depth
    `a + 4 - b`. Replay, p_31 DP and onset
    remain unproved inputs. -/
theorem package (a b M ks_max u : Nat)
    (h : b ≤ a + 4)
    (hmax : ks_max = 2 ^ a * 3 ^ b * u)
    (hM : 144 * ks_max ∣ M) :
    (∀ ks : Nat, ks ∣ 2 ^ a * 3 ^ b →
      144 * ks ∣ 144 * 2 ^ a * 3 ^ b) ∧
    144 * 2 ^ a * 3 ^ b ∣ M ∧
    ((a + 4) - b) + b = a + 4 :=
  ⟨fun ks hks => period_multiple_uniform a b ks hks,
    candidate_dvd_period_uniform a b M ks_max u
      hmax hM,
    depth_uniform h⟩

end CommonPeriodUniformCore
