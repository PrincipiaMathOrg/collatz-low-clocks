import Mathlib

/-!
# Joint B19 meet / Keep-hit gcd criterion (stage 2 design)

Source: delegate `lean-3441c5cdd640`, statement from
`n-05f53dada0`, hostile replay `n-13821c4555` (script
`audit/verify_thinking_d_b19_replay.py`); stage 1
`B19Survivor.lean` (land `16e0c888`) proved the sole
survivor arithmetic. The replay's two finite tests are
congruence tests: a buyer form `b + n * k` meets the B19
form `B + N * t` iff `gcd N n` divides `b - B`, and a
Keep gate `c + d * v` hits a founder form `A + M * u`
iff `gcd M d` divides `c - A`. This file proves those
criteria over `ℤ` (Bezout), the no-hit corollary used for
the ten zero-hit incidences, and records the 11 direct
primitive occurrence nodes as explicit data (length,
nodup, survivor membership).

Not proved: that the 11 nodes are all the occurrences
(reverse enumeration over the 4865-node graph), that the
Keep catalogue has 11618 gates or that ten incidences
have zero hits (catalogue extraction), sole-survivor
uniqueness, the exclusion, or MarkedRows i=18. Those
remain the enumeration/catalogue stages; this file is
the criterion they apply. Mirror:
`audit/verify_lean_f_b19_meet.py` ALL PASS. No axioms
beyond the standard ones.
-/

namespace CollatzConjecture.B19MeetCriterion

/-- Two affine forms meet (over `ℤ`) iff the gcd of the
slopes divides the difference of the constants. -/
theorem meet_iff {B N b n : ℤ} :
    (∃ t k : ℤ, B + N * t = b + n * k)
      ↔ (Int.gcd N n : ℤ) ∣ b - B := by
  constructor
  · rintro ⟨t, k, h⟩
    have hN : (Int.gcd N n : ℤ) ∣ N := (Int.gcd_dvd_left N n)
    have hn : (Int.gcd N n : ℤ) ∣ n := (Int.gcd_dvd_right N n)
    have : b - B = N * t - n * k := by linarith [h]
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hN t)
      (dvd_mul_of_dvd_left hn k)
  · rintro ⟨q, hq⟩
    have hbez : (Int.gcd N n : ℤ)
        = N * Int.gcdA N n + n * Int.gcdB N n :=
      Int.gcd_eq_gcd_ab N n
    refine ⟨Int.gcdA N n * q, -(Int.gcdB N n * q), ?_⟩
    have hdiff : b - B
        = N * (Int.gcdA N n * q)
          - n * (-(Int.gcdB N n * q)) := by
      rw [hq, hbez]; ring
    linarith [hdiff]

/-- Keep-hit form of the criterion: a gate `c + d * v`
hits a founder form `A + M * u` iff `gcd M d ∣ c - A`.
This is the replay's `(A - c) % gcd M d == 0` test. -/
theorem keep_hit_iff {A M c d : ℤ} :
    (∃ u v : ℤ, A + M * u = c + d * v)
      ↔ (Int.gcd M d : ℤ) ∣ c - A :=
  meet_iff

/-- Zero-hit corollary: if the gcd does not divide the
constant difference, no gate parameter hits. -/
theorem no_hit_of_not_dvd {A M c d : ℤ}
    (h : ¬ (Int.gcd M d : ℤ) ∣ c - A) :
    ∀ u v : ℤ, A + M * u ≠ c + d * v := by
  intro u v huv
  exact h (keep_hit_iff.mp ⟨u, v, huv⟩)

/-- The 11 direct primitive occurrence nodes from the
replay, as explicit data. Completeness (no other
occurrences, no via arrival) is NOT proved here. -/
def occurrenceNodes : List ℕ :=
  [143, 837, 1050, 1495, 2526, 3207, 4041, 4244, 4319,
    4575, 4683]

theorem occurrenceNodes_length :
    occurrenceNodes.length = 11 := rfl

theorem occurrenceNodes_nodup :
    occurrenceNodes.Nodup := by decide

theorem survivor_mem : 2526 ∈ occurrenceNodes := by
  decide

end CollatzConjecture.B19MeetCriterion
