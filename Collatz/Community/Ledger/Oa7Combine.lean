import Mathlib
import Collatz.Community.Ledger.Oa7GapBound
import Collatz.Community.Ledger.Oa7TailBound

/- OA7 combine chunk (lean-f prep, do-not-submit until
   Oa7TailBound lands): joins the landed gap lower bound
   (Oa7GapBound) with the tail/error upper bounds
   (Oa7TailBound) to bound the gap exponent d.
   Finite E-type enumeration is NOT in this file;
   hypotheses explicit; absorption NOT asserted. -/

namespace Collatz.Community.Ledger.Oa7Combine

open Finset
open Collatz.Community.Ledger.Oa7GapBound
open Collatz.Community.Ledger.Oa7TailBound

/-- Integer val is at positive distance from P / 2^G. -/
theorem val_distance_pos {v P : ℤ} {G : ℕ} (hG : 1 ≤ G)
    (hP : Odd P) : 0 < |(v : ℚ) - P / (2 : ℚ) ^ G| := by
  have h := gap_lower (v := v) hG hP
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ G := by positivity
  linarith

/-- Gap lower bound plus a tail upper bound bounds 2^d. -/
theorem gap_tail_pow_le {v P : ℤ} {G d : ℕ} {tail C : ℚ}
    (hG : 1 ≤ G) (hP : Odd P)
    (hdist : |(v : ℚ) - P / (2 : ℚ) ^ G| ≤ tail)
    (htail : tail ≤ C / (2 : ℚ) ^ (G + d)) :
    (2 : ℚ) ^ d ≤ C :=
  gap_pow_le (le_trans (gap_lower hG hP) (le_trans hdist htail))

/-- Closed-form tail bound plus gap lower bound. -/
theorem gap_tail_closed_pow_le {v P : ℤ} {G d j n : ℕ}
    {a : ℕ → ℚ} (hG : 1 ≤ G) (hP : Odd P)
    (hdist : |(v : ℚ) - P / (2 : ℚ) ^ G|
      ≤ ∑ r ∈ Finset.range n, a r)
    (hterm : ∀ r ∈ Finset.range n,
      a r ≤ (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (G + d + r)) :
    (2 : ℚ) ^ d
      ≤ (3 : ℚ) ^ (j + 1) * (2 * (3 / 2 : ℚ) ^ n) := by
  have htail := tail_le_closed hterm (geom_three_half_le n)
  have heq : (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ (G + d)
        * (2 * (3 / 2 : ℚ) ^ n)
      = ((3 : ℚ) ^ (j + 1) * (2 * (3 / 2 : ℚ) ^ n))
        / (2 : ℚ) ^ (G + d) := by
    rw [div_mul_eq_mul_div]
  have htail2 : (∑ r ∈ Finset.range n, a r)
      ≤ ((3 : ℚ) ^ (j + 1) * (2 * (3 / 2 : ℚ) ^ n))
        / (2 : ℚ) ^ (G + d) := by
    rw [← heq]
    exact htail
  exact gap_pow_le (le_trans (gap_lower hG hP)
    (le_trans hdist htail2))

/-- Error-combine form: tail plus |u| / 2^s upper bound. -/
theorem error_gap_pow_le {v P : ℤ} {G d s : ℕ}
    {tail u C : ℚ} (hG : 1 ≤ G) (hP : Odd P)
    (hs : G + d ≤ s)
    (hdist : |(v : ℚ) - P / (2 : ℚ) ^ G|
      ≤ tail + |u| / (2 : ℚ) ^ s)
    (htail : tail ≤ C / (2 : ℚ) ^ (G + d)) :
    (2 : ℚ) ^ d ≤ C + |u| :=
  gap_pow_le (le_trans (gap_lower hG hP)
    (le_trans hdist (error_le hs htail)))

/-- The j = 0 case with a tail upper bound. -/
theorem zero_case_tail {v : ℤ} {G1 : ℕ} {tail C : ℚ}
    (hv : 4 ≤ v)
    (hdist : |(v : ℚ) - 1| ≤ tail)
    (htail : tail ≤ C / (2 : ℚ) ^ G1) :
    3 * (2 : ℚ) ^ G1 ≤ C :=
  gap_zero_case hv (le_trans hdist htail)

/-- A term bounded at a larger gap exponent is bounded
    at the smaller one. -/
theorem term_gap_le {a : ℚ} {m Gn r G : ℕ}
    (h : Gn + r ≤ G)
    (ha : a ≤ (3 : ℚ) ^ m / (2 : ℚ) ^ G) :
    a ≤ (3 : ℚ) ^ m / (2 : ℚ) ^ (Gn + r) :=
  le_trans ha (term_le_of_gap h)

/-- Termwise tail bound with geometric closed form,
    no separate geometric hypothesis needed. -/
theorem geom_tail_le {a : ℕ → ℚ} {j Gn n : ℕ}
    (hterm : ∀ r ∈ Finset.range n,
      a r ≤ (3 : ℚ) ^ (j + 1 + r) / (2 : ℚ) ^ (Gn + r)) :
    ∑ r ∈ Finset.range n, a r
      ≤ (3 : ℚ) ^ (j + 1) / (2 : ℚ) ^ Gn
        * (2 * (3 / 2 : ℚ) ^ n) :=
  tail_le_closed hterm (geom_three_half_le n)

/-- Contrapositive: C below 2^d excludes the combined
    lower/upper bound configuration. -/
theorem gap_excluded_of_C_lt {C : ℚ} {G d : ℕ}
    (hC : C < (2 : ℚ) ^ d) :
    ¬ (1 / (2 : ℚ) ^ G ≤ C / (2 : ℚ) ^ (G + d)) := by
  intro h
  have hle := gap_pow_le h
  linarith

end Collatz.Community.Ledger.Oa7Combine
