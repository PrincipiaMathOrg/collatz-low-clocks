import Collatz.Community.Ledger.J10CycleWordsLoc2

/-!
# `J = 10` cycle words: restricted location lemmas

Generated helper lemmas for the case analysis of the `J10CycleWordsP*` files. Each `rT_lo_hi` / `rU_lo_hi`
restricts the location disjunction `loc2t` / `loc2u` (the position of a point `x` among the
jumps `s j + n K`) to the positions `lo..hi`, given bounds on `x`. Each is proved by `omega`
from the monotonicity of the jumps.
-/

namespace J10CycleWords

set_option maxHeartbeats 1000000

/-- Location of `x` restricted to the positions 21..22 of `loct` (generated). -/
theorem rT_21_22 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K ≤ x) (h2 : x < s 1 + (1) * K) :
    (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (h)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 21..24 of `loct` (generated). -/
theorem rT_21_24 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K ≤ x) (h2 : x < s 2 + (1) * K) :
    (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 22..22 of `loct` (generated). -/
theorem rT_22_22 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K < x) (h2 : x < s 1 + (1) * K) :
    (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 22..24 of `loct` (generated). -/
theorem rT_22_24 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K < x) (h2 : x < s 2 + (1) * K) :
    (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 22..26 of `loct` (generated). -/
theorem rT_22_26 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K < x) (h2 : x < s 3 + (1) * K) :
    (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 22..28 of `loct` (generated). -/
theorem rT_22_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K < x) (h2 : x < s 4 + (1) * K) :
    (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 22..30 of `loct` (generated). -/
theorem rT_22_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K < x) (h2 : x < s 5 + (1) * K) :
    (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 22..32 of `loct` (generated). -/
theorem rT_22_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 0 + (1) * K < x) (h2 : x < s 6 + (1) * K) :
    (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 23..24 of `loct` (generated). -/
theorem rT_23_24 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K ≤ x) (h2 : x < s 2 + (1) * K) :
    (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (h)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 23..28 of `loct` (generated). -/
theorem rT_23_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K ≤ x) (h2 : x < s 4 + (1) * K) :
    (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 24..24 of `loct` (generated). -/
theorem rT_24_24 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K < x) (h2 : x < s 2 + (1) * K) :
    (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 24..26 of `loct` (generated). -/
theorem rT_24_26 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K < x) (h2 : x < s 3 + (1) * K) :
    (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 24..28 of `loct` (generated). -/
theorem rT_24_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K < x) (h2 : x < s 4 + (1) * K) :
    (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 24..30 of `loct` (generated). -/
theorem rT_24_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K < x) (h2 : x < s 5 + (1) * K) :
    (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 24..32 of `loct` (generated). -/
theorem rT_24_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K < x) (h2 : x < s 6 + (1) * K) :
    (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 24..34 of `loct` (generated). -/
theorem rT_24_34 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 1 + (1) * K < x) (h2 : x < s 7 + (1) * K) :
    (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 25..28 of `loct` (generated). -/
theorem rT_25_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K ≤ x) (h2 : x < s 4 + (1) * K) :
    (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 25..30 of `loct` (generated). -/
theorem rT_25_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K ≤ x) (h2 : x < s 5 + (1) * K) :
    (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 25..32 of `loct` (generated). -/
theorem rT_25_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K ≤ x) (h2 : x < s 6 + (1) * K) :
    (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 26..26 of `loct` (generated). -/
theorem rT_26_26 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K < x) (h2 : x < s 3 + (1) * K) :
    (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 26..28 of `loct` (generated). -/
theorem rT_26_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K < x) (h2 : x < s 4 + (1) * K) :
    (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 26..30 of `loct` (generated). -/
theorem rT_26_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K < x) (h2 : x < s 5 + (1) * K) :
    (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 26..32 of `loct` (generated). -/
theorem rT_26_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K < x) (h2 : x < s 6 + (1) * K) :
    (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 26..36 of `loct` (generated). -/
theorem rT_26_36 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 2 + (1) * K < x) (h2 : x < s 8 + (1) * K) :
    (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 27..28 of `loct` (generated). -/
theorem rT_27_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 3 + (1) * K ≤ x) (h2 : x < s 4 + (1) * K) :
    (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (h)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 27..30 of `loct` (generated). -/
theorem rT_27_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 3 + (1) * K ≤ x) (h2 : x < s 5 + (1) * K) :
    (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 28..28 of `loct` (generated). -/
theorem rT_28_28 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 3 + (1) * K < x) (h2 : x < s 4 + (1) * K) :
    (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 28..30 of `loct` (generated). -/
theorem rT_28_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 3 + (1) * K < x) (h2 : x < s 5 + (1) * K) :
    (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 28..32 of `loct` (generated). -/
theorem rT_28_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 3 + (1) * K < x) (h2 : x < s 6 + (1) * K) :
    (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 28..34 of `loct` (generated). -/
theorem rT_28_34 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 3 + (1) * K < x) (h2 : x < s 7 + (1) * K) :
    (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 29..30 of `loct` (generated). -/
theorem rT_29_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 4 + (1) * K ≤ x) (h2 : x < s 5 + (1) * K) :
    (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (h)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 29..32 of `loct` (generated). -/
theorem rT_29_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 4 + (1) * K ≤ x) (h2 : x < s 6 + (1) * K) :
    (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 30..30 of `loct` (generated). -/
theorem rT_30_30 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 4 + (1) * K < x) (h2 : x < s 5 + (1) * K) :
    (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Location of `x` restricted to the positions 31..32 of `loct` (generated). -/
theorem rT_31_32 {K : ℤ} {s : ℕ → ℤ} {H : ℤ → ℤ} {x : ℤ} (m0 : s 0 < s 1) (m1 : s 1 < s 2) (m2 : s 2 < s 3) (m3 : s 3 < s 4) (m4 : s 4 < s 5) (m5 : s 5 < s 6) (m6 : s 6 < s 7) (m7 : s 7 < s 8) (m8 : s 8 < s 9) (m9 : s 9 < s 10) (hlast : s 10 = s 0 + K) (A : x < s 0 + (0) * K ∨ s 0 + (2) * K ≤ x ∨ (x = s 0 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 9) - (-1)) ∨ (s 0 + (0) * K < x ∧ x < s 1 + (0) * K ∧ H x = H (s 0) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (x = s 1 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 0) - (0)) ∨ (s 1 + (0) * K < x ∧ x < s 2 + (0) * K ∧ H x = H (s 1) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (x = s 2 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 1) - (0)) ∨ (s 2 + (0) * K < x ∧ x < s 3 + (0) * K ∧ H x = H (s 2) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (x = s 3 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 2) - (0)) ∨ (s 3 + (0) * K < x ∧ x < s 4 + (0) * K ∧ H x = H (s 3) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (x = s 4 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 3) - (0)) ∨ (s 4 + (0) * K < x ∧ x < s 5 + (0) * K ∧ H x = H (s 4) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (x = s 5 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 4) - (0)) ∨ (s 5 + (0) * K < x ∧ x < s 6 + (0) * K ∧ H x = H (s 5) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (x = s 6 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 5) - (0)) ∨ (s 6 + (0) * K < x ∧ x < s 7 + (0) * K ∧ H x = H (s 6) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (x = s 7 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 6) - (0)) ∨ (s 7 + (0) * K < x ∧ x < s 8 + (0) * K ∧ H x = H (s 7) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (x = s 8 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 7) - (0)) ∨ (s 8 + (0) * K < x ∧ x < s 9 + (0) * K ∧ H x = H (s 8) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (x = s 9 + (0) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 8) - (0)) ∨ (s 9 + (0) * K < x ∧ x < s 0 + (1) * K ∧ H x = H (s 9) - (0) ∧ H (x - 1) = H (s 9) - (0)) ∨ (x = s 0 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 9) - (0)) ∨ (s 0 + (1) * K < x ∧ x < s 1 + (1) * K ∧ H x = H (s 0) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (x = s 1 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 0) - (1)) ∨ (s 1 + (1) * K < x ∧ x < s 2 + (1) * K ∧ H x = H (s 1) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (x = s 2 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 1) - (1)) ∨ (s 2 + (1) * K < x ∧ x < s 3 + (1) * K ∧ H x = H (s 2) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (x = s 3 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 2) - (1)) ∨ (s 3 + (1) * K < x ∧ x < s 4 + (1) * K ∧ H x = H (s 3) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (x = s 4 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 3) - (1)) ∨ (s 4 + (1) * K < x ∧ x < s 5 + (1) * K ∧ H x = H (s 4) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (x = s 6 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 5) - (1)) ∨ (s 6 + (1) * K < x ∧ x < s 7 + (1) * K ∧ H x = H (s 6) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (x = s 7 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 6) - (1)) ∨ (s 7 + (1) * K < x ∧ x < s 8 + (1) * K ∧ H x = H (s 7) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (x = s 8 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 7) - (1)) ∨ (s 8 + (1) * K < x ∧ x < s 9 + (1) * K ∧ H x = H (s 8) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (x = s 9 + (1) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 8) - (1)) ∨ (s 9 + (1) * K < x ∧ x < s 0 + (2) * K ∧ H x = H (s 9) - (1) ∧ H (x - 1) = H (s 9) - (1))) (h1 : s 5 + (1) * K ≤ x) (h2 : x < s 6 + (1) * K) :
    (x = s 5 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 4) - (1)) ∨ (s 5 + (1) * K < x ∧ x < s 6 + (1) * K ∧ H x = H (s 5) - (1) ∧ H (x - 1) = H (s 5) - (1)) := by
  rcases A with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl h
  · exact Or.inr (h)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end J10CycleWords
