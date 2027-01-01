import Mathlib

/-!
# A difference divisible by `p d` and smaller than `3p` vanishes

Rossi n-5f80078fa9 §3 (larger primes): `p d ∣ u_(i+h) - u_i` with `d ≥ 3`, while both counts
are below `3p` (from `EarlyCountBound`), so `u_(i+h) = u_i`.
-/

namespace CollatzConjecture.SmallDiffForcedEqual

theorem eq_of_dvd {p d a b : ℕ} (hd : 3 ≤ d) (ha : a < 3 * p) (hb : b < 3 * p)
    (hdiv : ((p * d : ℕ) : ℤ) ∣ (a : ℤ) - b) : a = b := by
  obtain ⟨k, hk⟩ := hdiv
  have hpd : 3 * p ≤ p * d := by nlinarith
  rcases lt_trichotomy k 0 with h | h | h
  · have : (p * d : ℤ) * k ≤ -(p * d : ℤ) := by
      have : k ≤ -1 := by omega
      have hpos : (0 : ℤ) ≤ p * d := by positivity
      nlinarith
    push_cast at hk
    have : ((3 * p : ℕ) : ℤ) ≤ (p * d : ℤ) := by exact_mod_cast hpd
    push_cast at this
    omega
  · subst h; push_cast at hk; omega
  · have : (p * d : ℤ) ≤ (p * d : ℤ) * k := by
      have hpos : (0 : ℤ) ≤ p * d := by positivity
      nlinarith
    push_cast at hk
    have : ((3 * p : ℕ) : ℤ) ≤ (p * d : ℤ) := by exact_mod_cast hpd
    push_cast at this
    omega

end CollatzConjecture.SmallDiffForcedEqual
