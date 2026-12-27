import Mathlib

/-!
# Word-pair truncation / profile lemmas (abstract core)

Part `lean-ccb391e4363a`.  Abstract algebra for exact minimizer
end/suffix structure in Step-on-S clock pricing of `(2;1,4)` sibling
families, toward `noDivergentOrbit`/`noNontrivialCycle`:

* Truncation: last letters `(0,0)` (`Ca' = Ca`, `Cb' = Cb`) and `(1,1)`
  (`Ca = 3 * Ca' + 2^(L-1)`, `Cb = 3 * Cb' + 2^(L-1)`) preserve the
  class equation `Cb - Ca = 3^oa * (3^d - 1)` at `(d, L-1)`
  (with `oa - 1` in the `(1,1)` case, `oa ≥ 1`).
* Mixed truncation impossibility: `2^(L-2) = 3^(oa-1)` and
  `3^(d+oa-1) = 2^(L-2)` are impossible unless both sides are `1`
  (unique factorization / parity), with the exact exceptional cases.
* Profile identity: `Ca / 3^oa - 1 = 3^d * (Cb / 3^ob - 1)` given
  `Cb - Ca = 3^oa * (3^d - 1)` and `ob = oa + d` (over ℚ).

Suffix `v3` splitting and profile inequalities are NOT proved here;
they remain explicit remaining goals.  `mu` values are paper+finite
only.  Collatz is not proved.
-/

namespace TruncationProfile

/-- Truncation `(0,0)`: class equation preserved verbatim. -/
theorem trunc_zero_zero {Ca Cb Ca' Cb' : ℤ} {oa d : ℕ}
    (hCa : Ca' = Ca) (hCb : Cb' = Cb)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    Cb' - Ca' = 3 ^ oa * (3 ^ d - 1) := by
  rw [hCa, hCb]; exact hdiff

/-- Truncation `(1,1)`: class equation at `oa - 1` (needs `oa ≥ 1`). -/
theorem trunc_one_one {Ca Cb Ca' Cb' : ℤ} {oa d L : ℕ} (hoa : 1 ≤ oa)
    (hCa : Ca = 3 * Ca' + 2 ^ (L - 1)) (hCb : Cb = 3 * Cb' + 2 ^ (L - 1))
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    Cb' - Ca' = 3 ^ (oa - 1) * (3 ^ d - 1) := by
  have hpow : (3 : ℤ) ^ oa = 3 * 3 ^ (oa - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, oa = m + 1 := ⟨oa - 1, by omega⟩
    rw [show m + 1 - 1 = m from rfl, pow_succ]
    ring
  have e1 : (3 : ℤ) ^ oa * (3 ^ d - 1) = 3 * (3 ^ (oa - 1) * (3 ^ d - 1)) := by
    rw [hpow]; ring
  linarith [hdiff, hCa, hCb, e1]

/-- A power of 2 equals a power of 3 only when both exponents are 0. -/
theorem pow_two_eq_pow_three {m n : ℕ} (h : 2 ^ m = 3 ^ n) :
    m = 0 ∧ n = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at h
    constructor
    · rfl
    · by_contra hn
      have h3 : 3 ≤ 3 ^ n := by
        calc (3 : ℕ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · exfalso
    have hodd : Odd (3 ^ n) := Odd.pow (by norm_num)
    have heven : Even (2 ^ m) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      exact ⟨2 ^ k, by ring⟩
    rw [h] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven

/-- Mixed truncation equation `2^(L-2) = 3^(oa-1)` forces `L ≤ 2`
and `oa ≤ 1`. -/
theorem mixed_trunc_impossible₁ {L oa : ℕ} (h : 2 ^ (L - 2) = 3 ^ (oa - 1)) :
    L ≤ 2 ∧ oa ≤ 1 := by
  obtain ⟨h1, h2⟩ := pow_two_eq_pow_three h
  omega

/-- Mixed truncation equation `3^(d+oa-1) = 2^(L-2)` forces
`d + oa ≤ 1` and `L ≤ 2`; in particular impossible for `d ≥ 1, oa ≥ 1`. -/
theorem mixed_trunc_impossible₂ {L oa d : ℕ}
    (h : 3 ^ (d + oa - 1) = 2 ^ (L - 2)) : d + oa ≤ 1 ∧ L ≤ 2 := by
  obtain ⟨h1, h2⟩ := pow_two_eq_pow_three h.symm
  omega

/-- Profile identity over ℚ. -/
theorem profile_identity {Ca Cb : ℚ} {oa ob d : ℕ} (hob : ob = oa + d)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    Ca / 3 ^ oa - 1 = 3 ^ d * (Cb / 3 ^ ob - 1) := by
  have h1 : (3 : ℚ) ^ oa ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (3 : ℚ) ^ ob ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ ob = 3 ^ oa * 3 ^ d := by
    rw [hob, pow_add]
  rw [h3]
  have h4 : (3 : ℚ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  have e1 : (3 : ℚ) ^ oa * (3 ^ d - 1) = 3 ^ oa * 3 ^ d - 3 ^ oa := by ring
  nlinarith [hdiff, e1]

end TruncationProfile
