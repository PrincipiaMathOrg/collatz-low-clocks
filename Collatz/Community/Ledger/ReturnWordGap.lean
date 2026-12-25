import Mathlib

/-!
# One inequality excludes anton's return word `(a, 1, …, 1)` (n-009eec5d93)

In n-009eec5d93 the return word with a run of `a = K - d ≥ 2` odd steps followed by `d` runs of
length one has affine data `L = 2^(K+d+1)`, `M = 3^K`, `B = M + L - 2^a 3^(d+1)`, and a periodic
integer root needs `(L - M) x = B` with `x > 1`. The note excludes it for `K < 512` by 54,038
divisibility tests, and for `K ≥ 512` via Simons–de Weger.

Here: `B - (L - M) = 2 · 3^(d+1) · (3^(a-1) - 2^(a-1))` and `L - M` is prime to 6, so a root
forces `L - M ∣ 3^(a-1) - 2^(a-1)`, hence `L - M ≤ 3^(a-1) - 2^(a-1)`. So the single inequality
`3^(a-1) - 2^(a-1) < 2^(K+d+1) - 3^K` excludes the word. (Exact replay: it holds at the least
admissible `d`, hence at all `d`, for every `2 ≤ K < 100000`, with no failure.)
-/

namespace CollatzConjecture.ReturnWordGap

/-- Written with `K = d + 2 + e`, so `a = e + 2`. -/
theorem no_root (d e : ℕ) (x : ℤ) (hx : 1 < x)
    (hgap : (3 : ℤ) ^ (e + 1) - 2 ^ (e + 1) < 2 ^ ((d + 2 + e) + d + 1) - 3 ^ (d + 2 + e))
    (h : ((2 : ℤ) ^ ((d + 2 + e) + d + 1) - 3 ^ (d + 2 + e)) * x =
      3 ^ (d + 2 + e) + 2 ^ ((d + 2 + e) + d + 1) - 2 ^ (e + 2) * 3 ^ (d + 1)) : False := by
  set D : ℤ := 2 ^ ((d + 2 + e) + d + 1) - 3 ^ (d + 2 + e) with hD
  set q : ℤ := 3 ^ (e + 1) - 2 ^ (e + 1) with hq
  have hq0 : 0 < q := by
    have : (2 : ℤ) ^ (e + 1) < 3 ^ (e + 1) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hkey : D * (x - 1) = (2 * 3 ^ (d + 1)) * q := by
    rw [mul_sub, h, hD, hq]; ring
  have h2 : ¬ (2 : ℤ) ∣ D := by
    intro h2
    have : (2 : ℤ) ∣ 3 ^ (d + 2 + e) := by
      have h2n : (2 : ℤ) ∣ 2 ^ ((d + 2 + e) + d + 1) := dvd_pow_self 2 (by omega)
      have := dvd_sub h2n h2
      rw [hD] at this; simpa using this
    have := Int.prime_two.dvd_of_dvd_pow this
    norm_num at this
  have h3 : ¬ (3 : ℤ) ∣ D := by
    intro h3
    have : (3 : ℤ) ∣ 2 ^ ((d + 2 + e) + d + 1) := by
      have h3n : (3 : ℤ) ∣ 3 ^ (d + 2 + e) := dvd_pow_self 3 (by omega)
      have := dvd_add h3 h3n
      rw [hD] at this; simpa using this
    have := Int.prime_three.dvd_of_dvd_pow this
    norm_num at this
  have c2 : IsCoprime D 2 :=
    ((Irreducible.coprime_iff_not_dvd Int.prime_two.irreducible).mpr h2).symm
  have c3 : IsCoprime D (3 ^ (d + 1)) :=
    (((Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).mpr h3).symm).pow_right
  have hc : IsCoprime D (2 * 3 ^ (d + 1)) := c2.mul_right c3
  have hdvd : D ∣ q := hc.dvd_of_dvd_mul_left ⟨x - 1, hkey.symm⟩
  have := Int.le_of_dvd hq0 hdvd
  linarith

/-- The same statement in anton's variables `K, d` with `d + 2 ≤ K` (`a = K - d ≥ 2`). -/
theorem no_root' (K d : ℕ) (hKd : d + 2 ≤ K) (x : ℤ) (hx : 1 < x)
    (hgap : (3 : ℤ) ^ (K - d - 1) - 2 ^ (K - d - 1) < 2 ^ (K + d + 1) - 3 ^ K)
    (h : ((2 : ℤ) ^ (K + d + 1) - 3 ^ K) * x = 3 ^ K + 2 ^ (K + d + 1) - 2 ^ (K - d) * 3 ^ (d + 1)) :
    False := by
  obtain ⟨e, rfl⟩ : ∃ e, K = d + 2 + e := ⟨K - d - 2, by omega⟩
  have e1 : d + 2 + e - d - 1 = e + 1 := by omega
  have e2 : d + 2 + e - d = e + 2 := by omega
  rw [e1] at hgap; rw [e2] at h
  exact no_root d e x hx hgap h

/-- Non-vacuity of `hgap` at the tightest case found (`K = 5`, `d = 2`): `3^2 - 2^2 = 5 < 8 = 2^8 - 3^5`. -/
example : (3 : ℤ) ^ (5 - 2 - 1) - 2 ^ (5 - 2 - 1) < 2 ^ (5 + 2 + 1) - 3 ^ 5 := by norm_num

end CollatzConjecture.ReturnWordGap
