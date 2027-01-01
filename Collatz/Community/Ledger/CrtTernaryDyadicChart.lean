import Mathlib

namespace CrtTernaryDyadicChart

/-- `3^11` and `2^p` are coprime for every `p`. -/
theorem coprime_ternary_dyadic (p : ℕ) : Nat.Coprime (3 ^ 11) (2 ^ p) := by
  apply Nat.Coprime.pow
  decide

/-- CRT chart class: there is a residue class modulo `3^11 * 2^p` with
`q = 94844` modulo `3^11` and `C = r` modulo `2^p`. -/
theorem crt_class_exists (p r : ℕ) :
    ∃ x : ℕ, x % 3 ^ 11 = 94844 ∧ x % 2 ^ p = r % 2 ^ p := by
  obtain ⟨x, hx1, hx2⟩ :=
    Nat.chineseRemainder (coprime_ternary_dyadic p) 94844 r
  refine ⟨x, ?_, ?_⟩
  · have h : x % 3 ^ 11 = 94844 % 3 ^ 11 := hx1
    norm_num at h
    exact h
  · exact hx2

/-- Uniqueness of the CRT chart class modulo `3^11 * 2^p`: two numbers
with the same ternary and dyadic residues are congruent modulo the
product. This is the density-thinning content: the chart class has
density `1 / (3^11 * 2^p)`. -/
theorem crt_class_unique (p : ℕ) {x y : ℕ}
    (hx1 : x % 3 ^ 11 = 94844) (hy1 : y % 3 ^ 11 = 94844)
    (hx2 : x % 2 ^ p = y % 2 ^ p) :
    x % (3 ^ 11 * 2 ^ p) = y % (3 ^ 11 * 2 ^ p) := by
  have h1 : x ≡ y [MOD 3 ^ 11] := by
    rw [Nat.ModEq, hx1, hy1]
  have h2 : x ≡ y [MOD 2 ^ p] := hx2
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (coprime_ternary_dyadic p)).mp ⟨h1, h2⟩

/-- Density thinning, finite form: exactly one residue in
`[0, 3^11 * 2^p)` lies in the chart class `q = 94844 (mod 3^11)`,
`C = r (mod 2^p)`, for `r < 2^p`. -/
theorem crt_class_card (p r : ℕ) (hr : r < 2 ^ p) :
    ((Finset.range (3 ^ 11 * 2 ^ p)).filter
      (fun x => x % 3 ^ 11 = 94844 ∧ x % 2 ^ p = r)).card = 1 := by
  obtain ⟨x, hx1, hx2⟩ := crt_class_exists p r
  rw [Nat.mod_eq_of_lt hr] at hx2
  set x0 := x % (3 ^ 11 * 2 ^ p) with hx0
  have hM : 0 < 3 ^ 11 * 2 ^ p := by positivity
  have hx0lt : x0 < 3 ^ 11 * 2 ^ p := Nat.mod_lt _ hM
  have hx01 : x0 % 3 ^ 11 = 94844 := by
    rw [hx0, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]
    exact hx1
  have hx02 : x0 % 2 ^ p = r := by
    rw [hx0, Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)]
    exact hx2
  rw [Finset.card_eq_one]
  refine ⟨x0, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hylt, hy1, hy2⟩
    have hcong := crt_class_unique p hy1 hx01 (by rw [hy2, hx02])
    rw [Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hx0lt] at hcong
    exact hcong
  · rintro rfl
    exact ⟨hx0lt, hx01, hx02⟩

/-- Odd slope hypothesis: an odd chart slope is coprime to every dyadic
modulus `2^p`, so it does not collapse the dyadic chart class. -/
theorem odd_slope_coprime (p s : ℕ) (hs : Odd s) :
    Nat.Coprime s (2 ^ p) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hdvd
  obtain ⟨k, hk⟩ := hs
  obtain ⟨m, hm⟩ := hdvd
  omega

end CrtTernaryDyadicChart
