import Mathlib

namespace CollatzConjecture.StageAffineUMap

/-- Iterating `D x = 2x - 1` gives `D^[d] x = 2^d x - (2^d - 1)` over ℚ. -/
theorem d_iterate (d : ℕ) (x : ℚ) :
    (fun y : ℚ => 2 * y - 1)^[d] x = 2 ^ d * x - (2 ^ d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      rw [pow_succ]
      ring

/-- Iterating `O x = 2x / 3` on `3^(n+s) * u` gives `2^n * 3^s * u`. -/
theorem o_iterate (n s : ℕ) (u : ℚ) :
    (fun y : ℚ => 2 * y / 3)^[n] (3 ^ (n + s) * u) = 2 ^ n * 3 ^ s * u := by
  have key : ∀ (k : ℕ) (x : ℚ), (fun y : ℚ => 2 * y / 3)^[k] x = (2 / 3) ^ k * x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, pow_succ]
        ring
  rw [key, div_pow, pow_add]
  field_simp

/-- Stage formula: `O^(r-s)` then `D^d` on `3^r * u` lands at
`3^s * (2^(r+d-s) * u - (2^d - 1) / 3^s)` over ℚ, for `s ≤ r`. -/
theorem stage_formula (r s d : ℕ) (hsr : s ≤ r) (u : ℚ) :
    (fun y : ℚ => 2 * y - 1)^[d]
        ((fun y : ℚ => 2 * y / 3)^[r - s] (3 ^ r * u))
      = 3 ^ s * (2 ^ (r + d - s) * u - (2 ^ d - 1) / 3 ^ s) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + s := ⟨r - s, by omega⟩
  have h1 : n + s - s = n := by omega
  have h2 : n + s + d - s = n + d := by omega
  rw [h1, h2, o_iterate, d_iterate]
  have h3 : (3 : ℚ) ^ s ≠ 0 := by positivity
  field_simp
  rw [pow_add]
  ring

/-- Mod-3 fact: if `3 ∤ u` then `2^r * u ≡ 1` or `2 (mod 3)`. -/
theorem two_pow_mul_mod_three (r u : ℕ) (hu : ¬ 3 ∣ u) :
    (2 ^ r * u) % 3 = 1 ∨ (2 ^ r * u) % 3 = 2 := by
  have h1 : (2 ^ r * u) % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 ^ r * u := Nat.dvd_of_mod_eq_zero h
    have hcop : Nat.Coprime 3 (2 ^ r) := Nat.Coprime.pow_right r (by decide)
    exact hu (hcop.dvd_of_dvd_mul_left hdvd)
  omega

/-- q = 0 classification, options (0,1), (0,3), (1,2): here
`A * u - b = 2^(r+1) * u - 1` or `2^(r+3) * u - 7`, and in both cases
`3 ∤ A * u - b` iff `2^r * u ≡ 1 (mod 3)`, given `3 ∤ u`. -/
theorem q0_classification_a (r u : ℕ) (hu : ¬ 3 ∣ u) :
    (¬ 3 ∣ 2 ^ (r + 1) * u - 1) ↔ (2 ^ r * u) % 3 = 1 := by
  have hmod : (2 ^ (r + 1) * u) % 3 = (2 * (2 ^ r * u)) % 3 := by
    rw [pow_succ]
    ring_nf
  rcases two_pow_mul_mod_three r u hu with h | h
  · constructor
    · intro _
      exact h
    · intro _
      intro hdvd
      have hle : 1 ≤ 2 ^ (r + 1) * u := by
        rcases Nat.eq_zero_or_pos u with hu0 | hu0
        · simp [hu0] at hu
        · exact Nat.mul_pos (by positivity) hu0
      obtain ⟨t, ht⟩ := hdvd
      have : (2 ^ (r + 1) * u) % 3 = 2 := by
        rw [hmod, Nat.mul_mod, h]
      omega
  · constructor
    · intro hnd
      exfalso
      apply hnd
      have hle : 1 ≤ 2 ^ (r + 1) * u := by
        rcases Nat.eq_zero_or_pos u with hu0 | hu0
        · simp [hu0] at hu
        · exact Nat.mul_pos (by positivity) hu0
      have h2 : (2 ^ (r + 1) * u) % 3 = 1 := by
        rw [hmod, Nat.mul_mod, h]
      omega
    · intro h1
      omega

/-- q = 0 classification, option (1,4): `A * u - b = 2^(r+3) * u - 5`, and
`3 ∤ A * u - b` iff `2^r * u ≡ 2 (mod 3)`, given `3 ∤ u`. -/
theorem q0_classification_b (r u : ℕ) (hu : ¬ 3 ∣ u) :
    (¬ 3 ∣ 2 ^ (r + 3) * u - 5) ↔ (2 ^ r * u) % 3 = 2 := by
  have hmod : (2 ^ (r + 3) * u) % 3 = (2 * (2 ^ r * u)) % 3 := by
    have : 2 ^ (r + 3) * u = 8 * (2 ^ r * u) := by
      rw [pow_add]
      ring
    rw [this, Nat.mul_mod]
    norm_num
  have hpos : 5 ≤ 2 ^ (r + 3) * u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · simp [hu0] at hu
    · have : 8 ≤ 2 ^ (r + 3) := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (5 : ℕ) ≤ 8 * 1 := by norm_num
      _ ≤ 2 ^ (r + 3) * u := Nat.mul_le_mul this hu0
  rcases two_pow_mul_mod_three r u hu with h | h
  · constructor
    · intro hnd
      exfalso
      apply hnd
      have h2 : (2 ^ (r + 3) * u) % 3 = 2 := by
        rw [hmod, Nat.mul_mod, h]
      omega
    · intro h2
      omega
  · constructor
    · intro _
      exact h
    · intro _
      intro hdvd
      obtain ⟨t, ht⟩ := hdvd
      have h2 : (2 ^ (r + 3) * u) % 3 = 1 := by
        rw [hmod, Nat.mul_mod, h]
      omega

/-- Alternating r = 1 map: option (1,2) then option (1,4) sends
`3 * u` (with `u ≡ 2 (mod 3)`) to `3 * (64 * u - 21)`, and
`3 ∤ 64 * u - 21`, so the final 3-adic depth is exactly 1. -/
theorem alternating_r1 (u : ℕ) (hu : u % 3 = 2) (hu0 : 1 ≤ u) :
    3 * (16 * (4 * u - 1) - 5) = 3 * (64 * u - 21) ∧ ¬ 3 ∣ 64 * u - 21 := by
  constructor
  · have h1 : 4 * u - 1 ≥ 3 := by omega
    have h2 : 16 * (4 * u - 1) - 5 = 64 * u - 21 := by omega
    rw [h2]
  · intro hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hmod : (64 * u) % 3 = 2 := by
      rw [Nat.mul_mod, hu]
    omega

/-- q = 0 classification, option (0,3): `A * u - b = 2^(r+3) * u - 7`, and
`3 ∤ A * u - b` iff `2^r * u ≡ 1 (mod 3)`, given `3 ∤ u`. -/
theorem q0_classification_c (r u : ℕ) (hu : ¬ 3 ∣ u) :
    (¬ 3 ∣ 2 ^ (r + 3) * u - 7) ↔ (2 ^ r * u) % 3 = 1 := by
  have hmod : (2 ^ (r + 3) * u) % 3 = (2 * (2 ^ r * u)) % 3 := by
    have h8 : 2 ^ (r + 3) * u = 8 * (2 ^ r * u) := by
      rw [pow_add]
      ring
    rw [h8, Nat.mul_mod]
    norm_num
  have hpos : 7 ≤ 2 ^ (r + 3) * u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · simp [hu0] at hu
    · have h8 : 8 ≤ 2 ^ (r + 3) := by
        calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (r + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (7 : ℕ) ≤ 8 * 1 := by norm_num
      _ ≤ 2 ^ (r + 3) * u := Nat.mul_le_mul h8 hu0
  rcases two_pow_mul_mod_three r u hu with h | h
  · constructor
    · intro _
      exact h
    · intro _
      intro hdvd
      obtain ⟨t, ht⟩ := hdvd
      have h2 : (2 ^ (r + 3) * u) % 3 = 2 := by
        rw [hmod, Nat.mul_mod, h]
      omega
  · constructor
    · intro hnd
      exfalso
      apply hnd
      have h2 : (2 ^ (r + 3) * u) % 3 = 1 := by
        rw [hmod, Nat.mul_mod, h]
      omega
    · intro h1
      omega

/-- 3-adic decomposition: any nonzero `m` is `3 ^ q * u'` for some
`q` with `3 ∤ u'`. Applied to `m = A * u - b` this gives item (2)
with `q = r' - s` and `u' = e' / 3 ^ r'`. -/
theorem padic_decomp (m : ℕ) (hm : m ≠ 0) :
    ∃ q u' : ℕ, m = 3 ^ q * u' ∧ ¬ 3 ∣ u' := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hm' : m' ≠ 0 := by
        intro h
        simp [h] at hm
      have hlt : m' < 3 * m' := by omega
      obtain ⟨q, u', hu', hnd⟩ := ih m' hlt hm'
      exact ⟨q + 1, u', by rw [hu', pow_succ]; ring, hnd⟩
    · exact ⟨0, m, by simp, h3⟩

end CollatzConjecture.StageAffineUMap
