import Mathlib

namespace GapParity

/-- Parity core of the gap-parity lemma: `2^q ≡ 1 [MOD 3]` forces `q` even,
since `2 ≡ -1 (mod 3)`. The suffix-decomposition step that produces the
congruence `2^q_last ≡ 1 [MOD 3]` (resp. `2^gap_b`) from the word-pair
equation is a caller hypothesis here; no word/Step/S identification is
claimed. -/
theorem even_of_two_pow_modEq_one {q : ℕ}
    (h : 2 ^ q ≡ 1 [MOD 3]) : Even q := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  have h4 : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
    have h41 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    calc (4 : ℕ) ^ k ≡ 1 ^ k [MOD 3] := h41.pow k
      _ = 1 := one_pow k
  have h2q : 2 ^ q ≡ 2 [MOD 3] := by
    have hdecomp : 2 ^ q = 2 * 4 ^ k := by
      rw [hk, pow_succ, pow_mul]
      ring
    rw [hdecomp]
    calc 2 * 4 ^ k ≡ 2 * 1 [MOD 3] := Nat.ModEq.mul_left 2 h4
      _ = 2 := by norm_num
  have h21 : (2 : ℕ) ≡ 1 [MOD 3] := h2q.symm.trans h
  exact absurd h21 (by decide)

/-- Converse: even exponent gives `2^q ≡ 1 [MOD 3]`. -/
theorem two_pow_modEq_one_of_even {q : ℕ} (hq : Even q) :
    2 ^ q ≡ 1 [MOD 3] := by
  obtain ⟨k, hk⟩ := hq
  have h4 : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
    have h41 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    calc (4 : ℕ) ^ k ≡ 1 ^ k [MOD 3] := h41.pow k
      _ = 1 := one_pow k
  have hdecomp : 2 ^ q = 4 ^ k := by
    rw [hk, pow_add, ← mul_pow]
    norm_num
  rw [hdecomp]
  exact h4

/-- A positive gap with `2^gap ≡ 1 [MOD 3]` is even and at least `2`. -/
theorem gap_even_ge_two {g : ℕ} (hg : 0 < g)
    (h : 2 ^ g ≡ 1 [MOD 3]) : Even g ∧ 2 ≤ g := by
  have hev : Even g := even_of_two_pow_modEq_one h
  obtain ⟨k, hk⟩ := hev
  exact ⟨⟨k, hk⟩, by omega⟩

/-- Swap0 case (`a_last = 0`, `b_last = 1`): given the caller-supplied
suffix-decomposition congruence `2^q_last ≡ 1 [MOD 3]` and positivity of
`q_last` (last odd position of `a` is before `L - 1`), `q_last` is even
and `≥ 2`. -/
theorem swap0_q_last_even_ge_two {qLast : ℕ} (hq : 0 < qLast)
    (hmod : 2 ^ qLast ≡ 1 [MOD 3]) : Even qLast ∧ 2 ≤ qLast :=
  gap_even_ge_two hq hmod

/-- Swap1 case (`a_last = 1`, `b_last = 0`): given the caller-supplied
suffix-decomposition congruence `2^gap_b ≡ 1 [MOD 3]` and positivity of
`gap_b`, `gap_b` is even and `≥ 2`. -/
theorem swap1_gap_b_even_ge_two {gapB : ℕ} (hg : 0 < gapB)
    (hmod : 2 ^ gapB ≡ 1 [MOD 3]) : Even gapB ∧ 2 ≤ gapB :=
  gap_even_ge_two hg hmod

end GapParity
