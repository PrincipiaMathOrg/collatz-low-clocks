import Mathlib

/-!
# b0 mod 3 / g1 parity and the u1 = 841 cost barrier

Formalizes the exact arithmetic of notes n-5e0794cb13, n-2f908d4a00 and
n-d52b2135ca (thinking-n run44).  The relation `b1 = 2^g1 * b0 - 1` is
written in the subtraction-free form `b1 + 1 = 2^g1 * b0`, and the word
exponent hypothesis `1 ≤ g1` is explicit: without it the cost bounds are
false (g1 = 0 gives b1 = b0 - 1).  Census statements (g1 ≠ 6, b0 = 2 mod 3
forcing g1 = 2, K5, v2 = 5) are finite checks to d ≤ 28000 only and are
NOT claimed here; the oa-shift val list and the val1 = 100 witness enter
only as explicit finite-check hypotheses.
-/

namespace U1CostParity

private lemma four_pow_mod_three (k : ℕ) : (4 ^ k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_mod_three_of_even {g : ℕ} (h : Even g) :
    (2 ^ g) % 3 = 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : 2 ^ (k + k) = 4 ^ k := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [h1]
  exact four_pow_mod_three k

private lemma two_pow_mod_three_of_odd {g : ℕ} (h : Odd g) :
    (2 ^ g) % 3 = 2 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]
    ring
  rw [h1, Nat.mul_mod, four_pow_mod_three]

/-- If `b0 ≡ 1 (mod 3)` and `3 ∤ b1 = 2^g1 * b0 - 1`, then `g1` is odd. -/
theorem g1_odd_of_b0_mod3_one {b0 b1 g1 : ℕ}
    (hb : b1 + 1 = 2 ^ g1 * b0) (h3 : ¬ 3 ∣ b1) (h0 : b0 % 3 = 1) :
    Odd g1 := by
  rcases Nat.even_or_odd g1 with he | ho
  · exfalso
    apply h3
    have hm : (b1 + 1) % 3 = 1 := by
      rw [hb, Nat.mul_mod, two_pow_mod_three_of_even he, h0]
    omega
  · exact ho

/-- If `b0 ≡ 2 (mod 3)` and `3 ∤ b1 = 2^g1 * b0 - 1`, then `g1` is even. -/
theorem g1_even_of_b0_mod3_two {b0 b1 g1 : ℕ}
    (hb : b1 + 1 = 2 ^ g1 * b0) (h3 : ¬ 3 ∣ b1) (h0 : b0 % 3 = 2) :
    Even g1 := by
  rcases Nat.even_or_odd g1 with he | ho
  · exact he
  · exfalso
    apply h3
    have hm : (b1 + 1) % 3 = 1 := by
      rw [hb, Nat.mul_mod, two_pow_mod_three_of_odd ho, h0]
    omega

/-- For `841 * 2^t = 1 + 3 * b0` with `b0` odd, `t` is even and `t ≥ 2`
(`t = 0` would give `b0 = 280`, even). -/
theorem u841_t_even_ge_two {b0 t : ℕ}
    (hval : 841 * 2 ^ t = 1 + 3 * b0) (hb0 : Odd b0) :
    Even t ∧ 2 ≤ t := by
  have ht : Even t := by
    rcases Nat.even_or_odd t with he | ho
    · exact he
    · exfalso
      have hm : (841 * 2 ^ t) % 3 = 1 := by
        rw [hval]
        omega
      rw [Nat.mul_mod, two_pow_mod_three_of_odd ho] at hm
      norm_num at hm
  refine ⟨ht, ?_⟩
  rcases ht with ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := hb0
  by_cases hk : k = 0
  · subst hk
    simp at hval
    omega
  · omega

/-- The `t = 2` case: `b0 = 1121 ≡ 2 (mod 3)`, so `g1` is even; with the
explicit word hypothesis `1 ≤ g1` this gives `b1 ≥ 4483`, with equality
iff `g1 = 2`. -/
theorem u841_t_two {b0 b1 g1 : ℕ}
    (hval : 841 * 2 ^ 2 = 1 + 3 * b0)
    (hb : b1 + 1 = 2 ^ g1 * b0) (h3 : ¬ 3 ∣ b1) (hg : 1 ≤ g1) :
    b0 = 1121 ∧ Even g1 ∧ 4483 ≤ b1 ∧ (b1 = 4483 ↔ g1 = 2) := by
  have hb0 : b0 = 1121 := by norm_num at hval; omega
  subst hb0
  have he : Even g1 := g1_even_of_b0_mod3_two hb h3 (by norm_num)
  obtain ⟨k, hk⟩ := he
  have he' : Even g1 := ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have hpow : 4 ≤ 2 ^ g1 := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ g1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨rfl, he', by nlinarith [hb, hpow], ?_⟩
  constructor
  · intro hEq
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hpow16 : 16 ≤ 2 ^ g1 := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ g1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [hb, hpow16, hEq]
  · intro hEq
    subst hEq
    norm_num at hb
    omega

/-- The `t ≥ 4` case: `b0 ≥ 4485`, and with `1 ≤ g1`, `b1 ≥ 8969`. -/
theorem u841_t_ge_four {b0 b1 g1 t : ℕ}
    (hval : 841 * 2 ^ t = 1 + 3 * b0) (ht : 4 ≤ t)
    (hb : b1 + 1 = 2 ^ g1 * b0) (hg : 1 ≤ g1) :
    4485 ≤ b0 ∧ 8969 ≤ b1 := by
  have hpow : 16 ≤ 2 ^ t := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hb0 : 4485 ≤ b0 := by nlinarith [hval, hpow]
  have hgpow : 2 ≤ 2 ^ g1 := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ g1 := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨hb0, by nlinarith [hb, hb0, hgpow]⟩

/-- Combined `u1 = 841` cost barrier: any occurrence has `b1 ≥ 4483`. -/
theorem u841_cost {b0 b1 g1 t : ℕ}
    (hval : 841 * 2 ^ t = 1 + 3 * b0) (hb0 : Odd b0)
    (hb : b1 + 1 = 2 ^ g1 * b0) (h3 : ¬ 3 ∣ b1) (hg : 1 ≤ g1) :
    4483 ≤ b1 := by
  obtain ⟨ht_even, ht2⟩ := u841_t_even_ge_two hval hb0
  by_cases ht : t = 2
  · subst ht
    exact (u841_t_two hval hb h3 hg).2.2.1
  · have ht4 : 4 ≤ t := by
      obtain ⟨k, rfl⟩ := ht_even
      omega
    exact le_trans (by norm_num) (u841_t_ge_four hval ht4 hb hg).2

/-- The Syracuse odd chain for `u1 = 25` (n-d52b2135ca):
`25, 19, 29, 11, 17, 13, 5, 1`, as exact affine identities. -/
theorem u25_syracuse_chain :
    3 * 25 + 1 = 4 * 19 ∧ 3 * 19 + 1 = 2 * 29 ∧ 3 * 29 + 1 = 8 * 11 ∧
    3 * 11 + 1 = 2 * 17 ∧ 3 * 17 + 1 = 4 * 13 ∧ 3 * 13 + 1 = 8 * 5 ∧
    3 * 5 + 1 = 16 * 1 := by
  norm_num

/-- Consumer for the explicit finite-check hypotheses of n-d52b2135ca:
the oa-shift val list `val2..val9 = 76,58,88,34,52,40,16,4` and the
`val1 = 100`, word `(1,1,2,1,1,1)` witness are hypotheses, not proved
here; the witness arithmetic `b0 = 33`, `g1 = 1` gives `b1 = 65`. -/
theorem u25_witness_consumer {vals : List ℕ} {b0 b1 g1 : ℕ}
    (hvals : vals = [76, 58, 88, 34, 52, 40, 16, 4])
    (hb0 : b0 = 33) (hg1 : g1 = 1) (hb : b1 + 1 = 2 ^ g1 * b0) :
    vals.length = 8 ∧ vals.head? = some 76 ∧ b1 = 65 := by
  subst hvals; subst hb0; subst hg1
  norm_num at hb ⊢
  omega

end U1CostParity
