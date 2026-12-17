import Mathlib

/-!
# Mod-9 exclusion of cycle-word roots `x ≡ 5, 7 (mod 9)`

Source: n-ecaec893ad (width 3) and n-3e6e25145e (all widths), by tcejvan19.
Conventions as in `StripWordNoRoot`: `N = ∑_{i<k} 3^(k-1-i) 2^(p i)`,
`D = 2^s - 3^k`, root equation `x D = N`.

If the last gap `a_k = s - p (k-1)` is `1` or `2` (true on every width-`w`
strip), then no `x ≡ 5` or `7 (mod 9)` solves `x D = N`. No strip bound on the
earlier exponents is needed. Corollary: on the width-3 strip `s = 2k - 3`,
neither `5 D = N` nor `7 D = N`. Part lean-0d8d5b973fb1.
-/

namespace CollatzConjecture.WordRootMod9

private theorem two_pow_mod_three (n : ℕ) : (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- **Mod-9 exclusion.** Last gap `1` or `2`, `x ≡ 5, 7 (mod 9)`: no root. -/
theorem no_root_mod9 (k s : ℕ) (hk : 3 ≤ k) (hs : 2 ≤ s) (p : ℕ → ℕ)
    (hlo : s ≤ p (k - 1) + 2) (hhi : p (k - 1) < s) (x : ℤ)
    (hx : x % 9 = 5 ∨ x % 9 = 7) :
    x * ((2 : ℤ) ^ s - 3 ^ k) ≠ ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
  intro hEq
  -- Split off the last two terms.
  have hsplit : ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) =
      (∑ i ∈ Finset.range (k - 2), (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i)) +
        3 * 2 ^ (p (k - 2)) + 2 ^ (p (k - 1)) := by
    conv_lhs => rw [show k = (k - 2) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show (k - 2) + 1 + 1 - 1 - (k - 2) = 1 by omega,
      show (k - 2) + 1 + 1 - 1 - ((k - 2) + 1) = 0 by omega,
      show (k - 2) + 1 = k - 1 by omega]
    have hc : ∀ i ∈ Finset.range (k - 2),
        (3 : ℤ) ^ (k - 1 + 1 - 1 - i) * 2 ^ (p i) = (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
      intro i _; rw [show k - 1 + 1 - 1 - i = k - 1 - i by omega]
    rw [Finset.sum_congr rfl hc]
    simp
  -- The head sum is divisible by 9.
  obtain ⟨M, hM⟩ : (9 : ℤ) ∣ ∑ i ∈ Finset.range (k - 2), (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨(3 : ℤ) ^ (k - 3 - i) * 2 ^ (p i), ?_⟩
    rw [show k - 1 - i = (k - 3 - i) + 2 by omega, pow_add]
    ring
  -- `3^k = 9 * 3^(k-2)` and `2^s = 4 * A`.
  set T : ℤ := (3 : ℤ) ^ (k - 2) with hT
  set A : ℤ := (2 : ℤ) ^ (s - 2) with hA
  set B : ℤ := (2 : ℤ) ^ (p (k - 2)) with hB
  have h3k : (3 : ℤ) ^ k = 9 * T := by
    rw [hT, show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
  have h2s : (2 : ℤ) ^ s = 4 * A := by
    rw [hA, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (s - 2) = s by omega]
  -- The last term is `A` or `2 A`.
  have hlast : (2 : ℤ) ^ (p (k - 1)) = A ∨ (2 : ℤ) ^ (p (k - 1)) = 2 * A := by
    rcases (show p (k - 1) = s - 2 ∨ p (k - 1) = (s - 2) + 1 by omega) with h | h
    · left; simp only [h, hA]
    · right; simp only [h, hA, pow_succ]; ring
  have hA3 := two_pow_mod_three (s - 2)
  have hB3 := two_pow_mod_three (p (k - 2))
  rw [← hA] at hA3
  rw [← hB] at hB3
  have hu : (x * A) % 9 = ((x % 9) * (A % 9)) % 9 := Int.mul_emod x A 9
  rw [hsplit, hM, h3k, h2s] at hEq
  have hEq' : 4 * (x * A) - 9 * (x * T) = 9 * M + 3 * B + 2 ^ (p (k - 1)) := by
    rw [← hEq]; ring
  rcases hlast with hl | hl <;> rw [hl] at hEq' <;> rcases hx with hx | hx <;>
    rw [hx] at hu <;> omega

/-- **Width-3 corollary** (`s = 2k - 3`, strip `2i - 3 ≤ p i`, last gap `≥ 1`):
neither `5 D = N` nor `7 D = N`. -/
theorem width3_no_root_five_seven (k : ℕ) (hk : 3 ≤ k) (p : ℕ → ℕ)
    (hstrip : 2 * (k - 1) ≤ p (k - 1) + 3) (hgap : p (k - 1) < 2 * k - 3) :
    5 * ((2 : ℤ) ^ (2 * k - 3) - 3 ^ k) ≠
        ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) ∧
      7 * ((2 : ℤ) ^ (2 * k - 3) - 3 ^ k) ≠
        ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) :=
  ⟨no_root_mod9 k (2 * k - 3) hk (by omega) p (by omega) hgap 5 (by norm_num),
    no_root_mod9 k (2 * k - 3) hk (by omega) p (by omega) hgap 7 (by norm_num)⟩

#print axioms no_root_mod9
#print axioms width3_no_root_five_seven

end CollatzConjecture.WordRootMod9
