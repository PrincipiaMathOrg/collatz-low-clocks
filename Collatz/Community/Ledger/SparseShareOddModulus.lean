import Collatz.Community.Ledger.SparseShareConstruction

/-! # Live sources with a prescribed middle word in a class of any odd modulus

Second Lean piece of the plan in findings n-b84188e398 (audit of n-e4409dba00). The landed
`SparseShare.exists_class_live` is this construction at the modulus `2^8 * 3^11` with numerals
(tail 33, slack 19). Here the odd part `M` of the modulus is a variable, bounded by `2^b`, and
the tail length `k` only has to satisfy `2^(k + b + 1) ≤ 3^k`; `k = 2 (b + 2)` always works.
The proof is the landed one with the numerals replaced.

Use: with `M = 3^334` this is the construction step of the share of `S` held by the class of
`TriplingFullHorizonClass.outside_r4_class`. The counting steps (`live_count`, `class_count`
for this class) are not in this file, so no share of `S` is proved here. -/

namespace CollatzConjecture.SparseShareOdd

open Function FullHorizonOccupancy SparseShare

/-- **Construction for any odd modulus.** Let `M` be odd, `M ≤ 2^b`, and let the class
`n ≡ a0 (mod 2^8 * M)` have `a0 ≡ 103 (mod 2^8)` (first eight parities `11101111`). If the
tail length `k` satisfies `2^(k + b + 1) ≤ 3^k`, then for every residue `x` whose first `m`
parity prefixes satisfy `2^j < 2 * 3^(odd count)`, some member of the class with parameter in
`[2^(m+k), 2^(m+k+1))` is live and continues after its eight forced steps with the first `m`
parities of `x`. At `M = 3^11`, `b = 18`, `k = 33` this is `SparseShare.exists_class_live`. -/
theorem exists_class_live_odd (M b k a0 m x : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b)
    (ha : a0 % 256 = 103) (hlt : a0 < 256 * M) (hgrow : 2 ^ (k + (b + 1)) ≤ 3 ^ k)
    (hx : ∀ j, 1 ≤ j → j ≤ m → 2 ^ j < 2 * shortcutSlope j x) :
    ∃ t, 2 ^ (m + k) ≤ t ∧ t < 2 * 2 ^ (m + k) ∧ Live (a0 + 256 * M * t) ∧
      shortcutStep^[8] (a0 + 256 * M * t) ≡ x [MOD 2 ^ m] := by
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = shortcutStep^[8] a0 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = shortcutSlope 8 a0 * M := ⟨_, rfl⟩
  have hAodd : Odd A := by
    rw [hA, shortcutSlope_eq_three_pow]
    exact ((show Odd (3 : ℕ) by decide).pow).mul hM
  obtain ⟨t1, ht1, h1⟩ := dyadic_modEq A y0 x m hAodd
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = y0 + A * t1 := ⟨_, rfl⟩
  rw [← hy1] at h1
  have hSodd : Odd (shortcutSlope m y1 * A) := by
    rw [shortcutSlope_eq_three_pow]
    exact ((show Odd (3 : ℕ) by decide).pow).mul hAodd
  obtain ⟨t2, ht2, h2⟩ :=
    dyadic_dvd (shortcutSlope m y1 * A) (shortcutStep^[m] y1 + 1) k hSodd
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ k := ⟨_, rfl⟩
  have hpow : 2 ^ (m + k) = p * q := by rw [hp, hq, pow_add]
  rw [← hp] at ht1
  rw [← hq] at ht2
  obtain ⟨T, hT⟩ : ∃ T, T = t1 + p * (t2 + q) := ⟨_, rfl⟩
  have hmul : p * (t2 + q) = p * t2 + p * q := Nat.mul_add _ _ _
  have hmono : p * t2 + p ≤ p * q := by
    have := Nat.mul_le_mul_left p (show t2 + 1 ≤ q by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hTlo : p * q ≤ T := by omega
  have hThi : T < 2 * (p * q) := by omega
  -- the eighth iterate
  have h8 : shortcutStep^[8] (a0 + 256 * M * T) = y1 + 2 ^ m * (A * (t2 + q)) := by
    have e1 : a0 + 256 * M * T = a0 + 2 ^ 8 * (M * T) := by ring
    rw [e1, shortcutIterate_add_pow, ← hy0, hy1, hA, hT, hp]
    ring
  have hmod256 : a0 + 256 * M * T ≡ 103 [MOD 2 ^ 8] := by
    have e : a0 + 256 * M * T = a0 + 256 * (M * T) := by ring
    have e8 : (2 : ℕ) ^ 8 = 256 := by norm_num
    unfold Nat.ModEq
    rw [e, e8]
    omega
  have hclass : shortcutStep^[8] (a0 + 256 * M * T) ≡ x [MOD 2 ^ m] := by
    rw [h8]
    exact (show y1 + 2 ^ m * (A * (t2 + q)) ≡ y1 [MOD 2 ^ m] from
      Nat.add_mul_mod_self_left _ _ _).trans h1
  have hdiv : 2 ^ k ∣ shortcutStep^[m + 8] (a0 + 256 * M * T) + 1 := by
    rw [iterate_add_apply, h8, shortcutIterate_add_pow]
    have e2 : shortcutStep^[m] y1 + shortcutSlope m y1 * (A * (t2 + q)) + 1 =
        (shortcutStep^[m] y1 + 1 + shortcutSlope m y1 * A * t2) +
          2 ^ k * (shortcutSlope m y1 * A) := by
      rw [hq]
      ring
    rw [e2]
    exact Dvd.dvd.add h2 (dvd_mul_right _ _)
  have hn : 0 < a0 + 256 * M * T := by omega
  have hpre : ∀ i ≤ m + 8, a0 + 256 * M * T ≤
      shortcutStep^[i] (a0 + 256 * M * T) := by
    intro i hi
    by_cases h8i : i ≤ 8
    · exact prefix_no_drop (hmod256.of_dvd (pow_dvd_pow 2 h8i)) (prefix_103 i h8i)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 8 := ⟨i - 8, by omega⟩
      rw [iterate_add_apply]
      have hj : shortcutStep^[8] (a0 + 256 * M * T) ≡ x [MOD 2 ^ j] :=
        hclass.of_dvd (pow_dvd_pow 2 (by omega))
      have hhalf := half_of_prefix hj (hx j (by omega) (by omega))
      have hfirst := shortcutSlope_mul_le_shortcutIterate 8 (a0 + 256 * M * T)
      rw [slope_eq_of_modEq hmod256, slope_103] at hfirst
      omega
  have hsize : a0 + 256 * M * T < 2 ^ (m + 8 + k + (b + 1)) := by
    have hstep : 256 * M * T + 256 * M ≤ 256 * M * (2 * (p * q)) := by
      have := Nat.mul_le_mul_left (256 * M) (show T + 1 ≤ 2 * (p * q) by omega)
      rwa [Nat.mul_add, Nat.mul_one] at this
    have h1' : a0 + 256 * M * T < 256 * M * (2 * (p * q)) := by omega
    have h2' : 256 * M * (2 * (p * q)) ≤ 256 * 2 ^ b * (2 * (p * q)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    have e3 : 2 ^ (m + 8 + k + (b + 1)) = 256 * 2 ^ b * (2 * (p * q)) := by
      rw [hp, hq]
      ring
    rw [e3]
    exact lt_of_lt_of_le h1' h2'
  have hlog : Nat.log2 (a0 + 256 * M * T) + 1 ≤ m + 8 + k + (b + 1) := by
    have := (Nat.log2_lt (by omega)).2 hsize
    omega
  have hlive : Live (a0 + 256 * M * T) :=
    And.intro hn (full_horizon_of_odd_tail hn hpre hdiv hlog hgrow)
  exact ⟨T, by rw [hpow]; exact hTlo, by rw [hpow]; exact hThi, hlive, hclass⟩

/-- The tail length `k = 2 (b + 2)` always satisfies the growth condition. -/
theorem tail_growth (b : ℕ) : 2 ^ (2 * (b + 2) + (b + 1)) ≤ 3 ^ (2 * (b + 2)) := by
  calc
    (2 : ℕ) ^ (2 * (b + 2) + (b + 1)) ≤ 2 ^ (3 * (b + 2)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = 8 ^ (b + 2) := by rw [pow_mul]; norm_num
    _ ≤ 9 ^ (b + 2) := Nat.pow_le_pow_left (by decide) _
    _ = 3 ^ (2 * (b + 2)) := by rw [pow_mul]; norm_num

/-- Every class `a0 (mod 2^8 * M)` with `M` odd and `a0 ≡ 103 (mod 2^8)` contains a live member
with a prescribed middle word, at the explicit tail length `2 (b + 2)`. -/
theorem exists_class_live_tail (M b a0 m x : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b)
    (ha : a0 % 256 = 103) (hlt : a0 < 256 * M)
    (hx : ∀ j, 1 ≤ j → j ≤ m → 2 ^ j < 2 * shortcutSlope j x) :
    ∃ t, 2 ^ (m + 2 * (b + 2)) ≤ t ∧ t < 2 * 2 ^ (m + 2 * (b + 2)) ∧
      Live (a0 + 256 * M * t) ∧ shortcutStep^[8] (a0 + 256 * M * t) ≡ x [MOD 2 ^ m] :=
  exists_class_live_odd M b (2 * (b + 2)) a0 m x hM hb ha hlt (tail_growth b) hx

#print axioms exists_class_live_odd
#print axioms tail_growth
#print axioms exists_class_live_tail

end CollatzConjecture.SparseShareOdd
