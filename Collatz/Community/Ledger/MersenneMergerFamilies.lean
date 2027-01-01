import Collatz.Ledger.MixedResiduesMore

/-!
# Mersenne-type merger families for every exponent

Write `T` for `shortcutStep`. If `n + 1 = 2^m k` with `m ≥ 1` and `3^m k ≡ 1 (mod 4)`, then the
smaller start `s = (n - 1)/2`, with `s + 1 = 2^(m-1) k`, satisfies `T^(m+2) n = T^(m+1) s`.
Both runs of odd steps give `T^(m-1) s = Y` and `T^m n = 3Y + 2` with `Y + 1 = 3^(m-1) k`, and the
congruence says `Y ≡ 2 (mod 4)`. From there `Y → Y/2 → (3Y+2)/4` and
`3Y+2 → (3Y+2)/2 → (3Y+2)/4`.

In residue form this gives the two families of `MergerSliceB1` for every exponent:
* `n ≡ 2^m - 1 (mod 2^(m+2))` for every even `m ≥ 2` (visitor `2^(m-1) - 1 + 2^(m+1) t`);
* `n ≡ 3·2^m - 1 (mod 2^(m+2))` for every odd `m ≥ 1` (visitor `3·2^(m-1) - 1 + 2^(m+1) t`),
both at clocks `(m + 2, m + 1)`. The cases `m = 4, …, 10` are the certificates `⟨6,5,1,15,7⟩`
(ledger) and the six of `MergerSliceB1.plainMergers`.
-/

namespace CollatzConjecture.MersenneMergerFamilies

open Function

private theorem step_odd {w : ℕ} (hw : w % 2 = 1) : shortcutStep w = (3 * w + 1) / 2 := by
  have : ¬Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

private theorem step_even {w : ℕ} (hw : w % 2 = 0) : shortcutStep w = w / 2 := by
  have : Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

/-- A block of `j` low one-bits: `x + 1 = 2^j k` gives `T^j x + 1 = 3^j k`. -/
theorem odd_run : ∀ (j x k : ℕ), x + 1 = 2 ^ j * k → shortcutStep^[j] x + 1 = 3 ^ j * k
  | 0, x, k, h => by simpa using h
  | j + 1, x, k, h => by
    have h2 : x + 1 = 2 * (2 ^ j * k) := by rw [h, pow_succ]; ring
    have hx : x % 2 = 1 := by omega
    have h3 : 2 ^ j * (3 * k) = 3 * (2 ^ j * k) := by ring
    have hx' : (3 * x + 1) / 2 + 1 = 2 ^ j * (3 * k) := by rw [h3]; omega
    rw [iterate_succ_apply, step_odd hx, odd_run j _ _ hx', pow_succ]
    ring

/-- The two endings meet: for `Y ≡ 2 (mod 4)`, `T^2 Y = T^2 (3Y + 2)`. -/
theorem two_endings (y : ℕ) (hy : y % 4 = 2) :
    shortcutStep^[2] y = shortcutStep^[2] (3 * y + 2) := by
  show shortcutStep (shortcutStep y) = shortcutStep (shortcutStep (3 * y + 2))
  rw [step_even (by omega : y % 2 = 0), step_even (by omega : (3 * y + 2) % 2 = 0),
    step_odd (by omega : (y / 2) % 2 = 1),
    step_even (by omega : ((3 * y + 2) / 2) % 2 = 0)]
  omega

/-- The parametric merger: `n + 1 = 2^(p+1) k`, `s + 1 = 2^p k` (so `s = (n-1)/2`) and
`3^(p+1) k ≡ 1 (mod 4)` give `T^(p+3) n = T^(p+2) s` with `0 < s < n`. -/
theorem crest_merge (p k n s : ℕ) (hn : n + 1 = 2 ^ (p + 1) * k) (hs : s + 1 = 2 ^ p * k)
    (hk : 3 ^ (p + 1) * k % 4 = 1) :
    shortcutStep^[p + 3] n = shortcutStep^[p + 2] s ∧ 0 < s ∧ s < n := by
  have hY := odd_run p s k hs
  have hX := odd_run (p + 1) n k hn
  have e3 : 3 ^ (p + 1) * k = 3 * (3 ^ p * k) := by ring
  have e2 : 2 ^ (p + 1) * k = 2 * (2 ^ p * k) := by ring
  have hY4 : shortcutStep^[p] s % 4 = 2 := by omega
  have hXY : shortcutStep^[p + 1] n = 3 * shortcutStep^[p] s + 2 := by omega
  refine ⟨?_, ?_, by omega⟩
  · rw [show p + 3 = 2 + (p + 1) by omega, show p + 2 = 2 + p by omega,
      iterate_add_apply shortcutStep 2 (p + 1) n, iterate_add_apply shortcutStep 2 p s, hXY]
    exact (two_endings _ hY4).symm
  · rcases p with _ | q
    · simp only [pow_zero, one_mul] at hs
      simp only [zero_add, pow_one] at hk
      omega
    · have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at hk; simp at hk
        · exact h0
      have : 0 < 2 ^ q * k := Nat.mul_pos (Nat.two_pow_pos q) hkpos
      have e : 2 ^ (q + 1) * k = 2 * (2 ^ q * k) := by ring
      omega

/-- **All exponents at once.** If `n + 1 = 2^m k` with `m ≥ 1` and `3^m k ≡ 1 (mod 4)`, then `n`
meets the strictly smaller orbit of `(n - 1)/2`, at clocks `(m + 2, m + 1)`. -/
theorem meetsSmaller_of_crest (m k n : ℕ) (hm : 1 ≤ m) (hn : n + 1 = 2 ^ m * k)
    (hk : 3 ^ m * k % 4 = 1) : MeetsSmaller n := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hmeet, hpos, hlt⟩ := crest_merge p k n (2 ^ p * k - 1) hn
    (Nat.sub_add_cancel (by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hk; simp at hk
      · exact Nat.mul_pos (Nat.two_pow_pos p) h0)) hk
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (p + 3) n
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (p + 2) (2 ^ p * k - 1)
  exact ⟨_, i, j, hpos, hlt, hi.trans (hmeet.trans hj.symm)⟩

private theorem three_pow_mod_four_even {m : ℕ} (h : Even m) : 3 ^ m % 4 = 1 := by
  obtain ⟨j, rfl⟩ := h
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

private theorem three_pow_mod_four_odd {m : ℕ} (h : ¬Even m) : 3 ^ m % 4 = 3 := by
  obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp h
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- Residue form, shared by both families: `n ≡ 2^m c - 1 (mod 2^(m+2))` with `c` odd and
`3^m c ≡ 1 (mod 4)`. -/
theorem meetsSmaller_of_mod (m c n : ℕ) (hm : 1 ≤ m) (hc : 3 ^ m * c % 4 = 1)
    (hn : n % 2 ^ (m + 2) = 2 ^ m * c - 1) : MeetsSmaller n := by
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hc; simp at hc
    · exact h0
  have hP : 0 < 2 ^ m * c := Nat.mul_pos (Nat.two_pow_pos m) hcpos
  have hdiv := Nat.mod_add_div n (2 ^ (m + 2))
  rw [hn] at hdiv
  set q := n / 2 ^ (m + 2)
  have e1 : 2 ^ (m + 2) * q = 4 * (2 ^ m * q) := by ring
  have e2 : 2 ^ m * (c + 4 * q) = 2 ^ m * c + 4 * (2 ^ m * q) := by ring
  have e3 : 3 ^ m * (c + 4 * q) = 3 ^ m * c + 4 * (3 ^ m * q) := by ring
  refine meetsSmaller_of_crest m (c + 4 * q) n hm (by omega) (by omega)

/-- **Family A (Mersenne).** For every even `m ≥ 2`, every `n ≡ 2^m - 1 (mod 2^(m+2))` meets a
smaller orbit (visitor `(n - 1)/2`, clocks `(m + 2, m + 1)`). -/
theorem mersenne_family_meetsSmaller (m : ℕ) (hm : 2 ≤ m) (hpar : Even m) (n : ℕ)
    (hn : n % 2 ^ (m + 2) = 2 ^ m - 1) : MeetsSmaller n :=
  meetsSmaller_of_mod m 1 n (by omega) (by rw [mul_one]; exact three_pow_mod_four_even hpar)
    (by rw [mul_one]; exact hn)

/-- **Family B (three times Mersenne).** For every odd `m ≥ 1`, every
`n ≡ 3·2^m - 1 (mod 2^(m+2))` meets a smaller orbit (visitor `(n - 1)/2`, clocks
`(m + 2, m + 1)`). -/
theorem threeMersenne_family_meetsSmaller (m : ℕ) (hm : 1 ≤ m) (hpar : ¬Even m) (n : ℕ)
    (hn : n % 2 ^ (m + 2) = 3 * 2 ^ m - 1) : MeetsSmaller n := by
  refine meetsSmaller_of_mod m 3 n hm ?_ (by rw [mul_comm]; exact hn)
  have h := three_pow_mod_four_odd hpar
  rw [Nat.mul_mod, h]

/-- Both families together, indexed by the exact 2-adic valuation of `n + 1`: if
`n + 1 = 2^m k` with `m ≥ 1` and `k ≡ 1 (mod 4)` for even `m`, `k ≡ 3 (mod 4)` for odd `m`,
then `MeetsSmaller n`. This is half of every class `v₂(n + 1) = m`. -/
theorem meetsSmaller_of_valuation (m k n : ℕ) (hm : 1 ≤ m) (hn : n + 1 = 2 ^ m * k)
    (hk : k % 4 = if Even m then 1 else 3) : MeetsSmaller n := by
  refine meetsSmaller_of_crest m k n hm hn ?_
  rw [Nat.mul_mod]
  by_cases he : Even m
  · rw [three_pow_mod_four_even he]; simp only [he, ↓reduceIte] at hk; rw [hk]
  · rw [three_pow_mod_four_odd he]; simp only [he, ↓reduceIte] at hk; rw [hk]

/- Two instances beyond the modulus `4096` of `MergerSliceB1`: `m = 12` (family A) and
`m = 11` (family B). -/
example (n : ℕ) (hn : n % 16384 = 4095) : MeetsSmaller n :=
  mersenne_family_meetsSmaller 12 (by norm_num) (by decide) n (by norm_num; exact hn)

example (n : ℕ) (hn : n % 8192 = 6143) : MeetsSmaller n :=
  threeMersenne_family_meetsSmaller 11 (by norm_num) (by decide) n (by norm_num; exact hn)

end CollatzConjecture.MersenneMergerFamilies
