import Mathlib

namespace CollatzConjecture.TwoAdicType

/-- `9 ^ k ≡ 1 [MOD 8]` as integers, in `%` form. -/
theorem nine_pow_mod_eight (k : ℕ) : (9 : ℤ) ^ k % 8 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih]
    norm_num

/-- Parity of the exponent determines `3 ^ n % 8`: `1` for even `n`,
`3` for odd `n`. -/
theorem three_pow_mod_eight_even {n : ℕ} (hn : Even n) : (3 : ℤ) ^ n % 8 = 1 := by
  obtain ⟨k, hk⟩ := hn
  have : (3 : ℤ) ^ n = 9 ^ k := by
    calc (3 : ℤ) ^ n = (3 ^ 2) ^ k := by rw [hk, ← two_mul, pow_mul]
      _ = 9 ^ k := by norm_num
  rw [this, nine_pow_mod_eight]

theorem three_pow_mod_eight_odd {n : ℕ} (hn : Odd n) : (3 : ℤ) ^ n % 8 = 3 := by
  obtain ⟨k, hk⟩ := hn
  have h1 : (3 : ℤ) ^ n = 3 * 9 ^ k := by
    calc (3 : ℤ) ^ n = 3 * (3 ^ 2) ^ k := by
          rw [hk, pow_add, pow_mul, pow_one]; ring
      _ = 3 * 9 ^ k := by norm_num
  rw [h1, Int.mul_emod, nine_pow_mod_eight]
  norm_num

/-- Abstract 2-adic type theorem for a word pair.

`Ca`, `Cb` are the pair constants, `oa`, `ob` the odd-letter counts with
`ob = oa + d`, `d ≥ 1`, and `Cb - Ca = 3 ^ oa * (3 ^ d - 1)`.
The first two letters are `a1, a2` resp. `b1, b2` (each `0` or `1`, first
letter of each word even).  The link between the constants and the letters
is the explicit hypothesis
`C % 4 = 2 * (first letter)` and
`C % 8 = (2 * (first letter) * 3 ^ (odd count) + 4 * (second letter)) % 8`,
which is what the word definition `C(w) = Σ_j 3 ^ (k-j) * 2 ^ (i_j)` gives
modulo `4` and `8` (terms at positions `≥ 2` vanish mod `4`, terms at
positions `≥ 3` vanish mod `8`, and `4 * 3 ^ t ≡ 4 [MOD 8]`).

Conclusion: if `d` is odd, exactly one of `a1, b1` is `1` (types X/Y);
if `d` is even, `a1 = b1` and `a2 = b2`. -/
theorem type_theorem {Ca Cb : ℤ} {oa ob d a1 a2 b1 b2 : ℕ}
    (hd : 1 ≤ d) (hob : ob = oa + d)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1)
    (hCa4 : Ca % 4 = 2 * a1) (hCb4 : Cb % 4 = 2 * b1)
    (hCa8 : Ca % 8 = (2 * a1 * 3 ^ oa + 4 * a2) % 8)
    (hCb8 : Cb % 8 = (2 * b1 * 3 ^ ob + 4 * b2) % 8) :
    (Odd d → (a1 = 1 ∧ b1 = 0) ∨ (a1 = 0 ∧ b1 = 1)) ∧
    (Even d → a1 = b1 ∧ a2 = b2) := by
  constructor
  · intro hdodd
    -- `Cb - Ca ≡ 2 [MOD 4]`, so `Ca % 4 ≠ Cb % 4`.
    have h3d : (3 : ℤ) ^ d % 4 = 3 := by
      have h := three_pow_mod_eight_odd hdodd
      omega
    have h3oa : (3 : ℤ) ^ oa % 4 = 1 ∨ (3 : ℤ) ^ oa % 4 = 3 := by
      rcases Nat.even_or_odd oa with h | h
      · left; have := three_pow_mod_eight_even h; omega
      · right; have := three_pow_mod_eight_odd h; omega
    have hmod : (Cb - Ca) % 4 = 2 := by
      rw [hdiff, Int.mul_emod]
      have hsub : ((3 : ℤ) ^ d - 1) % 4 = 2 := by omega
      rw [hsub]
      rcases h3oa with h | h <;> rw [h] <;> norm_num
    interval_cases a1 <;> interval_cases b1 <;> omega
  · intro hdeven
    -- `8 ∣ 3 ^ d - 1`, so `Ca ≡ Cb [MOD 8]`.
    have hdEven := hdeven
    obtain ⟨k, hk⟩ := hdeven
    have hdvd : (8 : ℤ) ∣ 3 ^ d - 1 := by
      have h9 : (3 : ℤ) ^ d = 9 ^ k := by
        calc (3 : ℤ) ^ d = (3 ^ 2) ^ k := by rw [hk, ← two_mul, pow_mul]
          _ = 9 ^ k := by norm_num
      rw [h9]
      have h := nine_pow_mod_eight k
      omega
    have hmod8 : Ca % 8 = Cb % 8 := by
      obtain ⟨u, hu⟩ := hdvd
      have : (Cb - Ca) % 8 = 0 := by
        rw [hdiff, hu]
        exact Int.emod_eq_zero_of_dvd ⟨3 ^ oa * u, by ring⟩
      omega
    -- `3 ^ ob ≡ 3 ^ oa [MOD 8]` since `ob = oa + d` with `d` even.
    have h3ob : (3 : ℤ) ^ ob % 8 = (3 : ℤ) ^ oa % 8 := by
      rcases Nat.even_or_odd oa with h | h
      · rw [three_pow_mod_eight_even h,
          three_pow_mod_eight_even (by rw [hob]; exact Even.add h hdEven)]
      · rw [three_pow_mod_eight_odd h,
          three_pow_mod_eight_odd (by rw [hob]; exact Odd.add_even h hdEven)]
    have h3oa : (3 : ℤ) ^ oa % 8 = 1 ∨ (3 : ℤ) ^ oa % 8 = 3 := by
      rcases Nat.even_or_odd oa with h | h
      · left; exact three_pow_mod_eight_even h
      · right; exact three_pow_mod_eight_odd h
    rw [hCa8, hCb8] at hmod8
    -- Reduce both sides modulo `8` via `Int.ModEq`, replacing
    -- `3 ^ oa` and `3 ^ ob` by their common residue `T ∈ {1, 3}`.
    -- (Feeding the quotient form `3 ^ oa = 8 * q + T` to `omega`
    -- fails: it discards the resulting nonlinear-mod hypothesis.)
    have hmodEq : (2 * (a1 : ℤ) * 3 ^ oa + 4 * a2) ≡
        (2 * (b1 : ℤ) * 3 ^ ob + 4 * b2) [ZMOD 8] := hmod8
    have hleft : (2 * (a1 : ℤ) * 3 ^ oa + 4 * a2) ≡
        (2 * (a1 : ℤ) * ((3 : ℤ) ^ oa % 8) + 4 * a2) [ZMOD 8] :=
      Int.ModEq.add_right _ (Int.ModEq.mul_left _
        (Int.mod_modEq ((3 : ℤ) ^ oa) 8).symm)
    have hright : (2 * (b1 : ℤ) * 3 ^ ob + 4 * b2) ≡
        (2 * (b1 : ℤ) * ((3 : ℤ) ^ oa % 8) + 4 * b2) [ZMOD 8] :=
      Int.ModEq.add_right _ (Int.ModEq.mul_left _ (by
        show (3 : ℤ) ^ ob % 8 = ((3 : ℤ) ^ oa % 8) % 8
        rw [h3ob, Int.emod_emod]))
    have hred : (2 * (a1 : ℤ) * ((3 : ℤ) ^ oa % 8) + 4 * a2) % 8 =
        (2 * (b1 : ℤ) * ((3 : ℤ) ^ oa % 8) + 4 * b2) % 8 :=
      hleft.symm.trans (hmodEq.trans hright)
    rcases h3oa with hT | hT <;> rw [hT] at hred <;>
      interval_cases a1 <;> interval_cases a2 <;>
      interval_cases b1 <;> interval_cases b2 <;>
      (norm_num at hred <;> norm_num)

/-- Right-jump forcing: in the odd-`d` type alternative, if the
position-1 transfer from the `a1 = 1, b1 = 0` type would produce a
`(d+1)`-class at the same length (explicit hypothesis `htransfer`, with
`P` the existence of such a class) and no such class exists, then the
pair is type X: `a1 = 0, b1 = 1`. -/
theorem right_jump_forces_X {a1 b1 : ℕ} {P : Prop}
    (htype : (a1 = 1 ∧ b1 = 0) ∨ (a1 = 0 ∧ b1 = 1))
    (htransfer : a1 = 1 ∧ b1 = 0 → P) (hno : ¬ P) :
    a1 = 0 ∧ b1 = 1 := by
  rcases htype with h | h
  · exact absurd (htransfer h) hno
  · exact h

/-- Counting pairing arithmetic: if the minimizers at `2k` split equally
between the `(0,0)` and `(1,1)` second-letter classes (`n00 = n11`,
`n00 + n11 = n2k`) and the pairing identifies minimizers at `2k+1` with
the `(0,0)` class (`n2k1 = n00`, the cardinality content of
`Lmin (2k+1) = Lmin (2k)` with the jump at `2k+2`, stated as explicit
finiteness/cardinality hypotheses), then `n2k = 2 * n2k1` with equal
split. -/
theorem counting_pairing {n00 n11 n2k n2k1 : ℕ}
    (hsplit : n00 = n11) (hsum : n00 + n11 = n2k) (hpair : n2k1 = n00) :
    n2k = 2 * n2k1 ∧ n00 = n2k1 ∧ n11 = n2k1 := by
  omega

end CollatzConjecture.TwoAdicType
