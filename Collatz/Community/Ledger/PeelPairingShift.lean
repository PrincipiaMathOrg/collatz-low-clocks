import Mathlib

namespace CollatzConjecture.PeelPairingShift

/-- Odd part of a nonzero natural, via the 2-adic valuation.
Identification with any census/peel data is a caller hypothesis. -/
noncomputable def oddpart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

theorem factorization_two_three_mul {x : ℕ} (hx : x ≠ 0) :
    (3 * x).factorization 2 = x.factorization 2 := by
  rw [Nat.factorization_mul (by norm_num) hx, Finsupp.add_apply]
  norm_num [Nat.factorization]

theorem oddpart_three_mul {x : ℕ} (hx : x ≠ 0) :
    oddpart (3 * x) = 3 * oddpart x := by
  unfold oddpart
  rw [factorization_two_three_mul hx]
  have hdvd : 2 ^ x.factorization 2 ∣ x := by
    rw [Nat.factorization_def]
    · exact pow_multiplicity_dvd (a := 2) (b := x)
    · norm_num
  exact Nat.mul_div_assoc 3 hdvd

/-- oa-shift for `f`: if `rem' i = 3 * rem (i-1)` (caller hypothesis
from the peel recurrence), then `f' i = f (i-1)` where
`f i = (rem i).factorization 2`. -/
theorem f_shift {rem rem' : ℕ → ℕ} {i : ℕ}
    (hrem : rem' i = 3 * rem (i - 1)) (hne : rem (i - 1) ≠ 0) :
    (rem' i).factorization 2 = (rem (i - 1)).factorization 2 := by
  rw [hrem]
  exact factorization_two_three_mul hne

/-- oa-shift for `odd`: under the same caller hypothesis,
`odd' i = 3 * odd (i-1)`. -/
theorem odd_shift {rem rem' : ℕ → ℕ} {i : ℕ}
    (hrem : rem' i = 3 * rem (i - 1)) (hne : rem (i - 1) ≠ 0) :
    oddpart (rem' i) = 3 * oddpart (rem (i - 1)) := by
  rw [hrem]
  exact oddpart_three_mul hne

/-- oa-shift for `g i = v2 (odd i - 3^i)` in integer form: if
`odd' i - 3^i = 3 * (odd (i-1) - 3^(i-1))` as naturals with the
difference represented by a nonzero natural `w`, then the valuations
agree.  The caller supplies `w` and the identity. -/
theorem g_shift {w : ℕ} (hw : w ≠ 0) :
    (3 * w).factorization 2 = w.factorization 2 :=
  factorization_two_three_mul hw

/-- Syracuse val shift, integer form: with `val = 1 - odd0` and the
caller-supplied shifted odd term `odd0' = -3 * oddpartNat` where
`oddpartNat` is the odd part of `|val|` represented as a natural,
`val' = 1 + 3 * oddpartNat`.  Stated purely algebraically. -/
theorem val_shift (oddpartNat : ℤ) :
    (1 : ℤ) - (-3 * oddpartNat) = 1 + 3 * oddpartNat := by ring

/-- Pairing top arithmetic: the `d+1` top remainder exceeds the `d`
top remainder by `2 * 3^(oa+d)`. -/
theorem top_pairing (oa d : ℕ) :
    3 ^ oa * (3 ^ (d + 1) - 1) = 3 ^ oa * (3 ^ d - 1) + 2 * 3 ^ (oa + d) := by
  have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
  have h2 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
  rw [h2, pow_add]
  have h3 : 3 ^ oa * (3 * 3 ^ d - 1) = 3 ^ oa * (3 ^ d - 1) + 2 * (3 ^ oa * 3 ^ d) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    have h4 : 3 ^ oa * (3 * 3 ^ d) = 3 ^ oa * 3 ^ d + 2 * (3 ^ oa * 3 ^ d) := by ring
    rw [h4]
    have h5 : 3 ^ oa * 1 = 3 ^ oa := by ring
    rw [h5]
    have h6 : 3 ^ oa ≤ 3 ^ oa * 3 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  exact h3

/-- Pairing agreement packaging: if two peel remainder sequences agree
at every `i ≤ m` (caller hypothesis, e.g. from the even-`d` pairing
step), then their `f`, `odd`, and `val = 1 - odd 0` agree there. -/
theorem pairing_agree {rem rem' : ℕ → ℕ} {m : ℕ}
    (hagree : ∀ i ≤ m, rem' i = rem i) :
    (∀ i ≤ m, (rem' i).factorization 2 = (rem i).factorization 2) ∧
      (∀ i ≤ m, oddpart (rem' i) = oddpart (rem i)) ∧
      (1 : ℤ) - oddpart (rem' 0) = 1 - oddpart (rem 0) := by
  refine ⟨fun i hi => by rw [hagree i hi], fun i hi => by rw [hagree i hi], ?_⟩
  rw [hagree 0 (Nat.zero_le m)]

/-- Peel recurrence step in integer form: from
`remPrev = rem - 3^i * 2^f` the next odd term satisfies the defining
relation; stated as the exact algebraic identity the caller instantiates. -/
theorem peel_step (rem i f : ℕ) :
    (rem : ℤ) - 3 ^ i * 2 ^ f + 3 ^ i * 2 ^ f = rem := by ring

end CollatzConjecture.PeelPairingShift
