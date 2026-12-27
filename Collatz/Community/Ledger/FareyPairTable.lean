import Mathlib
import Collatz.Community.Ledger.FareyCycleCertificate
import Collatz.Community.Ledger.PowerCompare

/-! # Farey pairs of `log₂ 3` at the levels `2^29 … 2^72`

`FareyPair m p q p' q'` bundles the three inputs of `FareyCycleCertificate`:
`p q' = p' q + 1`, `2^p' < 3^q'` and `(3m+1)^q < 2^p m^q`, i.e.
`p'/q' < log₂ 3 < log₂ (3 + 1/m) < p/q` for Farey neighbours. `pairJ` is the pair of
(semi)convergents of `log₂ 3` that first passes at `m = 2^J`; both power comparisons are checked
by `PowerCompare`. A pair persists at larger `m` (`FareyPair.mono`). These are plain arithmetic
facts with no hypothesis on Collatz orbits; `CycleMinimumBelow` and `EliahouTable` use them. -/

namespace CollatzConjecture.FareyPairTable

/-- `p'/q' < log₂ 3 < log₂ (3 + 1/m) < p/q` with `p q' - p' q = 1`. -/
def FareyPair (m p q p' q' : ℕ) : Prop :=
  p * q' = p' * q + 1 ∧ 2 ^ p' < 3 ^ q' ∧ (3 * m + 1) ^ q < 2 ^ p * m ^ q

variable {m p q p' q' : ℕ}

theorem FareyPair.det (h : FareyPair m p q p' q') : p * q' = p' * q + 1 := And.left h

theorem FareyPair.low (h : FareyPair m p q p' q') : 2 ^ p' < 3 ^ q' := And.left (And.right h)

theorem FareyPair.num (h : FareyPair m p q p' q') : (3 * m + 1) ^ q < 2 ^ p * m ^ q :=
  And.right (And.right h)

theorem FareyPair.mono {m' : ℕ} (h : FareyPair m p q p' q') (hm : m ≤ m') :
    FareyPair m' p q p' q' :=
  And.intro h.det (And.intro h.low (FareyCycleCertificate.mono hm h.num))

theorem FareyPair.excludes (h : FareyPair m p q p' q') {k e : ℕ} (he0 : 0 < e)
    (he : e < q + q') (h3 : 3 ^ e < 2 ^ k) : (3 * m + 1) ^ e < 2 ^ k * m ^ e :=
  FareyCycleCertificate.excludes h.det h.low h.num he0 he h3

theorem FareyPair.period_ge (h : FareyPair m p q p' q') {k e : ℕ} (he : q + q' ≤ e)
    (h3 : 3 ^ e < 2 ^ k) : p + p' ≤ k :=
  FareyCycleCertificate.period_ge h.det h.low he h3

/-- A Farey pair at `m = 2^J` from two `PowerCompare` checks. -/
theorem FareyPair.of_check {J f : ℕ} (hdet : p * q' = p' * q + 1)
    (hlow : PowerCompare.check 2 p' 3 q' f = true)
    (hnum : PowerCompare.check (3 * 2 ^ J + 1) q 2 (p + J * q) f = true) :
    FareyPair (2 ^ J) p q p' q' :=
  And.intro hdet (And.intro (PowerCompare.pow_lt_pow_of_check hlow)
    (by rw [← pow_mul, ← pow_add]; exact PowerCompare.pow_lt_pow_of_check hnum))

theorem pair29 : FareyPair (2 ^ 29) 24727 15601 50508 31867 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair31 : FareyPair (2 ^ 31) 75235 47468 50508 31867 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair33 : FareyPair (2 ^ 33) 125743 79335 176251 111202 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair40 : FareyPair (2 ^ 40) 301994 190537 16785921 10590737 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair49 : FareyPair (2 ^ 49) 17087915 10781274 85137581 53715833 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair52 : FareyPair (2 ^ 52) 102225496 64497107 85137581 53715833 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair53 : FareyPair (2 ^ 53) 187363077 118212940 85137581 53715833 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair55 : FareyPair (2 ^ 55) 272500658 171928773 357638239 225644606 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair61 : FareyPair (2 ^ 61) 630138897 397573379 9809721694 6189245291 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair68 : FareyPair (2 ^ 68) 10439860591 6586818670 103768467013 65470613321 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pair72 : FareyPair (2 ^ 72) 114208327604 72057431991 103768467013 65470613321 :=
  FareyPair.of_check (f := 48) (by norm_num) (by decide +kernel) (by decide +kernel)

end CollatzConjecture.FareyPairTable
