import Collatz.Community.Ledger.PairedRescale

/-!
# Rescale centres at the least meeting height

Rows of thinking-l n-a0b0e1d0dc. The centre is A = 2^a and the receiver centre is
B = 2^b with d = a - b and k = 0. The height H is the least one where both arms are
aligned. No cycle-entry condition is needed: `PairedRescale.paid_of`, like
`PowerPairedClock.Least.rescale`, asks only for the two alignments, B < 2^H and the
two clearances, and here both clearances already hold at w = 1.

Each theorem pays every t with t + 2^a = 2^(H+d) w, that is t = 2^a u with
u + 1 divisible by 2^(H+d-a). The exponent H + d - a is the depth in the note:
5, 6, 22, 6, 29, 83, 39 and 5.
-/

namespace CollatzConjecture.PairedRescaleMinimal

open PairedHalvingOne PairedRescale

/-- a = 5: receiver centre 8, H = 8, d = 2, depth 5. -/
theorem a_five (t w : ℕ) (ht : t + 32 = 2 ^ 10 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 32) (B := 8) (H := 8) (d := 2) (k := 0)
    (b₁ := 1) (o₁ := 5) (b₂ := 7) (o₂ := 3) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- a = 7: receiver centre 64, H = 12, d = 1, depth 6. -/
theorem a_seven (t w : ℕ) (ht : t + 128 = 2 ^ 13 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 128) (B := 64) (H := 12) (d := 1) (k := 0)
    (b₁ := 1) (o₁ := 6) (b₂ := 304) (o₂ := 7) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- a = 16: receiver centre 2^15, H = 37, d = 1, depth 22. -/
theorem a_sixteen (t w : ℕ) (ht : t + 2 ^ 16 = 2 ^ 38 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 2 ^ 16) (B := 2 ^ 15) (H := 37) (d := 1) (k := 0)
    (b₁ := 1) (o₁ := 22) (b₂ := 2491) (o₂ := 19) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- a = 25: receiver centre 2^23, H = 29, d = 2, depth 6. -/
theorem a_twenty_five (t w : ℕ) (ht : t + 2 ^ 25 = 2 ^ 31 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 2 ^ 25) (B := 2 ^ 23) (H := 29) (d := 2) (k := 0)
    (b₁ := 1) (o₁ := 6) (b₂ := 672604) (o₂ := 14) (by norm_num) (by norm_num) (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- a = 42: receiver centre 2^40, H = 69, d = 2, depth 29. -/
theorem a_forty_two (t w : ℕ) (ht : t + 2 ^ 42 = 2 ^ 71 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 2 ^ 42) (B := 2 ^ 40) (H := 69) (d := 2) (k := 0)
    (b₁ := 1) (o₁ := 29) (b₂ := 7548472195) (o₂ := 37) (by norm_num) (by norm_num)
    (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- a = 50: receiver centre 2^48, H = 131, d = 2, depth 83. -/
theorem a_fifty (t w : ℕ) (ht : t + 2 ^ 50 = 2 ^ 133 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 2 ^ 50) (B := 2 ^ 48) (H := 131) (d := 2) (k := 0)
    (b₁ := 1) (o₁ := 83) (b₂ := 776460634) (o₂ := 69) (by norm_num) (by norm_num)
    (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) ht

/-- a = 63: receiver centre 2^62, H = 101, d = 1, depth 39. -/
theorem a_sixty_three (t w : ℕ) (ht : t + 2 ^ 63 = 2 ^ 102 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 2 ^ 63) (B := 2 ^ 62) (H := 101) (d := 1) (k := 0)
    (b₁ := 1) (o₁ := 39) (b₂ := 317321266282522) (o₂ := 53) (by norm_num) (by norm_num)
    (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

/-- a = 69: receiver centre 2^67, H = 72, d = 2, depth 5. -/
theorem a_sixty_nine (t w : ℕ) (ht : t + 2 ^ 69 = 2 ^ 74 * w) : Paid t :=
  paid_of (t := t) (w := w) (A := 2 ^ 69) (B := 2 ^ 67) (H := 72) (d := 2) (k := 0)
    (b₁ := 1) (o₁ := 5) (b₂ := 14071372059093667) (o₂ := 35) (by norm_num) (by norm_num)
    (by norm_num)
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) ht

#print axioms a_five
#print axioms a_seven
#print axioms a_sixteen
#print axioms a_twenty_five
#print axioms a_forty_two
#print axioms a_fifty
#print axioms a_sixty_three
#print axioms a_sixty_nine

end CollatzConjecture.PairedRescaleMinimal
