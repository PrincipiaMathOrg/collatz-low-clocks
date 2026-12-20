import Collatz.Ledger.MixedResiduesMore

/-!
# Two-donor Mersenne bridge: exact class characterization (n-b936d194de)

For every `t`, with `N = 11962912 + 17006112 * t` (the class
`11962912 mod 17006112`, `17006112 = 32 * 3^12`), define
`X = (2^19 * N - 6703253) / 3^12` and `Y = (2^14 * N - 283903) / 3^9`.
Then the divisions are exact, `0 < Y < X < N`, `32 * Y + 121 = 27 * X`, and
for the shortcut map `T = shortcutStep`:

* `T^24 X = T (N / 16 - 1)`,
* `T^15 (9 * X - 1) = T^10 Y`,
* `T^17 (9 * Y - 1) = N / 8 - 1`.

The original family (`k = 454880 + 1062882 * q`, `N = 256 + 288 * k`) is the
subprogression `t = 7 + 18 * q`. This is kelvinleung's literal two-donor
bridge generalized to the exact class (paper proof in n-b936d194de).

Method: on the class, `X = 11801883 + 2^24 * t` and
`Y = 9957835 + 14155776 * t`, so each contact is an affine identity via
`shortcutIterate_add_pow` with a kernel-decided base orbit and slope.
Old-weight fee certification at actual callers is not claimed, and neither
row-314 callback is discharged.
-/

namespace CollatzConjecture.Row314MersenneTwoDonorClass

set_option maxRecDepth 100000

/-- The cofinal class parameter: `N = 11962912 + 17006112 * t`. -/
def Nf (t : ℕ) : ℕ := 11962912 + 17006112 * t

/-- First donor: `X = (2^19 * N - 6703253) / 3^12`. -/
def Xf (t : ℕ) : ℕ := (524288 * Nf t - 6703253) / 531441

/-- Second donor: `Y = (2^14 * N - 283903) / 3^9`. -/
def Yf (t : ℕ) : ℕ := (16384 * Nf t - 283903) / 19683

theorem Xf_eq (t : ℕ) : Xf t = 11801883 + 16777216 * t := by
  have hid : 531441 * (11801883 + 16777216 * t) + 6703253 = 524288 * Nf t := by
    unfold Nf; ring
  have hsub : 524288 * Nf t - 6703253 = 531441 * (11801883 + 16777216 * t) := by
    rw [← hid]; exact Nat.add_sub_cancel _ _
  unfold Xf
  rw [hsub, Nat.mul_div_cancel_left _ (by norm_num)]

theorem Yf_eq (t : ℕ) : Yf t = 9957835 + 14155776 * t := by
  have hid : 19683 * (9957835 + 14155776 * t) + 283903 = 16384 * Nf t := by
    unfold Nf; ring
  have hsub : 16384 * Nf t - 283903 = 19683 * (9957835 + 14155776 * t) := by
    rw [← hid]; exact Nat.add_sub_cancel _ _
  unfold Yf
  rw [hsub, Nat.mul_div_cancel_left _ (by norm_num)]

theorem Xf_exact (t : ℕ) : 531441 * Xf t = 524288 * Nf t - 6703253 := by
  rw [Xf_eq]
  have hid : 531441 * (11801883 + 16777216 * t) + 6703253 = 524288 * Nf t := by
    unfold Nf; ring
  omega

theorem Yf_exact (t : ℕ) : 19683 * Yf t = 16384 * Nf t - 283903 := by
  rw [Yf_eq]
  have hid : 19683 * (9957835 + 14155776 * t) + 283903 = 16384 * Nf t := by
    unfold Nf; ring
  omega

theorem contact_X (t : ℕ) :
    shortcutStep^[24] (Xf t) = shortcutStep (Nf t / 16 - 1) := by
  have hX : Xf t = 11801883 + 2 ^ 24 * t := by
    have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
    rw [Xf_eq, h24]
  have hN16 : Nf t / 16 - 1 = 747681 + 1062882 * t := by
    have h : Nf t / 16 = 747682 + 1062882 * t := by
      unfold Nf
      rw [show 11962912 + 17006112 * t = 16 * (747682 + 1062882 * t) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  rw [hX, shortcutIterate_add_pow, hN16]
  have hbase : shortcutStep^[24] 11801883 = 1121522 := by decide
  have hslope : shortcutSlope 24 11801883 = 1594323 := by decide
  rw [hbase, hslope]
  have hodd : ¬ Even (747681 + 1062882 * t) := by
    rw [Nat.even_iff]; omega
  unfold shortcutStep
  rw [if_neg hodd]
  omega

theorem contact_mid (t : ℕ) :
    shortcutStep^[15] (9 * Xf t - 1) = shortcutStep^[10] (Yf t) := by
  have h9X : 9 * Xf t - 1 = 106216946 + 2 ^ 15 * (4608 * t) := by
    rw [Xf_eq]; omega
  have hY : Yf t = 9957835 + 2 ^ 10 * (13824 * t) := by
    rw [Yf_eq]; omega
  rw [h9X, hY, shortcutIterate_add_pow, shortcutIterate_add_pow]
  have hb1 : shortcutStep^[15] 106216946 = 2363042 := by decide
  have hs1 : shortcutSlope 15 106216946 = 729 := by decide
  have hb2 : shortcutStep^[10] 9957835 = 2363042 := by decide
  have hs2 : shortcutSlope 10 9957835 = 243 := by decide
  rw [hb1, hs1, hb2, hs2]; ring

theorem contact_Y (t : ℕ) :
    shortcutStep^[17] (9 * Yf t - 1) = Nf t / 8 - 1 := by
  have h9Y : 9 * Yf t - 1 = 89620514 + 2 ^ 17 * (972 * t) := by
    rw [Yf_eq]; omega
  have hN8 : Nf t / 8 - 1 = 1495363 + 2125764 * t := by
    have h : Nf t / 8 = 1495364 + 2125764 * t := by
      unfold Nf
      rw [show 11962912 + 17006112 * t = 8 * (1495364 + 2125764 * t) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  rw [h9Y, shortcutIterate_add_pow, hN8]
  have hb : shortcutStep^[17] 89620514 = 1495363 := by decide
  have hs : shortcutSlope 17 89620514 = 2187 := by decide
  rw [hb, hs]; ring

/-- The class theorem: exact donors, order, the `32Y + 121 = 27X` identity,
and the three bridge contacts, for every `t`. -/
theorem class_theorem (t : ℕ) :
    0 < Yf t ∧ Yf t < Xf t ∧ Xf t < Nf t ∧ 32 * Yf t + 121 = 27 * Xf t ∧
    shortcutStep^[24] (Xf t) = shortcutStep (Nf t / 16 - 1) ∧
    shortcutStep^[15] (9 * Xf t - 1) = shortcutStep^[10] (Yf t) ∧
    shortcutStep^[17] (9 * Yf t - 1) = Nf t / 8 - 1 := by
  refine ⟨by rw [Yf_eq]; omega, by rw [Xf_eq, Yf_eq]; omega,
    by rw [Xf_eq]; unfold Nf; omega, by rw [Xf_eq, Yf_eq]; ring,
    contact_X t, contact_mid t, contact_Y t⟩

/-- The original literal family (`t = 7 + 18 * q`) recovered from the class:
`N = 256 + 288 * k` with `k = 454880 + 1062882 * q`, and the original donor
forms `X = 129242395 + 301989888 * q`, `Y = 109048267 + 254803968 * q`. -/
theorem original_family (q : ℕ) :
    256 + 288 * (454880 + 1062882 * q) = Nf (7 + 18 * q) ∧
    129242395 + 301989888 * q = Xf (7 + 18 * q) ∧
    109048267 + 254803968 * q = Yf (7 + 18 * q) ∧
    shortcutStep^[24] (129242395 + 301989888 * q) =
      shortcutStep ((256 + 288 * (454880 + 1062882 * q)) / 16 - 1) ∧
    shortcutStep^[15] (9 * (129242395 + 301989888 * q) - 1) =
      shortcutStep^[10] (109048267 + 254803968 * q) ∧
    shortcutStep^[17] (9 * (109048267 + 254803968 * q) - 1) =
      (256 + 288 * (454880 + 1062882 * q)) / 8 - 1 := by
  have hN : 256 + 288 * (454880 + 1062882 * q) = Nf (7 + 18 * q) := by
    unfold Nf; ring
  have hX : 129242395 + 301989888 * q = Xf (7 + 18 * q) := by
    rw [Xf_eq]; omega
  have hY : 109048267 + 254803968 * q = Yf (7 + 18 * q) := by
    rw [Yf_eq]; omega
  obtain ⟨_, _, _, _, hc1, hc2, hc3⟩ := class_theorem (7 + 18 * q)
  rw [hN, hX, hY]
  exact ⟨rfl, rfl, rfl, hc1, hc2, hc3⟩

end CollatzConjecture.Row314MersenneTwoDonorClass
