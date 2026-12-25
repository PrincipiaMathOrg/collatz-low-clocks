import Mathlib

/-! # Dyadic lifting along powers of `9^(2187 d)` (n-42ab4a268e, pure exponent lifting)

If `M = 1 + 2^s u` with `u` odd and `s ≥ 2`, then `M^(2^k) = 1 + 2^(s+k) v` with `v` odd.  For odd
`c`, the values `c M^z` (`z < 2^k`) hit every class modulo `2^(s+k)` above the class of `c`
modulo `2^s`, and `c M^(z + 2^k w) ≡ c M^z` modulo `2^(s+k)`.  For `d = 2^e d'` with `d'` odd,
`9^(2187 d) = 1 + 2^(3+e) v` with `v` odd (`v₂(9^(2187d) - 1) = 3 + v₂(d)`).  Applied to
`Y(j) = 9^(125+2187 j)`, the progression `j = j₀ + d(r + 2^k z)` realizes any prescribed class of
`Y` modulo `2^(3+e+k)` compatible with `Y(j₀)` modulo `2^(3+e)`. -/

namespace CollatzConjecture.DyadicPowerLift


theorem nine_pow (m : ℕ) : ∃ S : ℤ, (9 : ℤ) ^ m = 1 + 8 * S ∧ S % 2 = (m : ℤ) % 2 := by
  induction m with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨S, h, hS⟩ := ih
    refine ⟨1 + 9 * S, by rw [pow_succ, h]; ring, ?_⟩
    push_cast
    omega

theorem pow_two_pow {M u : ℤ} {s : ℕ} (hs : 2 ≤ s) (hu : Odd u) (hM : M = 1 + 2 ^ s * u) :
    ∀ k : ℕ, ∃ v : ℤ, Odd v ∧ M ^ (2 ^ k) = 1 + 2 ^ (s + k) * v
  | 0 => ⟨u, hu, by simp [hM]⟩
  | k + 1 => by
    obtain ⟨v, hv, h⟩ := pow_two_pow hs hu hM k
    obtain ⟨t, ht⟩ : ∃ t, s + k = t + 1 := ⟨s + k - 1, by omega⟩
    have he : Even ((2 : ℤ) ^ t * v ^ 2) :=
      Even.mul_right (Int.even_pow.mpr ⟨even_two, by omega⟩) _
    refine ⟨v + 2 ^ t * v ^ 2, hv.add_even he, ?_⟩
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k, pow_mul, h,
      show s + (k + 1) = t + 2 by omega, ht]
    ring

theorem odd_of_eq {M u : ℤ} {s : ℕ} (hs : 1 ≤ s) (hM : M = 1 + 2 ^ s * u) : Odd M := by
  rw [hM, add_comm]
  exact (Even.mul_right (Int.even_pow.mpr ⟨even_two, by omega⟩) u).add_one

/-- Bit-by-bit lifting of `c M^z` onto a prescribed class. -/
theorem lift {c M u T : ℤ} {s : ℕ} (hs : 2 ≤ s) (hu : Odd u) (hM : M = 1 + 2 ^ s * u)
    (hc : Odd c) (hT : (2 : ℤ) ^ s ∣ c - T) :
    ∀ k : ℕ, ∃ z : ℕ, z < 2 ^ k ∧ (2 : ℤ) ^ (s + k) ∣ c * M ^ z - T
  | 0 => ⟨0, by norm_num, by simpa using hT⟩
  | k + 1 => by
    obtain ⟨z, hz, δ, hδ⟩ := lift hs hu hM hc hT k
    rcases Int.even_or_odd δ with ⟨w, hw⟩ | ho
    · refine ⟨z, by rw [pow_succ]; generalize 2 ^ k = P at hz ⊢; omega, w, ?_⟩
      rw [hδ, hw]
      ring
    · obtain ⟨v, hv, hMv⟩ := pow_two_pow hs hu hM k
      have hMo := odd_of_eq (by omega) hM
      have hodd : Odd (c * M ^ z * v) := (hc.mul (hMo.pow)).mul hv
      obtain ⟨w, hw⟩ := ho.add_odd hodd
      refine ⟨z + 2 ^ k, by rw [pow_succ]; generalize 2 ^ k = P at hz ⊢; omega, w, ?_⟩
      rw [pow_add M, hMv]
      linear_combination hδ + 2 ^ (s + k) * hw

/-- Changing `z` by a multiple of `2^k` does not change `c M^z` modulo `2^(s+k)`. -/
theorem stable {c M u : ℤ} {s : ℕ} (hs : 2 ≤ s) (hu : Odd u) (hM : M = 1 + 2 ^ s * u)
    (k z w : ℕ) : (2 : ℤ) ^ (s + k) ∣ c * M ^ (z + 2 ^ k * w) - c * M ^ z := by
  obtain ⟨v, -, hMv⟩ := pow_two_pow hs hu hM k
  have h1 : M ^ (2 ^ k) - 1 ∣ (M ^ (2 ^ k)) ^ w - 1 := by
    simpa using sub_dvd_pow_sub_pow (M ^ (2 ^ k)) 1 w
  have h2 : (2 : ℤ) ^ (s + k) ∣ M ^ (2 ^ k) - 1 := ⟨v, by rw [hMv]; ring⟩
  have e : c * M ^ (z + 2 ^ k * w) - c * M ^ z = c * M ^ z * ((M ^ (2 ^ k)) ^ w - 1) := by
    rw [pow_add, pow_mul]; ring
  rw [e]
  exact Dvd.dvd.mul_left (h2.trans h1) _

/-- `v₂(9^(2187 d) - 1) = 3 + v₂(d)`: for `d = 2^e d'` with `d'` odd,
`9^(2187 d) = 1 + 2^(3+e) v` with `v` odd. -/
theorem nine_mersenne {e d' : ℕ} (hd' : Odd d') :
    ∃ v : ℤ, Odd v ∧ (9 : ℤ) ^ (2187 * (2 ^ e * d')) = 1 + 2 ^ (3 + e) * v := by
  obtain ⟨S, hS, hpar⟩ := nine_pow (2187 * d')
  have hSo : Odd S := by
    obtain ⟨t, ht⟩ := hd'
    rw [Int.odd_iff, hpar, ht]
    push_cast
    omega
  have h := pow_two_pow (M := (9 : ℤ) ^ (2187 * d')) (u := S) (s := 3) (by norm_num) hSo
    (by rw [hS]; norm_num) e
  rw [show 2187 * (2 ^ e * d') = 2187 * d' * 2 ^ e by ring, pow_mul]
  exact h

/-- **Lifting along the pure exponent progression.** Put `Y j = 9^(125 + 2187 j)` and
`d = 2^e d'` with `d'` odd.  For every `k` and every target `Q ≡ Y j₀ (mod 2^(3+e))` there is
`r < 2^k` with `Y (j₀ + d (r + 2^k z)) ≡ Q (mod 2^(3+e+k))` for every `z`. -/
theorem pure_lift (j₀ e d' k : ℕ) (hd' : Odd d') (Q : ℤ)
    (hQ : (2 : ℤ) ^ (3 + e) ∣ (9 : ℤ) ^ (125 + 2187 * j₀) - Q) :
    ∃ r : ℕ, r < 2 ^ k ∧ ∀ z : ℕ,
      (2 : ℤ) ^ (3 + e + k) ∣ (9 : ℤ) ^ (125 + 2187 * (j₀ + 2 ^ e * d' * (r + 2 ^ k * z))) - Q := by
  obtain ⟨v, hv, hM⟩ := nine_mersenne (e := e) hd'
  have hc : Odd ((9 : ℤ) ^ (125 + 2187 * j₀)) := Odd.pow ⟨4, by norm_num⟩
  obtain ⟨r, hr, hlift⟩ := lift (by omega) hv hM hc hQ k
  refine ⟨r, hr, fun z => ?_⟩
  have e1 : (9 : ℤ) ^ (125 + 2187 * (j₀ + 2 ^ e * d' * (r + 2 ^ k * z))) =
      (9 : ℤ) ^ (125 + 2187 * j₀) * ((9 : ℤ) ^ (2187 * (2 ^ e * d'))) ^ (r + 2 ^ k * z) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e1]
  have hst := stable (c := (9 : ℤ) ^ (125 + 2187 * j₀)) (by omega) hv hM k r z
  generalize (9 : ℤ) ^ (125 + 2187 * j₀) = c at hst hlift ⊢
  generalize (9 : ℤ) ^ (2187 * (2 ^ e * d')) = M at hst hlift ⊢
  rw [show c * M ^ (r + 2 ^ k * z) - Q = (c * M ^ (r + 2 ^ k * z) - c * M ^ r) + (c * M ^ r - Q)
    by ring]
  exact dvd_add hst hlift

end CollatzConjecture.DyadicPowerLift
