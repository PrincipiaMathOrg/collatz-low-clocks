import Mathlib

/-!
# Septuple-chain mod-9 vanishing

For `B_k = 3^(k+1) * 8606749521 - 2^(33+k)` (`k ≥ 0`): the first term
is divisible by `9` (since `8606749521 = 3 * 2868916507`), so
`B_k ≡ -2^(33+k) (mod 9)`. Moreover, when `q ≡ k (mod 6)`,
`9 ∣ B_k - 2^q`, hence if `(B_k - 2^q) / 3` is the parent then it is
divisible by `3`. This kills one third of admissible channels in the
septuple-chain family feeding the e=0 join exclusion.

Existence/reduction only: `m(B_k) = 7` for all `k` is not claimed,
the BOf max bound is not formalized here, and neither open step is
discharged.
-/

namespace CollatzConjecture.SeptupleChainMod9

theorem nine_dvd_first_term (k : ℕ) :
    (9 : ℤ) ∣ 3 ^ (k + 1) * 8606749521 := by
  use 3 ^ k * 2868916507
  ring

theorem Bk_mod9 (k : ℕ) :
    (3 ^ (k + 1) * 8606749521 - 2 ^ (33 + k) : ℤ) % 9
      = (-(2 ^ (33 + k) : ℤ)) % 9 := by
  have h := nine_dvd_first_term k
  omega

theorem nine_dvd_pow_add (k : ℕ) :
    (9 : ℤ) ∣ 2 ^ (33 + k) + 2 ^ k := by
  use 2 ^ k * 954437177
  rw [pow_add]
  ring

theorem nine_dvd_pow_sub_of_modEq {k q : ℕ} (h : q % 6 = k % 6) :
    (9 : ℤ) ∣ 2 ^ q - 2 ^ k := by
  by_cases hle : k ≤ q
  · obtain ⟨t, ht⟩ : ∃ t, q = k + 6 * t := by
      use (q - k) / 6
      omega
    subst ht
    have hdvd : (9 : ℤ) ∣ (64 : ℤ) ^ t - 1 := by
      have h63 : (64 : ℤ) - 1 ∣ 64 ^ t - 1 ^ t :=
        sub_dvd_pow_sub_pow 64 1 t
      norm_num at h63 ⊢
      exact dvd_trans (by norm_num) h63
    obtain ⟨m, hm⟩ := hdvd
    use 2 ^ k * m
    rw [pow_add, pow_mul]
    norm_num
    linear_combination (2 : ℤ) ^ k * hm
  · have hlt : q < k := by omega
    obtain ⟨t, ht⟩ : ∃ t, k = q + 6 * t := by
      use (k - q) / 6
      omega
    subst ht
    have hdvd : (9 : ℤ) ∣ (64 : ℤ) ^ t - 1 := by
      have h63 : (64 : ℤ) - 1 ∣ 64 ^ t - 1 ^ t :=
        sub_dvd_pow_sub_pow 64 1 t
      norm_num at h63 ⊢
      exact dvd_trans (by norm_num) h63
    obtain ⟨m, hm⟩ := hdvd
    use -(2 ^ q * m)
    have e : (2 : ℤ) ^ (q + 6 * t) = 2 ^ q * 64 ^ t := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e]
    linear_combination -(2 : ℤ) ^ q * hm

theorem nine_dvd_Bk_sub_pow {k q : ℕ} (h : q % 6 = k % 6) :
    (9 : ℤ) ∣ (3 ^ (k + 1) * 8606749521 - 2 ^ (33 + k)) - 2 ^ q := by
  have h1 := nine_dvd_first_term k
  have h2 := nine_dvd_pow_add k
  have h3 := nine_dvd_pow_sub_of_modEq h
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  use a - b - c
  linarith

theorem parent_dvd_three {k q : ℕ} (h : q % 6 = k % 6) :
    (3 : ℤ) ∣ ((3 ^ (k + 1) * 8606749521 - 2 ^ (33 + k)) - 2 ^ q) / 3 := by
  obtain ⟨m, hm⟩ := nine_dvd_Bk_sub_pow h
  use m
  rw [hm]
  ring_nf
  omega

end CollatzConjecture.SeptupleChainMod9
