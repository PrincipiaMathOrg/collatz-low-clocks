import Collatz.Community.Ledger.ForcedPrefixDichotomy

/-!
# Constant-word clock bound and odd-count tracking (n-f2baea3540)

(1) `word_bound`: if `A(z) = A₀ + 2^v·u·z` with `u` odd has the same parity word for the first
`p` shortcut steps for every `z`, then `p ≤ v = v₂(slope)`: at step `v` the coefficient of `z`
is `3^{o}·u`, which is odd, so `z = 0` and `z = 1` differ there.
`donor_word_bound`: for the donor `C(z) = 424 + 576·k·z` restricted to `z = a + M·w`,
`129 ≤ k ≤ 217`, `1 ≤ M ≤ 217`, a constant word has length `p ≤ 19` (`v₂(576kM) ≤ 6+6+7`).

(2) `slope_match`: if `T^p(C₀ + 2^p t z) = T^q(B₀ + 2^q S z)` for all `z`, then
`3^{o_p(C₀)}·t = 3^{o_q(B₀)}·S`, and the odd counts along both progressions are constant
(`ForcedPrefixDichotomy.oddCount_block`), so their difference is constant.
-/

namespace CollatzConjecture.ConstantWordClock

open CollatzConjecture ForcedPrefixDichotomy

theorem word_bound (A0 v u p : ℕ) (hu : Odd u)
    (hconst : ∀ z, ∀ i < p,
      (Even (shortcutStep^[i] (A0 + 2 ^ v * u * z)) ↔ Even (shortcutStep^[i] A0))) :
    p ≤ v := by
  by_contra hc
  have h := hconst 1 v (by omega)
  rw [mul_one, iterate_block] at h
  have hodd : Odd (3 ^ shortcutOddCount v A0 * u) := (Odd.pow (Nat.odd_iff.mpr rfl)).mul hu
  rw [Nat.even_add] at h
  have := Nat.not_even_iff_odd.mpr hodd
  tauto

theorem v2_le_of_range {k e c : ℕ} (hk : k = 2 ^ e * c) (hc : Odd c) (hkpos : 1 ≤ k)
    {B : ℕ} (hB : k < 2 ^ (B + 1)) : e ≤ B := by
  by_contra h
  have h1 : 2 ^ (B + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 1 ≤ c := hc.pos
  have h3 : 2 ^ e ≤ 2 ^ e * c := Nat.le_mul_of_pos_right _ h2
  omega

theorem donor_word_bound (k M a p : ℕ) (hk1 : 129 ≤ k) (hk2 : k ≤ 217) (hM1 : 1 ≤ M)
    (hM2 : M ≤ 217)
    (hconst : ∀ w, ∀ i < p,
      (Even (shortcutStep^[i] (424 + 576 * k * (a + M * w))) ↔
        Even (shortcutStep^[i] (424 + 576 * k * a)))) :
    p ≤ 19 := by
  obtain ⟨e, c, hc, hkc⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  obtain ⟨f, d, hd, hMd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : M ≠ 0)
  have he : e ≤ 6 := by
    by_contra h
    have h7 : 2 ^ 7 ∣ k := by rw [hkc]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) c
    obtain ⟨m, hm⟩ := h7
    norm_num at hm
    omega
  have hf : f ≤ 7 := v2_le_of_range hMd hd (by omega) (lt_of_le_of_lt hM2 (by norm_num))
  have hp := word_bound (424 + 576 * k * a) (6 + e + f) (9 * c * d) p
    ((Odd.mul (Nat.odd_iff.mpr rfl) hc).mul hd) (by
      intro w i hi
      have e1 : 424 + 576 * k * (a + M * w) =
          424 + 576 * k * a + 2 ^ (6 + e + f) * (9 * c * d) * w := by
        rw [hkc, hMd, pow_add, pow_add]; ring
      rw [← e1]
      exact hconst w i hi)
  omega

theorem slope_match (p q C0 B0 t S : ℕ)
    (h : ∀ z, shortcutStep^[p] (C0 + 2 ^ p * (t * z)) = shortcutStep^[q] (B0 + 2 ^ q * (S * z))) :
    3 ^ shortcutOddCount p C0 * t = 3 ^ shortcutOddCount q B0 * S ∧
      ∀ z, shortcutOddCount p (C0 + 2 ^ p * (t * z)) = shortcutOddCount p C0 ∧
        shortcutOddCount q (B0 + 2 ^ q * (S * z)) = shortcutOddCount q B0 := by
  refine ⟨?_, fun z => ⟨oddCount_block _ _ _, oddCount_block _ _ _⟩⟩
  have h0 := h 0
  have h1 := h 1
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  rw [iterate_block, iterate_block, h0] at h1
  exact Nat.add_left_cancel h1

end CollatzConjecture.ConstantWordClock
