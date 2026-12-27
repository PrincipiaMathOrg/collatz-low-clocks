import Collatz.Ledger.MixedResiduesMore

/-!
# No Source return on the variable-step dyadic lift of `7570`

For `d = 7570 + 9·2^j·w` (any `w`), `j ≥ 90` and `1 ≤ k ≤ j - 1`, the shortcut iterate
`T^k(d)` is never `≡ 82 (mod 288)`. Since `7570 ≡ 82 (mod 288)`, `d` itself is a Source point,
but the lift cannot return to Source before clock `j`.

Proof: `T^k(d) = T^k(7570) + slope·9·2^(j-k)·w` (`shortcutIterate_add_pow`).
* If `j - k ≥ 5`, then `T^k(d) ≡ T^k(7570) (mod 32)`, and `T^k(7570) ≢ 18 ≡ 82 (mod 32)` for
  every `k ≥ 1`: a finite check up to `k = 85`, after which the orbit sits in `{1, 2}`.
* If `j - k ≤ 4`, then `k ≥ 86` and `T^k(7570) ∈ {1, 2}`: the value `2` gives `T^k(d) ≡ 2 (mod 9)`,
  while `82 ≡ 1`; the value `1` makes `T^k(d)` odd, while `82` is even.
-/

namespace CollatzConjecture.VariableStepSourceReturn


open Function

theorem iterate_two (n : ℕ) : shortcutStep^[n] 2 = 2 ∨ shortcutStep^[n] 2 = 1 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rcases ih with h | h <;> rw [iterate_succ_apply', h]
    · right; decide
    · left; decide

theorem iterate_7570_tail {k : ℕ} (hk : 85 ≤ k) :
    shortcutStep^[k] 7570 = 2 ∨ shortcutStep^[k] 7570 = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 85 := ⟨k - 85, by omega⟩
  have h85 : shortcutStep^[85] 7570 = 2 := by decide +kernel
  rw [iterate_add_apply, h85]
  exact iterate_two n

/-- `T^k(7570) ≢ 7570 (mod 32)` for `k ≥ 1`, i.e. `v₂(T^k(7570) - 7570) ≤ 4`. -/
theorem iterate_7570_mod_32 {k : ℕ} (hk : 1 ≤ k) : shortcutStep^[k] 7570 % 32 ≠ 18 := by
  rcases lt_or_ge k 85 with h | h
  · have hfin : ∀ k < 85, 1 ≤ k → shortcutStep^[k] 7570 % 32 ≠ 18 := by decide +kernel
    exact hfin k h hk
  · rcases iterate_7570_tail h with h' | h' <;> rw [h'] <;> decide

/-- The variable-step lift `7570 + 9·2^j·w` never returns to `82 (mod 288)` at clocks
`1 ≤ k < j` once `j ≥ 90`. -/
theorem no_source_return {j k : ℕ} (w : ℕ) (hj : 90 ≤ j) (hk : 1 ≤ k) (hkj : k < j) :
    shortcutStep^[k] (7570 + 9 * 2 ^ j * w) % 288 ≠ 82 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
  rw [show 7570 + 9 * 2 ^ (k + m) * w = 7570 + 2 ^ k * (9 * 2 ^ m * w) by rw [pow_add]; ring,
    shortcutIterate_add_pow]
  intro h
  rcases le_or_gt 5 m with h5 | h5
  · obtain ⟨c, hc⟩ : 2 ^ 5 ∣ 2 ^ m := pow_dvd_pow 2 h5
    rw [show shortcutSlope k 7570 * (9 * 2 ^ m * w) = 32 * (shortcutSlope k 7570 * 9 * c * w) by
      rw [hc]; ring] at h
    exact iterate_7570_mod_32 hk (by omega)
  · rcases iterate_7570_tail (show 85 ≤ k by omega) with hx | hx <;> rw [hx] at h
    · rw [show shortcutSlope k 7570 * (9 * 2 ^ m * w) = 9 * (shortcutSlope k 7570 * 2 ^ m * w) by
        ring] at h
      omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [show shortcutSlope k 7570 * (9 * 2 ^ (m' + 1) * w) =
        2 * (shortcutSlope k 7570 * 9 * 2 ^ m' * w) by ring] at h
      omega

end CollatzConjecture.VariableStepSourceReturn
