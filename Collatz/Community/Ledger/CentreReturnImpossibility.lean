import Mathlib.Tactic

namespace CollatzConjecture.CentreReturnImpossibility

private theorem two_pow_mod_three : ∀ a : ℕ, 2 ^ a % 3 = 1 ∨ 2 ^ a % 3 = 2 := by
  intro a
  induction a with
  | zero => left; norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- Centre-return impossibility, integrality form: no parity word
fixes `-p / 3` with `3 ∤ p`.  For a word with `k ≥ 1` odd steps,
total halvings `s`, and word numerator `N` (the `K_w` of the part
goal), the affine word map is `x ↦ (3^k x + N) / 2^s`; fixing
`x = -p / 3` is exactly the integer equation
`3 * N = p * (3 ^ k - 2 ^ s)`, which is impossible mod `3`:
the left side is `0`, while `p % 3 ∈ {1, 2}` and
`(3^k - 2^s) % 3 ∈ {1, 2}`. -/
theorem no_word_fixes_centre {N k s : ℕ} (hk : 1 ≤ k)
    {p : ℤ} (hp : ¬ (3 : ℤ) ∣ p)
    (hfix : 3 * (N : ℤ) = p * (3 ^ k - 2 ^ s)) :
    False := by
  have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have h3k : ((3 : ℤ) ^ k) % 3 = 0 := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, by omega⟩
    rw [ht, pow_succ, mul_comm]
    exact Int.mul_emod_right _ _
  have h2 : ((2 : ℤ) ^ s) % 3 = 1 ∨ ((2 : ℤ) ^ s) % 3 = 2 := by
    rcases two_pow_mod_three s with h | h
    · left
      have h' : ((2 ^ s : ℕ) : ℤ) % 3 = 1 := by exact_mod_cast h
      push_cast at h'
      exact h'
    · right
      have h' : ((2 ^ s : ℕ) : ℤ) % 3 = 2 := by exact_mod_cast h
      push_cast at h'
      exact h'
  have hmod := congrArg (fun x : ℤ => x % 3) hfix
  have hL : (3 * (N : ℤ)) % 3 = 0 := Int.mul_emod_right _ _
  rw [hL] at hmod
  conv_rhs at hmod => rw [Int.mul_emod, Int.sub_emod, h3k]
  rcases hp' with hp' | hp' <;> rcases h2 with h2 | h2 <;> rw [hp', h2] at hmod <;> norm_num at hmod

end CollatzConjecture.CentreReturnImpossibility
