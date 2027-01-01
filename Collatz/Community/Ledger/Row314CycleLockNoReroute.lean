import Collatz.Community.Ledger.Row314HeavyEscape

/-! A heavy parity block that no comparison touches.

The 2-adic integer cycle `-5 → -7 → -10 → -5` of `shortcutStep` has parity word `110`
(odd density 2/3, linear growth 9/8 per block). A natural number `x` with `x ≡ -5 (mod 81)`
and `2^(3n) ∣ x+5` follows `(110)^n` and stays locked mod 81 to the cycle, so for every
`k < 3n` the value `T^k x` is `76`, `74` or `71` mod 81. In particular it is never `8 mod 81`
(so it is never `9c-1` with `c ≡ 1 mod 9`) and never `1 mod 9` (so it is never a helper `c`):
no comparison `c ~ 9c-1`, of any price, is incident to the first `3n` orbit points. -/

namespace CollatzConjecture.Row314CycleLockNoReroute
open Function

private theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x/2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3*x+1)/2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem block {x : ℕ} (h81 : x % 81 = 76) (h8 : (x+5) % 8 = 0) :
    shortcutStep x % 81 = 74 ∧ shortcutStep^[2] x % 81 = 71 ∧
    shortcutStep^[3] x % 81 = 76 ∧ 8 * (shortcutStep^[3] x + 5) = 9 * (x + 5) := by
  have e1 : shortcutStep x = (3*x+1)/2 := step_odd (by omega)
  have e2 : shortcutStep ((3*x+1)/2) = (3*((3*x+1)/2)+1)/2 := step_odd (by omega)
  have e3 : shortcutStep ((3*((3*x+1)/2)+1)/2) = (3*((3*x+1)/2)+1)/2/2 := step_even (by omega)
  have i2 : shortcutStep^[2] x = shortcutStep (shortcutStep x) := rfl
  have i3 : shortcutStep^[3] x = shortcutStep (shortcutStep (shortcutStep x)) := rfl
  rw [i2, i3, e1, e2, e3]
  omega

theorem lock (n : ℕ) : ∀ x, x % 81 = 76 → 2^(3*n) ∣ x+5 → ∀ k < 3*n,
    shortcutStep^[k] x % 81 = 76 ∨ shortcutStep^[k] x % 81 = 74 ∨ shortcutStep^[k] x % 81 = 71 := by
  induction n with
  | zero => intro x _ _ k hk; omega
  | succ n ih =>
    intro x h81 hd k hk
    have d8 : 8 ∣ 2^(3*(n+1)) :=
      ⟨2^(3*n), by rw [show 3*(n+1) = 3 + 3*n by ring, pow_add]; norm_num⟩
    have h8 : (x+5) % 8 = 0 := Nat.mod_eq_zero_of_dvd (d8.trans hd)
    obtain ⟨b1,b2,b3,b4⟩ := block h81 h8
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl|rfl|rfl|big
    · exact .inl h81
    · exact .inr (.inl b1)
    · exact .inr (.inr b2)
    · obtain ⟨t, ht⟩ := hd
      have dy : 2^(3*n) ∣ shortcutStep^[3] x + 5 := by
        refine ⟨9*t, ?_⟩
        have p : 2^(3*(n+1)) = 8 * 2^(3*n) := by
          rw [show 3*(n+1) = 3 + 3*n by ring, pow_add]; norm_num
        rw [p] at ht
        have : 8 * (shortcutStep^[3] x + 5) = 8 * (2^(3*n) * (9*t)) := by
          rw [b4, ht]; ring
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      have := ih (shortcutStep^[3] x) b3 dy (k-3) (by omega)
      rwa [← iterate_add_apply, show k-3+3 = k by omega] at this

/-- No comparison of any price is incident to the first `3n` orbit points. -/
theorem no_incident (n x : ℕ) (h81 : x % 81 = 76) (hd : 2^(3*n) ∣ x+5) :
    ∀ k < 3*n, shortcutStep^[k] x % 81 ≠ 8 ∧ shortcutStep^[k] x % 9 ≠ 1 := by
  intro k hk
  rcases lock n x h81 hd k hk with h|h|h <;> omega

#print axioms block
#print axioms lock
#print axioms no_incident
end CollatzConjecture.Row314CycleLockNoReroute
