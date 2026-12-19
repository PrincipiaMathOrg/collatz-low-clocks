import Mathlib

set_option maxRecDepth 10000

namespace CycleLoopSeedBound

/-- Shortcut Collatz step: halve if even, `(3x+1)/2` if odd. -/
def shortcutStep (x : ℕ) : ℕ := if Even x then x / 2 else (3 * x + 1) / 2

theorem le_two_mul_shortcutStep (x : ℕ) : x ≤ 2 * shortcutStep x := by
  unfold shortcutStep
  by_cases h : Even x
  · rw [ite_eq_left h]
    obtain ⟨k, hk⟩ := h
    have : x / 2 = k := by omega
    omega
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h
    have : (3 * x + 1) / 2 = 3 * k + 2 := by omega
    omega

theorem le_pow_mul_iterate (j b : ℕ) :
    b ≤ 2 ^ j * shortcutStep^[j] b := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have h1 : b ≤ 2 * shortcutStep b := le_two_mul_shortcutStep b
    have h2 := ih (b := shortcutStep b)
    rw [Function.iterate_succ_apply]
    calc b ≤ 2 * shortcutStep b := h1
      _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep b)) := by
          exact Nat.mul_le_mul_left 2 h2
      _ = 2 ^ (j + 1) * shortcutStep^[j] (shortcutStep b) := by ring

theorem seed_le_of_iterate_le_two {j b : ℕ}
    (h : shortcutStep^[j] b ≤ 2) : b ≤ 2 ^ (j + 1) := by
  calc b ≤ 2 ^ j * shortcutStep^[j] b := le_pow_mul_iterate j b
    _ ≤ 2 ^ j * 2 := Nat.mul_le_mul_left _ h
    _ = 2 ^ (j + 1) := by ring

/-- Sharp integer form of the `a / h ≤ 1 / 3456` corollary: in fact
`5184 * a + 1474 ≤ h`, which implies `3456 * a ≤ h`. -/
theorem corollary_sharp {a h j t : ℕ} (ht : 1 ≤ t)
    (hh : h = a + 2 ^ (j + 2) * t)
    (hseed : 9 * (82 + 288 * a) - 1 ≤ 2 ^ (j + 1)) :
    5184 * a + 1474 ≤ h := by
  have h1 : 737 + 2592 * a ≤ 2 ^ (j + 1) := by omega
  have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
  have h3 : 2 ^ (j + 2) ≤ 2 ^ (j + 2) * t :=
    Nat.le_mul_of_pos_right _ ht
  omega

theorem corollary_3456 {a h j t : ℕ} (ht : 1 ≤ t)
    (hh : h = a + 2 ^ (j + 2) * t)
    (hseed : 9 * (82 + 288 * a) - 1 ≤ 2 ^ (j + 1)) :
    3456 * a ≤ h := by
  have := corollary_sharp ht hh hseed
  omega

theorem helper_parity (idx : ℕ) :
    (82 + 288 * idx) % 576 = 82 ↔ Even idx := by
  constructor
  · intro h
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
    rw [hk] at h
    have : (82 + 288 * (2 * k + 1)) % 576 = 370 := by
      have heq : 82 + 288 * (2 * k + 1) = 576 * k + 370 := by ring
      rw [heq]
      omega
    omega
  · intro h
    obtain ⟨k, hk⟩ := h
    have heq : 82 + 288 * idx = 576 * k + 82 := by omega
    rw [heq]
    omega

end CycleLoopSeedBound

#print axioms CycleLoopSeedBound.seed_le_of_iterate_le_two
#print axioms CycleLoopSeedBound.corollary_sharp
#print axioms CycleLoopSeedBound.helper_parity
