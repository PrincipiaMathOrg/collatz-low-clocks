import Mathlib
import Collatz.Community.Ledger.OddRunValuation

/-! # The `4x + 1` chain merges with its root

For odd `x`, the shortcut map `T` satisfies `T^3 (4x+1) = T x`: the orbits of `x` and `4x+1`
merge after one and three steps.  Iterating, the chain `c_0 = b`, `c_{k+1} = 4 c_k + 1`
(so `3 c_k + 1 = 4^k (3b+1)`) satisfies `T^(2k+1) c_k = T b` for odd `b`.  This is the
`b` / `4b+1` pairing of the two-branch steer (n-a3364890cb). -/

namespace CollatzConjecture
namespace FourXPlusOneChain


open OddRunValuation

theorem shortcut_even {z : ℕ} (hz : z % 2 = 0) : shortcutStep z = z / 2 := by
  simp [shortcutStep, Nat.even_iff, hz]

/-- `T^3 (4x+1) = T x` for odd `x`. -/
theorem three_steps {x : ℕ} (hx : Odd x) : shortcutStep^[3] (4 * x + 1) = shortcutStep x := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : shortcutStep (4 * (2 * k + 1) + 1) = 12 * k + 8 := by
    rw [shortcut_odd ⟨4 * k + 2, by ring⟩]; omega
  have h2 : shortcutStep (12 * k + 8) = 6 * k + 4 := by
    rw [shortcut_even (by omega)]; omega
  have h3 : shortcutStep (6 * k + 4) = 3 * k + 2 := by
    rw [shortcut_even (by omega)]; omega
  have h4 : shortcutStep (2 * k + 1) = 3 * k + 2 := by
    rw [shortcut_odd ⟨k, rfl⟩]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [h1, h2, h3, h4]

/-- The chain `c_0 = b`, `c_{k+1} = 4 c_k + 1`. -/
def c (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 => 4 * c b k + 1

theorem three_mul_c_add_one (b : ℕ) : ∀ k, 3 * c b k + 1 = 4 ^ k * (3 * b + 1)
  | 0 => by simp [c]
  | k + 1 => by
    have ih := three_mul_c_add_one b k
    have e : 3 * (4 * c b k + 1) + 1 = 4 * (3 * c b k + 1) := by ring
    simp only [c]
    rw [e, ih]; ring

theorem c_odd {b : ℕ} (hb : Odd b) : ∀ k, Odd (c b k)
  | 0 => hb
  | k + 1 => ⟨2 * c b k, by simp only [c]; ring⟩

/-- **Chain merge.** For odd `b`, `T^(2k+1) c_k = T b`. -/
theorem iterate_c {b : ℕ} (hb : Odd b) : ∀ k, shortcutStep^[2 * k + 1] (c b k) = shortcutStep b
  | 0 => by simp [c]
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, Function.iterate_add_apply]
    simp only [c]
    rw [three_steps (c_odd hb k), ← Function.iterate_succ_apply]
    exact iterate_c hb k

end FourXPlusOneChain
end CollatzConjecture
