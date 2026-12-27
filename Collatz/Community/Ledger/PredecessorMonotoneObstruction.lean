import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # Predecessor orbit-reach identities and the orbit-monotone obstruction

Source n-658edd46e5. Exact affine orbit-reach identities, valid for every `k`:

* `T^2(384157 + 384000k) = 288118 + 288000k`   (253-form → 118)
* `T^2(384337 + 384000k) = 288253 + 288000k`   (145-form → 253)
* `T^4(512209 + 512000k) = 288118 + 288000k`   (145-form → 118)
* `T^5(1024291 + 1024000k) = 288082 + 288000k` (163-form → 82)
* `T^5(1024579 + 1024000k) = 288163 + 288000k` (163-form → 163)
* `T^4(1536436 + 1536000k) = 288082 + 288000k` (244 low-rate → 82)
* `T^5(288163 + 288000k) = 81046 + 81000k`     (163 generic → 118 subform)
* `T^4(288145 + 288000k) = 162082 + 162000k`   (145 generic → 226 subform)

`no_strict_of_reach`: for any orbit-monotone `W` (`W (T x) ≤ W x`), a helper `G` with
`T^t G = F` never satisfies `W G < W F`. So no predecessor edge above can supply the strict
comparison a payment needs. The predecessor census itself is not formalized here. -/

namespace CollatzConjecture.PredecessorMonotoneObstruction

/-- Generic affine reach from a base computation. -/
theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem r253_118 (k : ℕ) : shortcutStep^[2] (384157 + 384000 * k) = 288118 + 288000 * k := by
  rw [show 384157 + 384000 * k = 384157 + 2 ^ 2 * (96000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r145_253 (k : ℕ) : shortcutStep^[2] (384337 + 384000 * k) = 288253 + 288000 * k := by
  rw [show 384337 + 384000 * k = 384337 + 2 ^ 2 * (96000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r145_118 (k : ℕ) : shortcutStep^[4] (512209 + 512000 * k) = 288118 + 288000 * k := by
  rw [show 512209 + 512000 * k = 512209 + 2 ^ 4 * (32000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r163_82 (k : ℕ) : shortcutStep^[5] (1024291 + 1024000 * k) = 288082 + 288000 * k := by
  rw [show 1024291 + 1024000 * k = 1024291 + 2 ^ 5 * (32000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r163_163 (k : ℕ) : shortcutStep^[5] (1024579 + 1024000 * k) = 288163 + 288000 * k := by
  rw [show 1024579 + 1024000 * k = 1024579 + 2 ^ 5 * (32000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r244_82 (k : ℕ) : shortcutStep^[4] (1536436 + 1536000 * k) = 288082 + 288000 * k := by
  rw [show 1536436 + 1536000 * k = 1536436 + 2 ^ 4 * (96000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r163_118sub (k : ℕ) : shortcutStep^[5] (288163 + 288000 * k) = 81046 + 81000 * k := by
  rw [show 288163 + 288000 * k = 288163 + 2 ^ 5 * (9000 * k) by ring]
  exact reach (by decide) (by decide) k

theorem r145_226sub (k : ℕ) : shortcutStep^[4] (288145 + 288000 * k) = 162082 + 162000 * k := by
  rw [show 288145 + 288000 * k = 288145 + 2 ^ 4 * (18000 * k) by ring]
  exact reach (by decide) (by decide) k

/-- An orbit-monotone rank never increases along the orbit. -/
theorem monotone_iterate (W : ℕ → ℕ) (hW : ∀ x, W (shortcutStep x) ≤ W x) (t x : ℕ) :
    W (shortcutStep^[t] x) ≤ W x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply']; exact (hW _).trans (ih x)

/-- A predecessor helper cannot be strictly cheaper than the class it reaches. -/
theorem no_strict_of_reach (W : ℕ → ℕ) (hW : ∀ x, W (shortcutStep x) ≤ W x) {t G F : ℕ}
    (h : shortcutStep^[t] G = F) : ¬ W G < W F := by
  rw [← h]; exact not_lt.mpr (monotone_iterate W hW t G)

/-- The predecessor payments of n-658edd46e5 are impossible for orbit-monotone `W`:
118 by its 253 and 145 helpers, 253 by its 145 helper, 82 by its 163 and 244 helpers,
163 by itself. -/
theorem no_predecessor_payment (W : ℕ → ℕ) (hW : ∀ x, W (shortcutStep x) ≤ W x) (k : ℕ) :
    ¬ W (384157 + 384000 * k) < W (288118 + 288000 * k) ∧
    ¬ W (512209 + 512000 * k) < W (288118 + 288000 * k) ∧
    ¬ W (384337 + 384000 * k) < W (288253 + 288000 * k) ∧
    ¬ W (1024291 + 1024000 * k) < W (288082 + 288000 * k) ∧
    ¬ W (1536436 + 1536000 * k) < W (288082 + 288000 * k) ∧
    ¬ W (1024579 + 1024000 * k) < W (288163 + 288000 * k) :=
  ⟨no_strict_of_reach W hW (r253_118 k), no_strict_of_reach W hW (r145_118 k),
    no_strict_of_reach W hW (r145_253 k), no_strict_of_reach W hW (r163_82 k),
    no_strict_of_reach W hW (r244_82 k), no_strict_of_reach W hW (r163_163 k)⟩

#print axioms no_predecessor_payment

end CollatzConjecture.PredecessorMonotoneObstruction
