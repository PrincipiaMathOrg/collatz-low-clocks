import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # The 163 → 118 terminal transfer

Source n-c76aee7323. For `C(k) = 288163 + 288000 k` (residue 163 mod 288) and
`D(k) = 81046 + 81000 k` (`D(0) = 81046 ≡ 118 mod 288`, slope ratio `81000/288000 = 9/32`):

* `T^8 C = T^3 D = 91178 + 91125 k` (`terminal_C`, `terminal_D`), both terminal forms
  (odd slope `91125`);
* `T^8 (9C − 1) = T^3 (9D − 1) = 273530 + 273375 k` (`terminal_9C`, `terminal_9D`);
* `transfer`: for every `shortcutStep`-invariant `P`, `(P C ↔ P (9C−1)) ↔ (P D ↔ P (9D−1))`.
-/

namespace CollatzConjecture.Terminal163To118Transfer

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem terminal_C (k : ℕ) : shortcutStep^[8] (288163 + 288000 * k) = 91178 + 91125 * k := by
  rw [show 288163 + 288000 * k = 288163 + 2 ^ 8 * (1125 * k) by ring]
  exact reach (by decide) (by decide) k

theorem terminal_D (k : ℕ) : shortcutStep^[3] (81046 + 81000 * k) = 91178 + 91125 * k := by
  rw [show 81046 + 81000 * k = 81046 + 2 ^ 3 * (10125 * k) by ring]
  exact reach (by decide) (by decide) k

theorem terminal_9C (k : ℕ) :
    shortcutStep^[8] (9 * (288163 + 288000 * k) - 1) = 273530 + 273375 * k := by
  rw [show 9 * (288163 + 288000 * k) - 1 = 2593466 + 2 ^ 8 * (10125 * k) by omega]
  exact reach (by decide) (by decide) k

theorem terminal_9D (k : ℕ) :
    shortcutStep^[3] (9 * (81046 + 81000 * k) - 1) = 273530 + 273375 * k := by
  rw [show 9 * (81046 + 81000 * k) - 1 = 729413 + 2 ^ 3 * (91125 * k) by omega]
  exact reach (by decide) (by decide) k

theorem residues (k : ℕ) : (288163 + 288000 * k) % 288 = 163 ∧ 81046 % 288 = 118 := by
  omega

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- Both arms meet, so the 163 callback at `C` and the 118 callback at `D` are equivalent. -/
theorem transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (288163 + 288000 * k) ↔ P (9 * (288163 + 288000 * k) - 1)) ↔
    (P (81046 + 81000 * k) ↔ P (9 * (81046 + 81000 * k) - 1)) := by
  rw [inv_iter hp 8 (288163 + 288000 * k), inv_iter hp 8 (9 * (288163 + 288000 * k) - 1),
    inv_iter hp 3 (81046 + 81000 * k), inv_iter hp 3 (9 * (81046 + 81000 * k) - 1),
    terminal_C, terminal_D, terminal_9C, terminal_9D]

#print axioms transfer

end CollatzConjecture.Terminal163To118Transfer
