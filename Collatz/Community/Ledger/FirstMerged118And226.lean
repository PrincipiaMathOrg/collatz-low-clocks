import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # First merged cylinders for the 118 and 226 parents

Source n-7341de450b. Both arms of the parent merge, so the callback holds at any rank:

* `c = 118 + 288 (61 + 64 t)`: `T^11 c = T^11 (9c − 1) = 2099 + 2187 t`;
* `c = 226 + 288 (228 + 256 t)`: `T^13 c = T^13 (9c − 1) = 1955 + 2187 t`.

`paid118`, `paid226`: `P c ↔ P (9c − 1)` for every `shortcutStep`-invariant `P`. -/

namespace CollatzConjecture.FirstMerged118And226

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem merge118 (t : ℕ) :
    shortcutStep^[11] (118 + 288 * (61 + 64 * t)) = 2099 + 2187 * t ∧
    shortcutStep^[11] (9 * (118 + 288 * (61 + 64 * t)) - 1) = 2099 + 2187 * t := by
  constructor
  · rw [show 118 + 288 * (61 + 64 * t) = 17686 + 2 ^ 11 * (9 * t) by ring]
    exact reach (by decide) (by decide) t
  · rw [show 9 * (118 + 288 * (61 + 64 * t)) - 1 = 159173 + 2 ^ 11 * (81 * t) by omega]
    exact reach (by decide) (by decide) t

theorem merge226 (t : ℕ) :
    shortcutStep^[13] (226 + 288 * (228 + 256 * t)) = 1955 + 2187 * t ∧
    shortcutStep^[13] (9 * (226 + 288 * (228 + 256 * t)) - 1) = 1955 + 2187 * t := by
  constructor
  · rw [show 226 + 288 * (228 + 256 * t) = 65890 + 2 ^ 13 * (9 * t) by ring]
    exact reach (by decide) (by decide) t
  · rw [show 9 * (226 + 288 * (228 + 256 * t)) - 1 = 593009 + 2 ^ 13 * (81 * t) by omega]
    exact reach (by decide) (by decide) t

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

theorem paid118 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (118 + 288 * (61 + 64 * t)) ↔ P (9 * (118 + 288 * (61 + 64 * t)) - 1) := by
  rw [inv_iter hp 11 (118 + 288 * (61 + 64 * t)), inv_iter hp 11 (9 * (118 + 288 * (61 + 64 * t)) - 1),
    (merge118 t).1, (merge118 t).2]

theorem paid226 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (226 + 288 * (228 + 256 * t)) ↔ P (9 * (226 + 288 * (228 + 256 * t)) - 1) := by
  rw [inv_iter hp 13 (226 + 288 * (228 + 256 * t)),
    inv_iter hp 13 (9 * (226 + 288 * (228 + 256 * t)) - 1), (merge226 t).1, (merge226 t).2]

#print axioms paid118
#print axioms paid226

end CollatzConjecture.FirstMerged118And226
