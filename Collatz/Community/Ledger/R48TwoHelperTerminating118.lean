import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # A two-helper terminating example on the 118 cylinder r = 48

Source n-ff07ecdd22. For every `t`, with
`C = 118 + 288 (48 + 4096 t) = 13942 + 1179648 t`, `D = 24787 + 2097152 t`,
`E = 11764 + 995328 t` (`E ≡ 244 mod 576`):

* `T^9 D = T^5 C = 11765 + 995328 t`;
* `T^12 (9D − 1) = T^3 E = 4412 + 373248 t`;
* `T^4 (9E − 1) = T^9 (9C − 1) = 59555 + 5038848 t`.

So `C`, `D`, `E` form a closed contact chain `C – D – (9D−1) – E – (9E−1) – (9C−1)`
(`chain`): for invariant `P`, the callbacks of `D` and `E` give that of `C`.
The census fractions and the Paid/price link are not part of this file. -/

namespace CollatzConjecture.R48TwoHelperTerminating118

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem C_form (t : ℕ) : 118 + 288 * (48 + 4096 * t) = 13942 + 1179648 * t := by ring

theorem E_mod (t : ℕ) : (11764 + 995328 * t) % 576 = 244 := by omega

theorem contact_DC (t : ℕ) :
    shortcutStep^[9] (24787 + 2097152 * t) = 11765 + 995328 * t ∧
    shortcutStep^[5] (13942 + 1179648 * t) = 11765 + 995328 * t := by
  constructor
  · rw [show 24787 + 2097152 * t = 24787 + 2 ^ 9 * (4096 * t) by ring]
    exact reach (by decide) (by decide) t
  · rw [show 13942 + 1179648 * t = 13942 + 2 ^ 5 * (36864 * t) by ring]
    exact reach (by decide) (by decide) t

theorem contact_DE (t : ℕ) :
    shortcutStep^[12] (9 * (24787 + 2097152 * t) - 1) = 4412 + 373248 * t ∧
    shortcutStep^[3] (11764 + 995328 * t) = 4412 + 373248 * t := by
  constructor
  · rw [show 9 * (24787 + 2097152 * t) - 1 = 223082 + 2 ^ 12 * (4608 * t) by omega]
    exact reach (by decide) (by decide) t
  · rw [show 11764 + 995328 * t = 11764 + 2 ^ 3 * (124416 * t) by ring]
    exact reach (by decide) (by decide) t

theorem contact_EC (t : ℕ) :
    shortcutStep^[4] (9 * (11764 + 995328 * t) - 1) = 59555 + 5038848 * t ∧
    shortcutStep^[9] (9 * (13942 + 1179648 * t) - 1) = 59555 + 5038848 * t := by
  constructor
  · rw [show 9 * (11764 + 995328 * t) - 1 = 105875 + 2 ^ 4 * (559872 * t) by omega]
    exact reach (by decide) (by decide) t
  · rw [show 9 * (13942 + 1179648 * t) - 1 = 125477 + 2 ^ 9 * (20736 * t) by omega]
    exact reach (by decide) (by decide) t

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- The two helper callbacks give the callback of `C`. -/
theorem chain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hD : P (24787 + 2097152 * t) ↔ P (9 * (24787 + 2097152 * t) - 1))
    (hE : P (11764 + 995328 * t) ↔ P (9 * (11764 + 995328 * t) - 1)) :
    P (13942 + 1179648 * t) ↔ P (9 * (13942 + 1179648 * t) - 1) := by
  have a1 : P (13942 + 1179648 * t) ↔ P (24787 + 2097152 * t) := by
    rw [inv_iter hp 5 (13942 + 1179648 * t), inv_iter hp 9 (24787 + 2097152 * t),
      (contact_DC t).1, (contact_DC t).2]
  have a2 : P (9 * (24787 + 2097152 * t) - 1) ↔ P (11764 + 995328 * t) := by
    rw [inv_iter hp 12 (9 * (24787 + 2097152 * t) - 1), inv_iter hp 3 (11764 + 995328 * t),
      (contact_DE t).1, (contact_DE t).2]
  have a3 : P (9 * (11764 + 995328 * t) - 1) ↔ P (9 * (13942 + 1179648 * t) - 1) := by
    rw [inv_iter hp 4 (9 * (11764 + 995328 * t) - 1),
      inv_iter hp 9 (9 * (13942 + 1179648 * t) - 1), (contact_EC t).1, (contact_EC t).2]
  exact a1.trans (hD.trans (a2.trans (hE.trans a3)))

#print axioms chain

end CollatzConjecture.R48TwoHelperTerminating118
