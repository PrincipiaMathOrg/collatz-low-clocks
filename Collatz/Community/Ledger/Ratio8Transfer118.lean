import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # The ratio-8 non-circular 118 transfer

Source: lean task lean-7a6f9d27b207. For every `k`, with `D = 2304946 + 2304000 k`
(`D ≡ 82 mod 288`) and `C = 288118 + 288000 k` (the 118 class), slope ratio `2304000/288000 = 8`:

* `T^11 D = T^8 C = 91163 + 91125 k`;
* `T^9 (9D − 1) = T^6 (9C − 1) = 1093949 + 1093500 k`;
* `transfer`: for every `shortcutStep`-invariant `P`, the callbacks of `D` and `C` are equivalent;
* `rate_gap`: the needed 118 rate `383248` divided by the ratio 8 is `47906 < 16384000`
  (the 82 caller rate). -/

namespace CollatzConjecture.Ratio8Transfer118

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

theorem D_mod (k : ℕ) : (2304946 + 2304000 * k) % 288 = 82 ∧ (288118 + 288000 * k) % 288 = 118 := by
  omega

theorem slope_ratio : 2304000 = 8 * 288000 := by norm_num

theorem contact (k : ℕ) :
    shortcutStep^[11] (2304946 + 2304000 * k) = 91163 + 91125 * k ∧
    shortcutStep^[8] (288118 + 288000 * k) = 91163 + 91125 * k := by
  constructor
  · rw [show 2304946 + 2304000 * k = 2304946 + 2 ^ 11 * (1125 * k) by ring]
    exact reach (by decide) (by decide) k
  · rw [show 288118 + 288000 * k = 288118 + 2 ^ 8 * (1125 * k) by ring]
    exact reach (by decide) (by decide) k

theorem contact9 (k : ℕ) :
    shortcutStep^[9] (9 * (2304946 + 2304000 * k) - 1) = 1093949 + 1093500 * k ∧
    shortcutStep^[6] (9 * (288118 + 288000 * k) - 1) = 1093949 + 1093500 * k := by
  constructor
  · rw [show 9 * (2304946 + 2304000 * k) - 1 = 20744513 + 2 ^ 9 * (40500 * k) by omega]
    exact reach (by decide) (by decide) k
  · rw [show 9 * (288118 + 288000 * k) - 1 = 2593061 + 2 ^ 6 * (40500 * k) by omega]
    exact reach (by decide) (by decide) k

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

theorem transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (2304946 + 2304000 * k) ↔ P (9 * (2304946 + 2304000 * k) - 1)) ↔
    (P (288118 + 288000 * k) ↔ P (9 * (288118 + 288000 * k) - 1)) := by
  rw [inv_iter hp 11 (2304946 + 2304000 * k), inv_iter hp 9 (9 * (2304946 + 2304000 * k) - 1),
    inv_iter hp 8 (288118 + 288000 * k), inv_iter hp 6 (9 * (288118 + 288000 * k) - 1),
    (contact k).1, (contact k).2, (contact9 k).1, (contact9 k).2]

theorem rate_gap : 383248 / 8 = 47906 ∧ 47906 < 16384000 := by norm_num

#print axioms transfer

end CollatzConjecture.Ratio8Transfer118
