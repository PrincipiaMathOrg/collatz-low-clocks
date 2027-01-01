import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # R = 969 sibling: exact paths on z ≡ 6 and z ≡ 0 mod 16

Source n-e29dcc65a2. `B(z) = 20506315821707026 + 21641687369515008 z`.

* `z = 6 + 16w`: the buyer arms meet directly, `T^44 B = T^44 (9B − 1) = 3311195401019 + 7625597484987 w`
  (`merge6`, `paid6`).
* `z = 16w`: two Interior helpers `H1(z) = 78655438935826727986 + 83010348331692982272 z`,
  `H2(z) = 943865267229920735794 + 996124179980315787264 z` (both `≡ 2098 mod 2304`) with
  `T^41 B = T^64 H1`, `T^25 (9H1 − 1) = T^27 (9H2 − 1)`, `T^69 H2 = T^44 (9B − 1)` (`contacts0`);
  so the callbacks of `H1`, `H2` give that of `B` (`chain0`). Both helpers are below `2^30 B`
  coefficientwise (`price_bound`). Catalogue receipt/price links are not part of this file. -/

namespace CollatzConjecture.R969SiblingExactPaths

set_option maxRecDepth 100000

theorem reach {t a q b n : ℕ} (hb : shortcutStep^[t] a = b) (hs : shortcutSlope t a * q = n)
    (k : ℕ) : shortcutStep^[t] (a + 2 ^ t * (q * k)) = b + n * k := by
  rw [shortcutIterate_add_pow, hb, ← hs, mul_assoc]

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ) :
    P x ↔ P (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact (hp x).trans (ih _)

/-- The buyer `B(z)`. -/
def B (z : ℕ) : ℕ := 20506315821707026 + 21641687369515008 * z
def H1 (z : ℕ) : ℕ := 78655438935826727986 + 83010348331692982272 * z
def H2 (z : ℕ) : ℕ := 943865267229920735794 + 996124179980315787264 * z

theorem merge6 (w : ℕ) :
    shortcutStep^[44] (B (6 + 16 * w)) = 3311195401019 + 7625597484987 * w ∧
    shortcutStep^[44] (9 * B (6 + 16 * w) - 1) = 3311195401019 + 7625597484987 * w := by
  unfold B
  constructor
  · rw [show 20506315821707026 + 21641687369515008 * (6 + 16 * w) =
      150356440038797074 + 2 ^ 44 * (19683 * w) by ring]
    exact reach (by decide) (by decide) w
  · rw [show 9 * (20506315821707026 + 21641687369515008 * (6 + 16 * w)) - 1 =
      1353207960349173665 + 2 ^ 44 * (177147 * w) by omega]
    exact reach (by decide) (by decide) w

theorem paid6 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ) :
    P (B (6 + 16 * w)) ↔ P (9 * B (6 + 16 * w) - 1) := by
  rw [inv_iter hp 44 (B (6 + 16 * w)), inv_iter hp 44 (9 * B (6 + 16 * w) - 1),
    (merge6 w).1, (merge6 w).2]

theorem contacts0 (w : ℕ) :
    (shortcutStep^[41] (B (16 * w)) = 1204256917730 + 20334926626632 * w ∧
      shortcutStep^[64] (H1 (16 * w)) = 1204256917730 + 20334926626632 * w) ∧
    (shortcutStep^[25] (9 * H1 (16 * w) - 1) = 11211828175528413932 + 189321481108517289984 * w ∧
      shortcutStep^[27] (9 * H2 (16 * w) - 1) = 11211828175528413932 + 189321481108517289984 * w) ∧
    (shortcutStep^[69] (H2 (16 * w)) = 1354789032446 + 22876792454961 * w ∧
      shortcutStep^[44] (9 * B (16 * w) - 1) = 1354789032446 + 22876792454961 * w) := by
  unfold B H1 H2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [show 20506315821707026 + 21641687369515008 * (16 * w) =
      20506315821707026 + 2 ^ 41 * (157464 * w) by ring]
    exact reach (by decide) (by decide) w
  · rw [show 78655438935826727986 + 83010348331692982272 * (16 * w) =
      78655438935826727986 + 2 ^ 64 * (72 * w) by ring]
    exact reach (by decide) (by decide) w
  · rw [show 9 * (78655438935826727986 + 83010348331692982272 * (16 * w)) - 1 =
      707898950422440551873 + 2 ^ 25 * (356241767399424 * w) by omega]
    exact reach (by decide) (by decide) w
  · rw [show 9 * (943865267229920735794 + 996124179980315787264 * (16 * w)) - 1 =
      8494787405069286622145 + 2 ^ 27 * (1068725302198272 * w) by omega]
    exact reach (by decide) (by decide) w
  · rw [show 943865267229920735794 + 996124179980315787264 * (16 * w) =
      943865267229920735794 + 2 ^ 69 * (27 * w) by ring]
    exact reach (by decide) (by decide) w
  · rw [show 9 * (20506315821707026 + 21641687369515008 * (16 * w)) - 1 =
      184556842395363233 + 2 ^ 44 * (177147 * w) by omega]
    exact reach (by decide) (by decide) w

/-- The two helper callbacks give the buyer callback on `z ≡ 0 mod 16`. -/
theorem chain0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ)
    (h1 : P (H1 (16 * w)) ↔ P (9 * H1 (16 * w) - 1))
    (h2 : P (H2 (16 * w)) ↔ P (9 * H2 (16 * w) - 1)) :
    P (B (16 * w)) ↔ P (9 * B (16 * w) - 1) := by
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ := contacts0 w
  have a1 : P (B (16 * w)) ↔ P (H1 (16 * w)) := by
    rw [inv_iter hp 41 (B (16 * w)), inv_iter hp 64 (H1 (16 * w)), c1, c2]
  have a2 : P (9 * H1 (16 * w) - 1) ↔ P (9 * H2 (16 * w) - 1) := by
    rw [inv_iter hp 25 (9 * H1 (16 * w) - 1), inv_iter hp 27 (9 * H2 (16 * w) - 1), c3, c4]
  have a3 : P (H2 (16 * w)) ↔ P (9 * B (16 * w) - 1) := by
    rw [inv_iter hp 69 (H2 (16 * w)), inv_iter hp 44 (9 * B (16 * w) - 1), c5, c6]
  exact a1.trans (h1.trans (a2.trans (h2.symm.trans a3)))

theorem helper_residues (z : ℕ) : H1 z % 2304 = 2098 ∧ H2 z % 2304 = 2098 := by
  unfold H1 H2; omega

/-- Both helpers cost below `2^30 B` coefficientwise. -/
theorem price_bound :
    78655438935826727986 < 2 ^ 30 * 20506315821707026 ∧
    83010348331692982272 < 2 ^ 30 * 21641687369515008 ∧
    943865267229920735794 < 2 ^ 30 * 20506315821707026 ∧
    996124179980315787264 < 2 ^ 30 * 21641687369515008 := by
  norm_num

#print axioms chain0
#print axioms paid6

end CollatzConjecture.R969SiblingExactPaths
