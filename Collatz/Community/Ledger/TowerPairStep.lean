import Mathlib
import Collatz.Community.Ledger.TowerPairSibling
import Collatz.Community.Ledger.UnequalClockAgreement
import Collatz.Community.Ledger.LowerCash150

/-!
# Step from a cashed sibling (n-375b7a9257, Theorem, at h ≥ 230)

For `B = 10 + 144k`, `17 + 243k = 2^h w`, and a sibling `U = 2^a w - 1` with `a + δ = h + 2`,
`δ ≥ 21`: `196609 · U ≤ B` (`sibling_cash`, Lemma 2 of the note: `27·196609 ≤ 2^(δ+2)`).
If the pair chain from `(δ, 3^δ - 1)` is absorbed in `b` steps, then `9B - 1` meets `U`
(`upper_meets`), and with the lower payment `196609 · T^150 B ≤ B` (`LowerCash150`, h ≥ 230)
every shortcut-invariant `P` agreeing with `P 1` below `B` has `P B ↔ P (9B-1)` (`step_sibling`).
Valid at every height `h ≥ 230`.
-/

namespace CollatzConjecture.TowerPairStep

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.TowerPairChain

theorem sibling_cash {h w k a δ : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hδ : 21 ≤ δ) (hE : a + δ = h + 2) : 196609 * (2 ^ a * w - 1) ≤ 10 + 144 * k := by
  have hpow : 2 ^ (h + 4) = 2 ^ a * 2 ^ (δ + 2) := by rw [← pow_add]; congr 1; omega
  have h23 : 8388608 ≤ 2 ^ (δ + 2) := by
    calc 8388608 = 2 ^ 23 := by norm_num
      _ ≤ 2 ^ (δ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e16 : 2 ^ (h + 4) * w = 16 * (2 ^ h * w) := by rw [pow_add]; ring
  have hA : 1 ≤ 2 ^ a * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hAQ : 2 ^ (h + 4) * w = (2 ^ a * w) * 2 ^ (δ + 2) := by rw [hpow]; ring
  have hle : (2 ^ a * w) * 8388608 ≤ (2 ^ a * w) * 2 ^ (δ + 2) := Nat.mul_le_mul_left _ h23
  generalize 2 ^ a * w = A at hA hAQ hle ⊢
  generalize 2 ^ (δ + 2) = Q at hAQ hle
  generalize 2 ^ (h + 4) * w = M at e16 hAQ
  generalize 2 ^ h * w = v at e16 hv
  generalize A * Q = AQ at hAQ hle
  omega

theorem upper_meets {h w k a δ b : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (ha : 1 ≤ a) (hδ : 1 ≤ δ) (hE : a + δ = h + 2)
    (habs : (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0)) :
    shortcutStep^[2 + (h + 2) + b] (89 + 1296 * k) = shortcutStep^[a + b] (2 ^ a * w - 1) := by
  obtain ⟨e, -, -⟩ := TowerPairSibling.tower_jump_sibling hw hv ha hδ hE habs
  rw [← e, show 4 + (h + 2) + b = (2 + (h + 2) + b) + 2 by omega,
    Function.iterate_add_apply shortcutStep (2 + (h + 2) + b) 2,
    ← UnequalClockBothPaid.T_eq, UnequalClockDrops.two_steps]

/-- **Agreement step at every height `h ≥ 230` on an absorbed class of a cashed sibling.** -/
theorem step_sibling {h w k a δ b : ℕ} (hh : 230 ≤ h) (hw : 0 < w)
    (hv : 2 ^ h * w = 17 + 243 * k) (ha : 1 ≤ a) (hδ : 21 ≤ δ) (hE : a + δ = h + 2)
    (habs : (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0)) :
    196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
    196609 * (2 ^ a * w - 1) ≤ 10 + 144 * k ∧
    shortcutStep^[2 + (h + 2) + b] (9 * (10 + 144 * k) - 1) =
      shortcutStep^[a + b] (2 ^ a * w - 1) ∧
    ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
      (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  have low : 196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k := by
    apply LowerCash150.lower_cash
    rw [← hv]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hh) w
  have cash := sibling_cash hw hv hδ hE
  have meet := upper_meets hw hv ha (by omega) hE habs
  have e9 : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega
  rw [e9]
  refine ⟨low, cash, meet, fun {P} hp below => ?_⟩
  have hU : 0 < 2 ^ a * w - 1 := by
    have : 2 ≤ 2 ^ a * w := by
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      exact le_trans this (Nat.le_mul_of_pos_right _ hw)
    omega
  have p1 := UnequalClockAgreement.paid_agrees hp below (by omega : 0 < 10 + 144 * k)
    (Or.inr ⟨low, by omega⟩)
  have p2 : P (2 ^ a * w - 1) ↔ P 1 := below _ hU (by omega)
  have p3 : P (89 + 1296 * k) ↔ P (2 ^ a * w - 1) := by
    rw [UnequalClockAgreement.iter_iff hp (2 + (h + 2) + b) (89 + 1296 * k), meet]
    exact (UnequalClockAgreement.iter_iff hp (a + b) _).symm
  exact p1.trans (p3.trans p2).symm

end CollatzConjecture.TowerPairStep
