import Mathlib

/-!
# `H H R(j+1) D Oi` simulates `R j` on `4 ∣ y`, `3 ∤ y`

Ops: `H x = x/2`, `R k x = 1 + 3^k x` (`3 ∤ x`), `D x = 2x`, `Oi x = (2x-1)/3` (`x ≡ 2 mod 3`).
For `y = 4w`, `3 ∤ w`: `H H` gives `w`, `R(j+1)` gives `1 + 3^(j+1) w`, `D` gives
`2 + 2·3^(j+1) w ≡ 2 mod 3`, and `Oi` gives `1 + 3^j y`. A label `P` that is preserved by
halving (`P (2n) ↔ P n`) and by the odd step (`P x ↔ P (1+3x)`, `x` odd), and recovered
at `R k` for `k ≥ s` (`PowerRayTernary.Recovery P s`, restated here verbatim), satisfies
`P (1 + 3^j y) ↔ P y` whenever `s ≤ j+1`. For `P = ReachesOne` the two preservation
hypotheses are `PowerBoundaryQuartet.halves invariant` and `PowerRayTernary.oddStep
invariant`. Instances: `j = 5` (`R6`, `1 + 243y`, Recovery 6), `j = 6` (`R7`, `1 + 729y`,
Recovery 7).
-/

namespace CollatzConjecture.HHRDOiSimulation

/-- `PowerRayTernary.Recovery`, verbatim. -/
def Recovery (P : ℕ → Prop) (s : ℕ) :=
    ∀ j, s ≤ j → ∀ x, x%3≠0 → (P (1+3^j*x) ↔ P x)

/-- The ops compose: `Oi (D (R(j+1) (H (H y)))) = 1 + 3^j y`, and the `R(j+1)` and `Oi`
side conditions hold, for `4 ∣ y`, `3 ∤ y`. -/
theorem composition {j y : ℕ} (h4 : y % 4 = 0) (h3 : y % 3 ≠ 0) :
    y / 2 / 2 % 3 ≠ 0 ∧ 2 * (1 + 3 ^ (j + 1) * (y / 2 / 2)) % 3 = 2 ∧
      (2 * (2 * (1 + 3 ^ (j + 1) * (y / 2 / 2))) - 1) / 3 = 1 + 3 ^ j * y := by
  obtain ⟨w, rfl⟩ : ∃ w, y = 4 * w := ⟨y / 4, by omega⟩
  have hw : 4 * w / 2 / 2 = w := by omega
  rw [hw, show 3 ^ (j + 1) * w = 3 * (3 ^ j * w) by ring,
    show 3 ^ j * (4 * w) = 4 * (3 ^ j * w) by ring]
  generalize 3 ^ j * w = t
  omega

/-- Label simulation: under `Recovery P s` with `s ≤ j+1`, `P (1 + 3^j y) ↔ P y`. -/
theorem simulate {P : ℕ → Prop} {s j y : ℕ} (halves : ∀ n, P (2 * n) ↔ P n)
    (oddStep : ∀ x, x % 2 = 1 → (P x ↔ P (1 + 3 * x))) (hR : Recovery P s)
    (hs : s ≤ j + 1) (h4 : y % 4 = 0) (h3 : y % 3 ≠ 0) : P (1 + 3 ^ j * y) ↔ P y := by
  obtain ⟨w, rfl⟩ : ∃ w, y = 4 * w := ⟨y / 4, by omega⟩
  have hw : w % 3 ≠ 0 := by omega
  have o : (1 + 3 ^ j * (4 * w)) % 2 = 1 := by
    rw [show 3 ^ j * (4 * w) = 2 * (2 * 3 ^ j * w) by ring]; omega
  rw [oddStep _ o, show 1 + 3 * (1 + 3 ^ j * (4 * w)) = 2 * (2 * (1 + 3 ^ (j + 1) * w)) by
    ring, show 4 * w = 2 * (2 * w) by ring, halves, halves, halves, halves]
  exact hR (j + 1) hs w hw

/-- `H H R6 D Oi` simulates `R5`: under Recovery 6, `P (1 + 243 y) ↔ P y`. -/
theorem r6_simulates_r5 {P : ℕ → Prop} {y : ℕ} (halves : ∀ n, P (2 * n) ↔ P n)
    (oddStep : ∀ x, x % 2 = 1 → (P x ↔ P (1 + 3 * x))) (hR : Recovery P 6)
    (h4 : y % 4 = 0) (h3 : y % 3 ≠ 0) : P (1 + 243 * y) ↔ P y := by
  rw [show (243 : ℕ) = 3 ^ 5 by norm_num]
  exact simulate halves oddStep hR le_rfl h4 h3

/-- `H H R7 D Oi` simulates `R6`: under Recovery 7, `P (1 + 729 y) ↔ P y`. -/
theorem r7_simulates_r6 {P : ℕ → Prop} {y : ℕ} (halves : ∀ n, P (2 * n) ↔ P n)
    (oddStep : ∀ x, x % 2 = 1 → (P x ↔ P (1 + 3 * x))) (hR : Recovery P 7)
    (h4 : y % 4 = 0) (h3 : y % 3 ≠ 0) : P (1 + 729 * y) ↔ P y := by
  rw [show (729 : ℕ) = 3 ^ 6 by norm_num]
  exact simulate halves oddStep hR le_rfl h4 h3

end CollatzConjecture.HHRDOiSimulation
