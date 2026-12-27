import Mathlib
import Collatz.Community.Ledger.StepFailsAtComponentMin
import Collatz.Community.Ledger.TowerPairSibling
import Collatz.Community.Ledger.TowerPairClass

/-!
# Absorbed (2;1,4) ray-0 sources are not component minima (n-402bbeffec, Theorem C input)

For `B = 10 + 144k` with `17 + 243k = 2^h w`, the ray-0 source `4B - 1` is joined
(`StepFailsAtComponentMin.Joined`) to the smaller positive sibling `2^a w - 1` whenever the pair
chain from `(δ, 3^δ - 1)` is absorbed. So `ComponentMin (4B-1)` fails, which is the hypothesis
`min` of `StepFailsAtComponentMin.step_fails_at_ray0_min` (Theorem C): on these parents the
ray-0 obstruction of Theorem C cannot occur. Valid at every height `h`.
-/

namespace CollatzConjecture.TowerPairNotMin

open CollatzConjecture.StepFailsAtComponentMin CollatzConjecture.TowerPairChain

theorem not_min_sibling {h w k a δ b : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (ha : 1 ≤ a) (hδ : 1 ≤ δ) (hE : a + δ = h + 2)
    (habs : (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0)) :
    ¬ ComponentMin (4 * (10 + 144 * k) - 1) := by
  intro hmin
  obtain ⟨e, pos, lt⟩ := TowerPairSibling.tower_jump_sibling hw hv ha hδ hE habs
  have hj : StepFailsAtComponentMin.Joined (4 * (10 + 144 * k) - 1) (2 ^ a * w - 1) := by
    rw [show 4 * (10 + 144 * k) - 1 = 39 + 576 * k by omega]; exact ⟨_, _, e⟩
  have := hmin _ pos hj
  omega

theorem not_min {h w k b : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (habs : (run b (3 ^ (h + 1) * w - 1, 3 ^ (h + 2) * w - 1, 1, 2)).2.2 = (0, 0)) :
    ¬ ComponentMin (4 * (10 + 144 * k) - 1) := by
  intro hmin
  obtain ⟨e, pos, lt⟩ := tower_jump hw hv habs
  have hj : StepFailsAtComponentMin.Joined (4 * (10 + 144 * k) - 1) (2 ^ (h + 1) * w - 1) := by
    rw [show 4 * (10 + 144 * k) - 1 = 39 + 576 * k by omega]; exact ⟨_, _, e⟩
  have := hmin _ pos hj
  omega

/-- One evaluated certificate excludes the component minimum on a whole residue class. -/
theorem not_min_class {b r h w k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h + 1) * w - 1) % 2 ^ b = r)
    (cert : (run b (r, 3 * r + 2, 1, 2)).2.2 = (0, 0)) :
    ¬ ComponentMin (4 * (10 + 144 * k) - 1) := by
  intro hmin
  obtain ⟨e, pos, lt⟩ := TowerPairClass.absorbed_class hw hv hr cert
  have hj : StepFailsAtComponentMin.Joined (4 * (10 + 144 * k) - 1) (2 ^ (h + 1) * w - 1) := by
    rw [show 4 * (10 + 144 * k) - 1 = 39 + 576 * k by omega]; exact ⟨_, _, e⟩
  have := hmin _ pos hj
  omega

/-- The free-fork half: `3^(h+1) w - 1 ≡ 2 (mod 4)`. -/
theorem not_min_free_fork {h w k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h + 1) * w - 1) % 4 = 2) : ¬ ComponentMin (4 * (10 + 144 * k) - 1) :=
  not_min_class (b := 2) (r := 2) hw hv (by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact hr)
    (by decide)

/-- The extra class found at depth 8: `3^(h+1) w - 1 ≡ 184 (mod 256)`. -/
theorem not_min_184 {h w k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h + 1) * w - 1) % 256 = 184) : ¬ ComponentMin (4 * (10 + 144 * k) - 1) :=
  not_min_class (b := 8) (r := 184) hw hv (by rw [show (2 : ℕ) ^ 8 = 256 by norm_num]; exact hr)
    (by decide)

end CollatzConjecture.TowerPairNotMin
