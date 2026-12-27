import Collatz.Ledger.MixedResiduesMore

/-! # Lower arm of a merged row-zero source

Setting (project indexing of the row-zero band): a source `B ≥ 1` has upper arm starting at
`4B-1` (bit length `b+3`, horizon `b+3`) and lower arm starting at `B` (horizon `b+1`);
`T = shortcutStep`. A drop means reaching a value `x` with `196609·x ≤ B`.

* `two_step`: the two forced odd source steps, `T²(4B-1) = 9B-1`.
* `lower_of_merged`: **if the two lower-arm offsets `B` and `9B-1` merge by the lower horizon
  (`T^J B = T^J (9B-1)` for some `J ≤ b+1`) and the upper arm drops within `b+3+N` steps, then
  the lower arm drops within `b+1+N` steps** (the same `N` past each horizon). The source must
  be live through the upper horizon (`4B-1 ≤ T^a(4B-1)` for `a ≤ b+3`), so the upper drop
  happens after step `b+3`, i.e. after the two forced steps and the merger; it is then a drop
  of the lower arm two steps earlier.

Role: this is the lower-arm reduction for the drop route toward `noDivergentOrbit`. On merged
sources the lower-arm drop event is implied by the upper-arm drop event, so the lower arm only
has to be controlled on the unmerged survivors. Unconditional: no abc or other hypothesis.
-/

namespace CollatzConjecture.LowerArmOfMerged

/-- Upper arm drops to `≤ B/196609` within `N` post-horizon steps (upper horizon `b+3`). -/
def UpperDrops (N b B : ℕ) : Prop := ∃ j ≤ b + 3 + N, 196609 * shortcutStep^[j] (4*B-1) ≤ B

/-- Lower arm drops to `≤ B/196609` within `N` post-horizon steps (lower horizon `b+1`). -/
def LowerDrops (N b B : ℕ) : Prop := ∃ j ≤ b + 1 + N, 196609 * shortcutStep^[j] B ≤ B

/-- The two lower-arm offsets `B` and `9B-1` merge by the lower horizon `b+1`. -/
def Merged (b B : ℕ) : Prop := ∃ J ≤ b + 1, shortcutStep^[J] B = shortcutStep^[J] (9*B-1)

/-- The two forced source steps: `T²(4B-1) = 9B-1`. -/
theorem two_step {B : ℕ} (hB : 1 ≤ B) : shortcutStep^[2] (4*B-1) = 9*B-1 := by
  have h1 : shortcutStep (4*B-1) = 6*B-1 := by
    unfold shortcutStep
    rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; omega)]
    omega
  have h2 : shortcutStep (6*B-1) = 9*B-1 := by
    unfold shortcutStep
    rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; omega)]
    omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [h1, h2]

/-- **Lower arm of a merged source.** For a source live through the upper horizon, a merger of
the lower-arm offsets by `b+1` turns an upper-arm drop into a lower-arm drop, with the same `N`. -/
theorem lower_of_merged {N b B : ℕ} (hB : 1 ≤ B)
    (hlive : ∀ a ≤ b + 3, 4*B-1 ≤ shortcutStep^[a] (4*B-1))
    (hm : Merged b B) (hu : UpperDrops N b B) : LowerDrops N b B := by
  obtain ⟨j, hj, hdrop⟩ := hu
  obtain ⟨J, hJ, hmJ⟩ := hm
  by_cases hjs : j ≤ b + 3
  · exfalso
    have := hlive j hjs
    omega
  · refine ⟨j - 2, by omega, ?_⟩
    have key : shortcutStep^[j] (4*B-1) = shortcutStep^[j-2] B := by
      calc shortcutStep^[j] (4*B-1)
          = shortcutStep^[(j-2-J) + J] (shortcutStep^[2] (4*B-1)) := by
            rw [← Function.iterate_add_apply]; congr 1; omega
        _ = shortcutStep^[j-2-J] (shortcutStep^[J] (9*B-1)) := by
            rw [two_step hB, Function.iterate_add_apply]
        _ = shortcutStep^[j-2-J] (shortcutStep^[J] B) := by rw [hmJ]
        _ = shortcutStep^[j-2] B := by
            rw [← Function.iterate_add_apply]; congr 1; omega
    rw [← key]; exact hdrop

end CollatzConjecture.LowerArmOfMerged

#print axioms CollatzConjecture.LowerArmOfMerged.two_step
#print axioms CollatzConjecture.LowerArmOfMerged.lower_of_merged
