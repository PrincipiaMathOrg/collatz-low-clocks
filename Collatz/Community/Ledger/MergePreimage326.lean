import Mathlib

namespace CollatzConjecture.MergePreimage326

/-!
Merge-preimage lemma for the (3,26) pair kernel (lean-7791eab36365).

State `(o, o', e)` with `g = 3 + o' - o`. One step chooses a feasible
branch `(a, b)`: if `e` is even, `(a, b) ∈ {(0,0), (1,1)}`; if `e` is
odd, `(a, b) ∈ {(1,0), (0,1)}`. The next gap is `g' = g + b - a`, and
the next `e` coordinate is `e' = num / 2` where `num` is given by the
validated step formulas of findings note n-a4582954ea:

- `g = 0, g' = -1`: `num = -3e + 1`;
- `g = -1, g' = 0`: `num = 1 - e`;
- `g, g' ≥ 0`: `num = 3^b * e + b - a * 3^g'`;
- `g, g' < 0`: `num = 3^a * e + a - b * 3^(-g')`.

Theorem (n-a4582954ea, proved by cases there): from an unmerged state
(`¬(g = 0 ∧ e = 0)`), the next state is merged (`g' = 0 ∧ e' = 0`) iff
`((g, e) = (1, 1)` with branch `(1, 0))` or `((g, e) = (-1, 1)` with
branch `(0, 1))`.

Note on the interface: the goal asks to build on `DyadicPotential.lean`
"if it holds the e-step". That file's exact step definition is not
readable from this worker, so the step is transcribed here directly
from the formulas in n-a4582954ea (the proof source named by the
goal). If `DyadicPotential` defines the step differently, this file's
`numE` should be replaced by that definition; the case analysis is
unchanged.
-/

/-- Feasible one-step branches of the (3,26) pair kernel: parity of `e`
determines the allowed `(a, b)`. -/
def Feasible (e a b : ℤ) : Prop :=
  (Even e ∧ ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1))) ∨
  (Odd e ∧ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)))

/-- The numerator of the next `e` coordinate, per the validated step
formulas (n-a4582954ea). Powers use `Int.toNat` exponents; on feasible
branches `a, b ∈ {0, 1}` and the sign cases below are the reachable
ones. -/
def numE (g g' a b e : ℤ) : ℤ :=
  if g = 0 ∧ g' = -1 then -3 * e + 1
  else if g = -1 ∧ g' = 0 then 1 - e
  else if 0 ≤ g ∧ 0 ≤ g' then 3 ^ b.toNat * e + b - a * 3 ^ g'.toNat
  else 3 ^ a.toNat * e + a - b * 3 ^ (-g').toNat

/-- Next gap coordinate. -/
def nextG (g a b : ℤ) : ℤ := g + b - a

/-- Next `e` coordinate. -/
def nextE (g a b e : ℤ) : ℤ := numE g (nextG g a b) a b e / 2

theorem numE_zero_zero_branch00 (e : ℤ) : numE 0 0 0 0 e = e := by
  unfold numE
  norm_num

theorem numE_zero_zero_branch11 (e : ℤ) : numE 0 0 1 1 e = 3 * e := by
  unfold numE
  norm_num

theorem numE_one_zero_branch10 (e : ℤ) : numE 1 0 1 0 e = e - 1 := by
  unfold numE
  norm_num

theorem numE_neg_one_zero_branch01 (e : ℤ) : numE (-1) 0 0 1 e = 1 - e := by
  unfold numE
  norm_num

/-- Merge-preimage characterization (n-a4582954ea): from an unmerged
state, one-step merge (`g' = 0`, `e' = 0`) occurs iff the state/branch
is `((g, e), (a, b)) = ((1, 1), (1, 0))` or `((-1, 1), (0, 1))`. -/
theorem merge_preimage_iff {g e a b : ℤ} (hfeas : Feasible e a b)
    (hunmerged : ¬ (g = 0 ∧ e = 0)) :
    (nextG g a b = 0 ∧ nextE g a b e = 0) ↔
      ((g = 1 ∧ e = 1 ∧ a = 1 ∧ b = 0) ∨ (g = -1 ∧ e = 1 ∧ a = 0 ∧ b = 1)) := by
  rcases hfeas with ⟨heven, hbranch⟩ | ⟨hodd, hbranch⟩
  · obtain ⟨k, hk⟩ := heven
    rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- branch (0,0), e even: g' = g, merge forces g = 0, e' = e/2 = 0 forces e = 0.
      constructor
      · rintro ⟨hg, he⟩
        have hg0 : g = 0 := by simpa [nextG] using hg
        subst hg0
        have hnum : nextE 0 0 0 e = e / 2 := by
          unfold nextE
          rw [show nextG 0 0 0 = 0 from by norm_num [nextG],
            numE_zero_zero_branch00]
        rw [hnum] at he
        exfalso
        apply hunmerged
        constructor
        · rfl
        · omega
      · rintro (⟨h1, he1, ha1, hb1⟩ | ⟨h1, he1, ha1, hb1⟩) <;> omega
    · -- branch (1,1), e even: g' = g, merge forces g = 0, e' = 3e/2 = 0 forces e = 0.
      constructor
      · rintro ⟨hg, he⟩
        have hg0 : g = 0 := by simpa [nextG] using hg
        subst hg0
        have hnum : nextE 0 1 1 e = (3 * e) / 2 := by
          unfold nextE
          rw [show nextG 0 1 1 = 0 from by norm_num [nextG],
            numE_zero_zero_branch11]
        rw [hnum] at he
        exfalso
        apply hunmerged
        constructor
        · rfl
        · omega
      · rintro (⟨h1, he1, ha1, hb1⟩ | ⟨h1, he1, ha1, hb1⟩) <;> omega
  · obtain ⟨k, hk⟩ := hodd
    rcases hbranch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- branch (1,0), e odd: g' = g - 1, merge forces g = 1, e' = (e-1)/2 = 0 forces e = 1.
      constructor
      · rintro ⟨hg, he⟩
        have hg1 : g = 1 := by
          have : nextG g 1 0 = g - 1 := by norm_num [nextG]
          omega
        subst hg1
        have hnum : nextE 1 1 0 e = (e - 1) / 2 := by
          unfold nextE
          rw [show nextG 1 1 0 = 0 from by norm_num [nextG],
            numE_one_zero_branch10]
        rw [hnum] at he
        left
        refine ⟨rfl, by omega, rfl, rfl⟩
      · rintro (⟨hg1, rfl, -, -⟩ | ⟨h1, he1, ha1, hb1⟩)
        · subst hg1
          constructor
          · norm_num [nextG]
          · unfold nextE
            rw [show nextG 1 1 0 = 0 from by norm_num [nextG],
              numE_one_zero_branch10]
            norm_num
        · exfalso; omega
    · -- branch (0,1), e odd: g' = g + 1, merge forces g = -1, e' = (1-e)/2 = 0 forces e = 1.
      constructor
      · rintro ⟨hg, he⟩
        have hg1 : g = -1 := by
          have : nextG g 0 1 = g + 1 := by norm_num [nextG]
          omega
        subst hg1
        have hnum : nextE (-1) 0 1 e = (1 - e) / 2 := by
          unfold nextE
          rw [show nextG (-1) 0 1 = 0 from by norm_num [nextG],
            numE_neg_one_zero_branch01]
        rw [hnum] at he
        right
        refine ⟨rfl, by omega, rfl, rfl⟩
      · rintro (⟨h1, he1, ha1, hb1⟩ | ⟨hg1, rfl, -, -⟩)
        · exfalso; omega
        · subst hg1
          constructor
          · norm_num [nextG]
          · unfold nextE
            rw [show nextG (-1) 0 1 = 0 from by norm_num [nextG],
              numE_neg_one_zero_branch01]
            norm_num

end CollatzConjecture.MergePreimage326
