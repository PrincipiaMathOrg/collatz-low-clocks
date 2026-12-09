import Collatz.Ledger.AllOddExitSwitch

/-! A smaller admissible comparison reaches the lower gap-two orbit at
the second input after its initial all-odd shortcut run. -/

namespace CollatzConjecture

open Function

private theorem gapTwo_firstBreak_base_form {j u z : ℕ}
    (hz : z = 2 ^ (j + 1) * u - 1) :
    z = 2 * (2 ^ j * u) - 1 := by
  rw [hz, pow_succ, show 2 ^ j * 2 * u = 2 * (2 ^ j * u) by ring]

/-- When the first two inputs after the all-odd prefix are even, the
smaller lower arm reaches the new lower endpoint. -/
theorem gapTwo_firstBreak_evenEven_incidence {j u z : ℕ}
    (hu : 0 < u) (hz : z = 2 ^ (j + 1) * u - 1) (hzlt : 2 < z)
    (hres : z % 27 = 2) (hphase : 3 ^ j * u % 4 = 3) :
    ∃ w : ℕ, 0 < w ∧ w < z ∧ w % 3 = 2 ∧ z = 2 * w + 1 ∧
      shortcutStep^[2 + j] w = shortcutStep^[3 + j] z := by
  let w := 2 ^ j * u - 1
  have hp : 0 < 2 ^ j * u := by positivity
  have hrel : z = 2 * w + 1 := by
    rw [gapTwo_firstBreak_base_form hz]
    dsimp only [w]
    omega
  refine ⟨w, by omega, by omega, by omega, hrel, ?_⟩
  rw [hz]
  exact (allOddExit_shortcutMerger hu hphase).symm

/-- When the first even input after the all-odd prefix is followed by
an odd input, the upper arm of the smaller comparison reaches the
new lower endpoint. -/
theorem gapTwo_firstBreak_evenOdd_incidence {j u z : ℕ}
    (hu : 0 < u) (hz : z = 2 ^ (j + 1) * u - 1) (hzlt : 2 < z)
    (hres : z % 27 = 2) (hphase : 3 ^ j * u % 4 = 1) :
    ∃ w : ℕ, 0 < w ∧ w < z ∧ w % 3 = 2 ∧ 9 * w + 2 = 8 * z + 4 ∧
      shortcutStep^[6 + j] (9 * w + 2) = shortcutStep^[3 + j] z := by
  let b := z / 27
  let w := 24 * b + 2
  have hzclass : z = 27 * b + 2 := by dsimp only [b]; omega
  have hupper : 9 * w + 2 = 8 * z + 4 := by dsimp only [w]; omega
  have hlead : shortcutStep^[3] (9 * w + 2) = 3 * z + 2 := by
    rw [hupper, show 8 * z + 4 = 4 + 2 ^ 3 * z by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 4 = 2 by decide,
      show shortcutSlope 3 4 = 3 by decide, Nat.add_comm]
  have hphase' : 3 ^ j * (3 * u) % 4 = 3 := by
    rw [show 3 ^ j * (3 * u) = 3 * (3 ^ j * u) by ring, Nat.mul_mod, hphase]
  have hform := gapTwo_firstBreak_base_form hz
  have hp : 0 < 2 ^ j * u := by positivity
  have hodd : ¬ Even z := by rw [hform, Nat.even_iff]; omega
  have hshift : 3 * z + 2 = 2 ^ (j + 1) * (3 * u) - 1 := by
    rw [hform, pow_succ, show 2 ^ j * 2 * (3 * u) = 6 * (2 ^ j * u) by ring]
    omega
  have hstep : shortcutStep z = 2 ^ j * (3 * u) - 1 := by
    rw [shortcutStep, ite_eq_right hodd, hform,
      show 2 ^ j * (3 * u) = 3 * (2 ^ j * u) by ring]
    omega
  have hm := allOddExit_shortcutMerger (u := 3 * u) (by positivity) hphase'
  rw [← hshift, ← hstep] at hm
  have hout : shortcutStep^[2 + j] (shortcutStep z) = shortcutStep^[3 + j] z := by
    rw [show 3 + j = (2 + j) + 1 by omega, iterate_succ_apply]
  rw [hout] at hm
  refine ⟨w, by dsimp only [w]; omega, by dsimp only [w]; omega,
    by dsimp only [w]; omega, hupper, ?_⟩
  rw [show 6 + j = (3 + j) + 3 by omega, iterate_add_apply, hlead]
  exact hm

/-- For every admissible base in this ternary class, a smaller comparison
has one arm meeting the lower endpoint at the second post-prefix input. -/
theorem gapTwo_firstBreak_hasSmallerIncidence {j u z : ℕ}
    (hu : Odd u) (hz : z = 2 ^ (j + 1) * u - 1) (hzlt : 2 < z)
    (hres : z % 27 = 2) :
    ∃ w : ℕ, 0 < w ∧ w < z ∧ w % 3 = 2 ∧
      ((z = 2 * w + 1 ∧ shortcutStep^[2 + j] w = shortcutStep^[3 + j] z) ∨
        (9 * w + 2 = 8 * z + 4 ∧
          shortcutStep^[6 + j] (9 * w + 2) = shortcutStep^[3 + j] z)) := by
  have hu' : 0 < u := by
    have h := Nat.odd_iff.mp hu
    omega
  have hodd : (3 ^ j * u) % 2 = 1 :=
    Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow.mul hu)
  by_cases hphase : 3 ^ j * u % 4 = 3
  · obtain ⟨w, hp, hl, hr, h⟩ := gapTwo_firstBreak_evenEven_incidence hu' hz hzlt hres hphase
    exact ⟨w, hp, hl, hr, Or.inl h⟩
  · have hphase' : 3 ^ j * u % 4 = 1 := by omega
    obtain ⟨w, hp, hl, hr, h⟩ := gapTwo_firstBreak_evenOdd_incidence hu' hz hzlt hres hphase'
    exact ⟨w, hp, hl, hr, Or.inr h⟩

#print axioms gapTwo_firstBreak_evenEven_incidence
#print axioms gapTwo_firstBreak_evenOdd_incidence
#print axioms gapTwo_firstBreak_hasSmallerIncidence

end CollatzConjecture
