import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CollatzConjecture.BalancedGapCylinder

private def Cylinder (d : ℕ) : Prop :=
  ∃ k r : ℕ, r < 2^k ∧ ∀ n : ℕ,
    shortcutStep^[k] (2^k*n+r) = shortcutStep^[k] (2^k*n+r+d)

private theorem step_even (x : ℕ) : shortcutStep (2*x) = x := by
  simp [shortcutStep]

private theorem step_odd (x : ℕ) : shortcutStep (2*x+1) = 3*x+2 := by
  simp [shortcutStep]
  omega

private theorem two_one (x : ℕ) : shortcutStep^[2] (4*x+1) = 3*x+1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    show 4*x+1 = 2*(2*x)+1 by ring, step_odd,
    show 3*(2*x)+2 = 2*(3*x+1) by ring, step_even]

private theorem two_two (x : ℕ) : shortcutStep^[2] (4*x+2) = 3*x+2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    show 4*x+2 = 2*(2*x+1) by ring, step_even, step_odd]

private theorem solve_three (m r c : ℕ) (hr : r < 2^m) (hc : c < 3) :
    ∃ x b : ℕ, x < 2^m ∧ 3*x+c = 2^m*b+r := by
  let M := 2^m
  have cop : M.Coprime 3 := (show (2:ℕ).Coprime 3 by decide).pow_left _
  let y := Nat.chineseRemainder cop r c
  have ylt : y.val < M*3 := Nat.chineseRemainder_lt_mul cop _ _ (Nat.ne_of_gt (Nat.two_pow_pos _)) (by decide)
  have yc : y.val%3 = c := (show y.val%3 = c%3 from y.property.2).trans (Nat.mod_eq_of_lt hc)
  have yr : y.val%M = r := (show y.val%M = r%M from y.property.1).trans (Nat.mod_eq_of_lt hr)
  have hy := Nat.mod_add_div y.val 3
  have hy' := Nat.mod_add_div y.val M
  change ∃ x b : ℕ, x < M ∧ 3*x+c = M*b+r
  refine ⟨y.val/3, y.val/M, by omega, ?_⟩
  omega

private theorem lift_two {d D c : ℕ} (hc : c < 3) (hD : Cylinder D)
    (lo : ∀ x, shortcutStep^[2] (4*x+c) = 3*x+c)
    (hi : ∀ x, shortcutStep^[2] (4*x+c+d) = 3*x+c+D) : Cylinder d := by
  obtain ⟨m,r,hr,h⟩ := hD
  obtain ⟨x,b,hx,hb⟩ := solve_three m r c hr hc
  refine ⟨m+2,4*x+c,by rw [pow_add]; norm_num; omega, ?_⟩
  intro n
  have input : 2^(m+2)*n+(4*x+c) = 4*(2^m*n+x)+c := by rw [pow_add]; norm_num; ring
  simp only [input, Function.iterate_add_apply, lo, hi]
  have mid : 3*(2^m*n+x)+c = 2^m*(3*n+b)+r := by
    calc
      _ = 2^m*(3*n)+(3*x+c) := by ring
      _ = _ := by rw [hb]; ring
  rw [mid]
  exact h _

/-- A common-clock dyadic merger cylinder for any prescribed starting gap. -/
theorem balancedGap (d : ℕ) : ∃ k r : ℕ, r < 2^k ∧ ∀ n : ℕ,
    shortcutStep^[k] (2^k*n+r) = shortcutStep^[k] (2^k*n+r+d) := by
  change Cylinder d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hz : d = 0
    · subst d
      exact ⟨0,0,by decide,by simp⟩
    by_cases h1 : d = 1
    · subst d
      refine ⟨3,4,by decide, ?_⟩
      intro n
      norm_num only [Nat.reducePow]
      rw [show (8*n+4)+1 = 8*n+5 by omega]
      have lo : shortcutStep^[3] (8*n+4) = 3*n+2 := by
        rw [show 8*n+4 = 2*(4*n+2) by ring, Function.iterate_succ_apply, step_even, two_two]
      have hi : shortcutStep^[3] (8*n+5) = 3*n+2 := by
        rw [show 8*n+5 = 2*(4*n+2)+1 by ring, Function.iterate_succ_apply, step_odd]
        rw [show 3*(4*n+2)+2 = 2*(2*(3*n+2)) by ring]
        simp [Function.iterate_succ_apply, step_even]
      exact lo.trans hi.symm
    by_cases he : d%2 = 0
    · obtain ⟨m,r,hr,h⟩ := ih (d/2) (by omega)
      refine ⟨m+1,2*r,by rw [pow_succ]; omega, ?_⟩
      intro n
      have lo : 2^(m+1)*n+2*r = 2*(2^m*n+r) := by rw [pow_succ]; ring
      have hi : 2^(m+1)*n+2*r+d = 2*(2^m*n+r+d/2) := by rw [lo]; omega
      rw [hi,lo]
      simp only [Function.iterate_succ_apply,step_even]
      exact h n
    by_cases h₄ : d%4 = 1
    · have hd : d = 4*(d/4)+1 := by omega
      apply lift_two (d := d) (D := 3*(d/4)+1) (c := 1) (by decide) (ih _ (by omega)) two_one
      intro x
      rw [show 4*x+1+d = 4*(x+d/4)+2 by omega, two_two]
      omega
    · have hd : d = 4*(d/4)+3 := by omega
      apply lift_two (d := d) (D := 3*(d/4)+2) (c := 2) (by decide) (ih _ (by omega)) two_two
      intro x
      rw [show 4*x+2+d = 4*(x+d/4+1)+1 by omega, two_one]
      omega

end CollatzConjecture.BalancedGapCylinder

#print axioms CollatzConjecture.BalancedGapCylinder.balancedGap
