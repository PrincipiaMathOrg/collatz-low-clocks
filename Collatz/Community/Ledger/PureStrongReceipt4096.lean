import Collatz.Community.Ledger.PureStrongClasses

/-!
# Strong pure receipt at t = 4096, with 256-step blocks

`PurePackedSteps` advances 8 shortcut steps per big-number operation. At `t = 4096` the lower
arm runs 766280 steps on numbers of 270k–430k bits, which is too slow for one kernel run in
8-step blocks. `wide` advances 256 steps per big-number operation: it runs the residue
`r = x % 2^256` twice through 256 small steps, at `r` and at `r + 2^256`, and the affine law
`shortcutIterate_add_pow` turns the difference into the slope. No slope table is needed.

Witnesses `m = 95785`, `n = 1699` (@kelvinleung on lean-8abb5d78ed30): lower clock 1037428,
upper clock 284740, pure exponent 271148. `new4096` puts the class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals.
-/

namespace CollatzConjecture.PureStrongReceipt4096
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

/-- 256 shortcut steps at the cost of one division, one product and one sum on `x`. -/
def wide (x : ℕ) : ℕ :=
  let r := x % 2^256
  let a := shortcutStep^[256] r
  a + (shortcutStep^[256] (r + 2^256) - a) * (x / 2^256)

theorem wide_eq (x : ℕ) : wide x = shortcutStep^[256] x := by
  have s1 := shortcutIterate_add_pow 256 (x % 2^256) 1
  have sq := shortcutIterate_add_pow 256 (x % 2^256) (x / 2^256)
  simp only [Nat.mul_one] at s1
  rw [Nat.mod_add_div] at sq
  show shortcutStep^[256] (x % 2^256) +
    (shortcutStep^[256] (x % 2^256 + 2^256) - shortcutStep^[256] (x % 2^256)) * (x / 2^256) = _
  rw [s1, Nat.add_sub_cancel_left, sq]

/-- Iterated `wide`. The test on `wide x` makes the kernel evaluate each block before the next,
so the evaluation never builds a deep chain of pending blocks. -/
noncomputable def run (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ r x => if wide x = 0 then 0 else r (wide x)) k

theorem run_succ (k x : ℕ) : run (k+1) x = if wide x = 0 then 0 else run k (wide x) := rfl

theorem fix0 : shortcutStep 0 = 0 := by first | decide | rfl | simp [shortcutStep]

theorem run_eq (k x : ℕ) : run k x = shortcutStep^[256*k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [run_succ, show 256*(k+1) = 256*k+256 by omega, iterate_add_apply, ← wide_eq]
    by_cases h : wide x = 0
    · rw [if_pos h, h, iterate_fixed fix0]
    · rw [if_neg h, ih]

/-- A receipt from the two endpoint inequalities at the two post-exit clocks. -/
theorem receipt_of_arms (t m n : ℕ)
    (c : 2^500 * shortcutStep^[8*m] (3^(11*MixedLateSquare.grade t+5)-1) < source t)
    (d : 2^500 * shortcutStep^[8*n] (3^(7*MixedLateSquare.grade t+6)-17) < source t) :
    receipt t (8*m + exponent t) (8*n + exponent t) := by
  obtain ⟨l, u⟩ := MixedLateMargins.exit (MixedLateSquare.grade t)
  change shortcutStep^[exponent t] (source t) = _ at l
  change shortcutStep^[exponent t] (9*source t-1) = _ at u
  unfold receipt
  rw [iterate_add_apply, iterate_add_apply, l, u]
  exact ⟨c, d⟩

theorem lower4096 :
    2^500 * shortcutStep^[8*95785] (3^(11*MixedLateSquare.grade 4096+5)-1) < source 4096 := by
  rw [show 8*95785 = 8*9 + 256*2993 by norm_num, iterate_add_apply, ← run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4096 :
    2^500 * shortcutStep^[8*1699] (3^(7*MixedLateSquare.grade 4096+6)-17) < source 4096 := by
  rw [← PurePackedSteps.steps_eq]
  decide +kernel

theorem rec4096 : receipt 4096 (8 * 95785 + exponent 4096) (8 * 1699 + exponent 4096) :=
  receipt_of_arms 4096 95785 1699 lower4096 upper4096

theorem new4096 :
    let h:=max (8*95785+exponent 4096) (8*1699+exponent 4096)
    strong (index 4096 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4096 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4096 h 0) :=
  fresh rec4096 (by omega) (le_max_of_le_left (by omega))

#print axioms run_eq
#print axioms rec4096
#print axioms new4096

end CollatzConjecture.PureStrongReceipt4096
