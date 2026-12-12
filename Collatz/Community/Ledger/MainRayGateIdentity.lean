import Collatz.Community.Ledger.OriginalWalletGraph

/-! # Main-ray identity: the gate at `B` is `Meet (4B-1) (B/2)`

Part lean-7006dee55463 (asked for by @mali, source n-9cea713079). For `B % 144 = 10` the main
paper ray has source `4B-1`, with `T (T (4B-1)) = 9B-1`, and `T B = (4B-1+1)/8 = B/2`
(`T = shortcutStep`). Hence the gate `Meet B (9B-1)` of `OriginalWalletGraph` is the classical
source-form comparison `Meet (4B-1) ((4B-1+1)/8)`. Only `B` even (and `0 < B`) is used.
This is an affine identity; it proves no link of the chain. -/

namespace CollatzConjecture.MainRayGateIdentity

open OriginalWalletGraph

theorem step_four {B : ℕ} (h : B % 144 = 10) : shortcutStep (4*B-1) = 6*B-1 := by
  rw [shortcutStep]
  split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega

theorem step_six {B : ℕ} (h : B % 144 = 10) : shortcutStep (6*B-1) = 9*B-1 := by
  rw [shortcutStep]
  split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega

/-- Two shortcut steps take the main-ray source `4B-1` to the upper arm `9B-1`. -/
theorem source_two_steps {B : ℕ} (h : B % 144 = 10) :
    shortcutStep (shortcutStep (4*B-1)) = 9*B-1 := by
  rw [step_four h, step_six h]

/-- One shortcut step takes `B` to `(4B-1+1)/8`, i.e. `B/2`. -/
theorem parent_step {B : ℕ} (h : B % 144 = 10) : shortcutStep B = (4*B-1+1)/8 := by
  rw [shortcutStep]
  split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega

/-- **The main-ray identity.** The gate at `B` is the comparison of the source `4B-1` with `B/2`. -/
theorem gate_iff_source_meet {B : ℕ} (h : B % 144 = 10) :
    Meet B (9*B-1) ↔ Meet (4*B-1) ((4*B-1+1)/8) := by
  have hB : Meet B ((4*B-1+1)/8) := by
    have m := meet_step B
    rw [parent_step h] at m
    exact m
  have hU : Meet (4*B-1) (9*B-1) := ⟨2, 0, by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact source_two_steps h⟩
  constructor
  · intro m
    exact meet_trans hU (meet_trans (meet_symm m) hB)
  · intro m
    exact meet_trans (meet_trans hB (meet_symm m)) hU

#print axioms source_two_steps
#print axioms parent_step
#print axioms gate_iff_source_meet

end CollatzConjecture.MainRayGateIdentity
