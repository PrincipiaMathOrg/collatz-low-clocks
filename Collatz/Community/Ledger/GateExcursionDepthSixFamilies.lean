import Mathlib
import Collatz.Community.Ledger.GateExcursionFamilies

/-!
# 3cfe remaining depth-5/6/7 parametric gate-excursion families (n-4a8de18691)

Companion to landed `Collatz/Community/Ledger/GateExcursionFamilies.lean` (`lean-e3c8fccda711`).
Reuses the exact partial-map semantics `H, D, O, I, A, J, run` from `GateExcursionFamilies`.

Covers:
* `HJJOD` (`k = 22 + 32t`, `32c = 3B + 2`)
* `HJOHOH` and `HOHHHOH` (`k = 72 + 128t`, `128c = 9B + 38`)
* `HJOJOH` (`k = 201 + 256t`, `256c = 9B + 22`)
* `DIDIIDI` (`k = 399 + 729t`, `729c = 128B - 38`, endpoint `9c - 1`)
* `HJOHAD` (`k = 4t`, `4c = 3B + 10`, strict `c < B` for `t ≥ 1`, equals `B = 10` at `t = 0`).

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace GateExcursionDepthSixFamilies

open GateExcursionFamilies (H D O I A J run run_cons H_eq D_eq O_eq I_eq A_eq J_eq)

theorem HJJOD_carries (t : ℕ) :
    run [H, J, J, O, D] (10 + 144 * (22 + 32 * t)) = some (298 + 432 * t) := by
  rw [run_cons (H_eq (m := 1589 + 2304 * t) (by ring)),
    run_cons (J_eq (x := 397 + 576 * t) (by ring) (by omega)),
    run_cons (J_eq (x := 99 + 144 * t) (by ring) (by omega)),
    run_cons (O_eq (m := 49 + 72 * t) (by ring)),
    run_cons (D_eq _)]
  simp only [run]; congr 1; omega

theorem HJOHOH_arith (t : ℕ) :
    (730 + 1296 * t) < 10 + 144 * (72 + 128 * t) ∧
    (730 + 1296 * t) % 144 = 10 ∧
    128 * (730 + 1296 * t) = 9 * (10 + 144 * (72 + 128 * t)) + 38 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem HJOHOH_carries (t : ℕ) :
    run [H, J, O, H, O, H] (10 + 144 * (72 + 128 * t)) = some (730 + 1296 * t) := by
  rw [run_cons (H_eq (m := 5189 + 9216 * t) (by ring)),
    run_cons (J_eq (x := 1297 + 2304 * t) (by ring) (by omega)),
    run_cons (O_eq (m := 648 + 1152 * t) (by ring)),
    run_cons (H_eq (m := 973 + 1728 * t) (by ring)),
    run_cons (O_eq (m := 486 + 864 * t) (by ring)),
    run_cons (H_eq (m := 730 + 1296 * t) (by ring))]
  rfl

theorem HOHHHOH_carries (t : ℕ) :
    run [H, O, H, H, H, O, H] (10 + 144 * (72 + 128 * t)) = some (730 + 1296 * t) := by
  rw [run_cons (H_eq (m := 5189 + 9216 * t) (by ring)),
    run_cons (O_eq (m := 2594 + 4608 * t) (by ring)),
    run_cons (H_eq (m := 3892 + 6912 * t) (by ring)),
    run_cons (H_eq (m := 1946 + 3456 * t) (by ring)),
    run_cons (H_eq (m := 973 + 1728 * t) (by ring)),
    run_cons (O_eq (m := 486 + 864 * t) (by ring)),
    run_cons (H_eq (m := 730 + 1296 * t) (by ring))]
  rfl

theorem HJOJOH_arith (t : ℕ) :
    (1018 + 1296 * t) < 10 + 144 * (201 + 256 * t) ∧
    (1018 + 1296 * t) % 144 = 10 ∧
    256 * (1018 + 1296 * t) = 9 * (10 + 144 * (201 + 256 * t)) + 22 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem HJOJOH_carries (t : ℕ) :
    run [H, J, O, J, O, H] (10 + 144 * (201 + 256 * t)) = some (1018 + 1296 * t) := by
  rw [run_cons (H_eq (m := 14477 + 18432 * t) (by ring)),
    run_cons (J_eq (x := 3619 + 4608 * t) (by ring) (by omega)),
    run_cons (O_eq (m := 1809 + 2304 * t) (by ring)),
    run_cons (J_eq (x := 1357 + 1728 * t) (by ring) (by omega)),
    run_cons (O_eq (m := 678 + 864 * t) (by ring)),
    run_cons (H_eq (m := 1018 + 1296 * t) (by ring))]
  rfl

theorem DIDIIDI_arith (t : ℕ) :
    (10090 + 18432 * t) < 10 + 144 * (399 + 729 * t) ∧
    (10090 + 18432 * t) % 144 = 10 ∧
    729 * (10090 + 18432 * t) + 38 = 128 * (10 + 144 * (399 + 729 * t)) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem DIDIIDI_carries (t : ℕ) :
    run [D, I, D, I, I, D, I] (10 + 144 * (399 + 729 * t)) =
      some (9 * (10090 + 18432 * t) - 1) := by
  rw [run_cons (D_eq _),
    run_cons (I_eq (m := 38310 + 69984 * t) (by ring)),
    run_cons (D_eq _),
    run_cons (I_eq (m := 51080 + 93312 * t) (by ring)),
    run_cons (I_eq (m := 34053 + 62208 * t) (by ring)),
    run_cons (D_eq _),
    run_cons (I_eq (m := 45404 + 82944 * t) (by ring))]
  simp only [run]; congr 1; omega

theorem HJOHAD_arith (t : ℕ) :
    (10 + 432 * t) % 144 = 10 ∧
    4 * (10 + 432 * t) = 3 * (10 + 144 * (4 * t)) + 10 ∧
    (1 ≤ t → 10 + 432 * t < 10 + 144 * (4 * t)) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem HJOHAD_carries (t : ℕ) :
    run [H, J, O, H, A, D] (10 + 144 * (4 * t)) = some (10 + 432 * t) := by
  rw [run_cons (H_eq (m := 5 + 288 * t) (by ring)),
    run_cons (J_eq (x := 1 + 72 * t) (by ring) (by omega)),
    run_cons (O_eq (m := 36 * t) (by ring)),
    run_cons (H_eq (m := 1 + 54 * t) (by ring)),
    run_cons (A_eq (x := 1 + 54 * t) (by omega)),
    run_cons (D_eq _)]
  simp only [run]; congr 1; omega

end GateExcursionDepthSixFamilies
