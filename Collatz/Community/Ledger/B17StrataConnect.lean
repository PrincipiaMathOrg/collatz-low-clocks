import Mathlib
import Collatz.Community.Ledger.B17StrataTable
import Collatz.Community.Ledger.B17StrataAffineT

/-! B17 58-strata connection: table `fwd` fold equals the
forward orbit / odd count used in `forward_affine`
(delegate lean-0fa526f775e4). PREP (lean-h): submit only after
B17StrataAffineT.lean lands.

Guards: `arm_category`/`arm_best`/`c1` matching remains
explicit; this file only identifies the two Lean definitions
of the forward T-orbit. -/

namespace B17StrataConnect

open B17StrataTable

theorem tStep_eq : B17StrataTable.tStep
    = B17StrataForward.tStep := rfl

theorem fwd_succ (a j : Nat) :
    fwd a (j + 1) = (tStep (fwd a j).1,
      (fwd a j).2 + (if (fwd a j).1 % 2 = 1 then 1 else 0)) := by
  unfold fwd
  rw [List.range_succ, List.foldl_append]
  simp [List.foldl_cons]

theorem fwd_fst (a : Nat) :
    ∀ j : Nat, (fwd a j).1 = tStep^[j] a := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fwd_succ, Function.iterate_succ_apply', ih]

theorem fwd_snd (a : Nat) :
    ∀ j : Nat, (fwd a j).2
      = B17StrataForward.oddCount (fun i => tStep^[i] a) j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fwd_succ]
    show (fwd a j).2 + (if (fwd a j).1 % 2 = 1 then 1 else 0)
        = B17StrataForward.oddCount (fun i => tStep^[i] a) (j + 1)
    rw [ih, fwd_fst]
    rfl

/-- Row identification in orbit form: for a table row, the
forward orbit from the certificate start has odd count `o`
at step `j`, and the backward word applied to the orbit
value at step `j` is the table value `u`. -/
theorem row_orbit_ident
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows) :
    B17StrataForward.oddCount
        (fun i => tStep^[i]
          (1442098 + 4478976 * (230 + 256 * r.1))) r.2.1
      = r.2.2.1 ∧
    back (tStep^[r.2.1]
          (1442098 + 4478976 * (230 + 256 * r.1))) r.2.2.2.1
      = r.2.2.2.2 := by
  have h := List.all_eq_true.mp all_rows_identified r hr
  simp only [identOk, Bool.and_eq_true, decide_eq_true_eq] at h
  constructor
  · rw [← fwd_snd]
    exact h.1.1
  · rw [← fwd_fst]
    exact h.2

/-- Certificate start is affine in `t` with slope `2^27 * 3^7`
(`4478976 = 2^11 * 3^7`, `65536 = 2^16`), matching the
`forward_affine` hypothesis. -/
theorem start_affine (low t : Nat) :
    1442098 + 4478976 * (230 + 256 * low + 65536 * t)
      = (1442098 + 4478976 * (230 + 256 * low))
        + 2 ^ 27 * 3 ^ 7 * t := by
  ring

end B17StrataConnect
