import Mathlib
import Collatz.Community.Ledger.B17ArmForward
import Collatz.Community.Ledger.B17StrataConnect

/-! B17 arm matching step 13 (delegate lean-514db225444d,
lean-h). Row root identification: for a table row, `n, S`
with `26 <= S`, the C forward pair at index `j = r.2.1`
from `A = 1442098 + 4478976 * (230 + 256*low + 65536*n)`
and slope `M = 4478976 * 2^S` is exactly the affine root
`(a_j(0) + 2^(27-j) * 3^(7+o) * n, 2^(11+S-j) * 3^(7+o))`,
where `a_j(0)` is the table forward value and `o = r.2.2.1`
the table odd count. The odd count along the `n`-orbit
equals the `n = 0` odd count because every slope before
step `j <= 27` is even.

Guards: `PathOk` along the backward word and the endpoint
candidate bound are the next step; c1 <= 3 not yet. -/

namespace B17ArmMatching

open B17StrataTable

theorem oddCount_eq_of_parity {a a0 : Nat → Nat} :
    ∀ j : Nat, (∀ i < j, a i % 2 = a0 i % 2) →
      B17StrataForward.oddCount a j
        = B17StrataForward.oddCount a0 j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
      intro hpar
      have ih' := ih (fun i hi => hpar i (by omega))
      show B17StrataForward.oddCount a j
            + (if a j % 2 = 1 then 1 else 0)
          = B17StrataForward.oddCount a0 j
            + (if a0 j % 2 = 1 then 1 else 0)
      rw [ih', hpar j (by omega)]

theorem fwdPair_row_root
    {r : Nat × Nat × Nat × List Nat × Nat} (hr : r ∈ rows)
    (n S : Nat) (hS : 26 ≤ S) :
    fwdPair (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
        (4478976 * 2 ^ S) r.2.1
      = ((fwd (1442098 + 4478976 * (230 + 256 * r.1)) r.2.1).1
          + 2 ^ (27 - r.2.1) * 3 ^ (7 + r.2.2.1) * n,
        2 ^ (11 + S - r.2.1) * 3 ^ (7 + r.2.2.1)) := by
  have hb := B17StrataPackage.row_package_bounds hr hS
  have hj27 : r.2.1 ≤ 27 := by
    have h := (B17StrataRowBounds.row_bounds hr).2.2.1
    omega
  have hoc0 : B17StrataForward.oddCount
        (fun i => tStepC^[i]
          (1442098 + 4478976 * (230 + 256 * r.1))) r.2.1
      = r.2.2.1 :=
    (B17StrataConnect.row_orbit_ident hr).1
  have ha : ∀ i, tStepC^[i + 1]
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
      = B17StrataForward.tStep (tStepC^[i]
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))) := by
    intro i
    rw [Function.iterate_succ_apply']
    rfl
  have ha0 : ∀ i, tStepC^[i + 1]
        (1442098 + 4478976 * (230 + 256 * r.1))
      = B17StrataForward.tStep (tStepC^[i]
        (1442098 + 4478976 * (230 + 256 * r.1))) := by
    intro i
    rw [Function.iterate_succ_apply']
    rfl
  have hstart : tStepC^[0]
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))
      = tStepC^[0] (1442098 + 4478976 * (230 + 256 * r.1))
        + 2 ^ 27 * 3 ^ 7 * n := by
    simp only [Function.iterate_zero_apply]
    exact B17StrataConnect.start_affine r.1 n
  have haffine := B17StrataForward.forward_affine
    (a := fun i => tStepC^[i]
      (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n)))
    (a0 := fun i => tStepC^[i]
      (1442098 + 4478976 * (230 + 256 * r.1)))
    (t := n) ha ha0 hstart
  have hpar : ∀ i < r.2.1,
      (tStepC^[i]
        (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n))) % 2
      = (tStepC^[i]
        (1442098 + 4478976 * (230 + 256 * r.1))) % 2 := by
    intro i hi
    have hi' := haffine i (by omega)
    rw [hi', show 2 ^ (27 - i)
          * 3 ^ (7 + B17StrataForward.oddCount
              (fun i => tStepC^[i]
                (1442098 + 4478976 * (230 + 256 * r.1))) i) * n
        = 2 * (2 ^ (26 - i)
          * 3 ^ (7 + B17StrataForward.oddCount
              (fun i => tStepC^[i]
                (1442098 + 4478976 * (230 + 256 * r.1))) i) * n) by
      rw [show 27 - i = (26 - i) + 1 by omega, pow_succ]
      ring, Nat.add_mul_mod_self_left]
  have hoc : B17StrataForward.oddCount
        (fun i => tStepC^[i]
          (1442098 + 4478976 * (230 + 256 * r.1 + 65536 * n)))
        r.2.1
      = r.2.2.1 := by
    rw [oddCount_eq_of_parity r.2.1 hpar]
    exact hoc0
  have hM : 4478976 * 2 ^ S = 2 ^ (11 + S) * 3 ^ 7 := by
    rw [show (4478976 : Nat) = 2 ^ 11 * 3 ^ 7 by norm_num,
      pow_add]
    ring
  apply Prod.ext
  · rw [fwdPair_fst]
    have hj := haffine r.2.1 hj27
    have hf : (fwd (1442098 + 4478976 * (230 + 256 * r.1)) r.2.1).1
        = tStepC^[r.2.1] (1442098 + 4478976 * (230 + 256 * r.1)) :=
      by rw [tStepC_eq]; exact B17StrataConnect.fwd_fst _ _
    rw [hj, hoc0, ← hf]
  · rw [hM, fwdPair_snd r.2.1 hb.2.1, hoc]

end B17ArmMatching
