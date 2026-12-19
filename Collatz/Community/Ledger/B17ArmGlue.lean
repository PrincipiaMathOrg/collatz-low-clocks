import Mathlib
import Collatz.Community.Ledger.B17ArmCandidateId
import Collatz.Community.Ledger.B17StrataTable

/-! B17 arm matching step 8 (delegate lean-514db225444d, lean-h).
Glue between the table definitions and the arm-matching
definitions: `xChild`/`yChild` in multiplication form,
`B17StrataTable.back` as the `xChild` fold, and extraction of
the per-step conditions from `identPath` (the `t = 0` finite
check) in the form the `PathOk` instantiation consumes.

Guards: affinity transport of these conditions to general
`t, S` is NOT done here; c1 <= 3 is not established until the
instantiation lands. -/

namespace B17ArmMatching

open B17StrataTable

theorem xChild_eq (u f : Nat) :
    xChild u f = (u * 2 ^ (f + 1) - 1) / 3 := by
  unfold xChild
  rw [Nat.shiftLeft_eq]

theorem yChild_eq (v f : Nat) :
    yChild v f = (v * 2 ^ (f + 1)) / 3 := by
  unfold yChild
  rw [Nat.shiftLeft_eq]

theorem back_eq_foldl_xChild (u : Nat) (word : List Nat) :
    back u word = word.foldl (fun u f => xChild u f) u := by
  unfold back
  congr 1
  funext x f
  rw [xChild_eq]

/-- Per-step conditions extracted from `identPath`. -/
theorem identPath_cons {B0 j o u k Fk f : Nat} {rest : List Nat}
    (h : identPath B0 j o u k Fk (f :: rest) = true) :
    u % 3 ≠ 0 ∧ (f % 2 = 0 ↔ u % 3 = 2) ∧
    3 * ((u * 2 ^ (f + 1) - 1) / 3) + 1 = u * 2 ^ (f + 1) ∧
    393218 * ((u * 2 ^ (f + 1) - 1) / 3) < 4 * B0 ∧
    Fk + (f + 1) ≤ 19 + j ∧
    393218 * 3 ^ (5 + o - (k + 1))
      < 4 * 2 ^ (19 + j - (Fk + (f + 1))) ∧
    identPath B0 j o ((u * 2 ^ (f + 1) - 1) / 3)
      (k + 1) (Fk + (f + 1)) rest = true := by
  simp only [identPath, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hmod, hpar⟩, hexact⟩, hbound⟩, hFk⟩, hnorm⟩,
    hrest⟩ := h
  refine ⟨hmod, ?_, hexact, hbound, hFk, hnorm, hrest⟩
  by_cases hf : f % 2 = 0 <;> by_cases hu : u % 3 = 2 <;>
    simp [hf, hu] at hpar ⊢

end B17ArmMatching
