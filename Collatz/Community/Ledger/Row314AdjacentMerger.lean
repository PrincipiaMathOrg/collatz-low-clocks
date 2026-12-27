import Collatz.Community.Ledger.TriplingResistantTwoBlockNative
import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314AdjacentMerger

open OriginalPaidRayResidual (Merged)
open Row314CommonRank (parent Paid)
open private halves from Collatz.Community.Ledger.TriplingResistantTwoBlockNative

def Sync (a b : ℕ) : Prop := ∃ t : ℕ, shortcutStep^[t] a = shortcutStep^[t] b

abbrev Adjacent (n : ℕ) := Sync n (n+1)

theorem after (k a b : ℕ) :
    Sync a b ↔ Sync (shortcutStep^[k] a) (shortcutStep^[k] b) := by
  constructor
  · rintro ⟨t, eq⟩
    refine ⟨t, ?_⟩
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm t k]
    simpa only [Function.iterate_add_apply] using congrArg (shortcutStep^[k]) eq
  · rintro ⟨t, eq⟩
    exact ⟨t+k, by simpa only [Function.iterate_add_apply] using eq⟩

/-- At every tower exponent, the same-clock question pulls back exactly
to adjacent starts. The lower adjacent start is positive except at g=0, B=1. -/
theorem tower {g B : ℕ} (pos : 0 < B) :
    Sync B (3^g*B-1) ↔ Adjacent (2^g*B-1) := by
  have plus : 2^g*B-1+1 = 2^g*B := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos g) pos)
  have odd := (ResistantTwoBlockNative.Price.odd_run_exact g B pos).2
  unfold Adjacent
  rw [plus, after g (2^g*B-1) (2^g*B), odd, halves]
  exact ⟨fun ⟨j,e⟩ => ⟨j,e.symm⟩, fun ⟨j,e⟩ => ⟨j,e.symm⟩⟩

theorem merged_iff_adjacent {B : ℕ} (pos : 0 < B) : Merged B ↔ Adjacent (4*B-1) := by
  exact tower (g:=2) pos

theorem paid_of_adjacent (W : ℕ → ℕ) (h : ℕ) (merge : Adjacent (327+1152*h)) : Paid W h := by
  refine Or.inl ((merged_iff_adjacent (B := parent h) (by unfold parent; omega)).mpr ?_)
  rwa [show 4*parent h-1 = 327+1152*h by unfold parent; omega]

#print axioms tower
#print axioms paid_of_adjacent
end CollatzConjecture.Row314AdjacentMerger
