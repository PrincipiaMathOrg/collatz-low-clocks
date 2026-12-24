import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletFiniteOwnerClock
open OriginalPaidRayResidual (Merged)
def AtClock (j b : ℕ) := shortcutStep^[j] b=shortcutStep^[j] (9*b-1)

theorem later {i j b : ℕ} (ij : i ≤ j) (equal : AtClock i b) : AtClock j b :=by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  dsimp [AtClock] at *
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,equal]

theorem common (eligible : ℕ→Prop) (physical : ℕ→ℕ) (D : ℕ) :
    (∀ h,h < D → eligible h → Merged (physical h)) ↔
    ∃ J,∀ h,h < D → eligible h → AtClock J (physical h) :=by
  constructor
  · intro hits
    induction D with
    | zero => exact ⟨0,by simp⟩
    | succ D ih =>
      obtain ⟨k,prev⟩ := ih (fun h hh => hits h (by omega))
      by_cases p : eligible D
      · obtain ⟨j,eq⟩ := hits _ (Nat.lt_succ_self _) p
        refine ⟨max j k,?_⟩
        intro h hh good
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hh) with lo|rfl
        · exact later (Nat.le_max_right ..) (prev h lo good)
        · exact later (Nat.le_max_left ..) eq
      · refine ⟨k,?_⟩
        intro h hh good
        have ne : h≠D := fun eq=>p (eq ▸ good)
        exact prev h (by omega) good
  · rintro ⟨J,all⟩ h hh hg; exact ⟨J,all h hh hg⟩
#print axioms common
end CollatzConjecture.WalletFiniteOwnerClock
