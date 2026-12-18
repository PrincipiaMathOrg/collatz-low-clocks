import Collatz.Community.Ledger.BatchDistinctPrice
import Collatz.Community.Ledger.BatchSparseMenu
namespace CollatzConjecture.BatchSharpPath
open BatchDistinctHelpers BatchDistinctPrice BatchHelperCounts BatchSparseMenu

theorem budget (b : ℕ) : Fintype.card (Idx W b)≤ small (W b) K +
    (countShield (W b)-countShield ((W b-1)/K+1)) :=
  BatchSparseMenu.count (by decide) (fun _ h=>cheap_split h)

theorem uniform_iff {b x y : ℕ} :
    Uniform shortcutStep W b x y ↔ ∃ p : (graph shortcutStep W b).Walk (.inl x) (.inl y),
      p.IsPath ∧ (helpers shortcutStep W b p).Nodup ∧
      (helpers shortcutStep W b p).length≤ small (W b) K +
        (countShield (W b)-countShield ((W b-1)/K+1)) := by
  constructor
  · intro u
    obtain ⟨p,path,nd,le,_⟩:=BatchDistinctPrice.bounded u
    exact ⟨p,path,nd,le.trans (budget b)⟩
  · rintro ⟨p,_,_,_⟩
    exact (BatchDistinctHelpers.uniform_iff shortcutStep W b (fun c _ _=>floor c) x y).mpr p.reachable

theorem cheap_buyer {b : ℕ} (bn : W b≤K) :
    Fintype.card (Idx W b)≤(W b+493)/576-(W b+82285)/147456 := by
  have kp : 0<K := by decide
  have smallQ : (W b-1)/K=0 := Nat.div_eq_of_lt (by omega)
  have h:=budget b
  unfold small at h
  rw [smallQ] at h
  simpa [countShield_eq] using h
#print axioms uniform_iff
#print axioms cheap_buyer
end CollatzConjecture.BatchSharpPath
