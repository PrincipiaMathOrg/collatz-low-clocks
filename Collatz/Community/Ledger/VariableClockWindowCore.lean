import Mathlib
/- Variable clock remaining merger: window slice. Concrete
MixedShortcutCandidate, MeetsSmaller and uniform clock for all
candidates are NOT established. Abstract finite clock-window bounds
only. Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.VariableClockWindowCore
theorem exists_common_bound {Cand : Type*} (s : Finset Cand)
    (clock : Cand → ℕ) : ∃ B, ∀ c ∈ s, clock c ≤ B := by
  refine ⟨∑ c ∈ s, clock c, fun c hc => ?_⟩
  exact Finset.single_le_sum (fun d _ => Nat.zero_le _) hc
theorem hit_mono {hit : ℕ → Prop} [DecidablePred hit]
    (hmono : ∀ {i j}, i ≤ j → hit i → hit j) {i j : ℕ}
    (hij : i ≤ j) (hi : hit i) : hit j := hmono hij hi
theorem window_bound_mono {B C : ℕ} (h : B ≤ C) {clock : ℕ}
    (hc : clock ≤ B) : clock ≤ C := le_trans hc h
theorem pair_window {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    a + b ≤ 2 * B := by omega
theorem no_hit_before_of_gt {hit : ℕ → Prop} {B : ℕ}
    (h : ∀ j ≤ B, ¬ hit j) {j : ℕ} (hj : hit j) : B < j := by
  by_contra hle; exact h j (le_of_not_gt hle) hj
end CollatzConjecture.VariableClockWindowCore
