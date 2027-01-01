import Collatz.Community.Ledger.DirectedPrefixSourceRule

/-! Equivalent orbit-meeting and ranked-comparison obligations after cutting
    a paper proof row at the first affordable incoming arm. -/

namespace CollatzConjecture.DirectedPrefixEquivalence

open TriplingOneFamilySparseRequests
open TriplingUnpaidSparseResidual (Meet meet_of_convergence meet_sound)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

theorem convergence_iff_meet {rays : List RequestRay} {K : ℕ} (fuel : ℕ → ℕ)
    (raw : SourceRule rays) (bounds : RayBounds rays K) :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ B, 0 < B → sparse fuel rays B = true → Meet B := by
  constructor
  · intro all B pos _
    exact meet_of_convergence (all _ pos) (all _ (by omega))
  · intro meets n pos
    apply (constant_of_sparse (fuel := fuel) raw bounds reachesOne_shortcut_invariant
      (fun B pb active => meet_sound reachesOne_shortcut_invariant (meets B pb active)) n pos).mpr
    exact (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

def Callbacks (fuel : ℕ → ℕ) (rays : List RequestRay) (K : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B →
    sparse fuel rays B = true → TriplingAgreementBelowWith (rank fuel rays K) P B → Q P B

theorem convergence_iff_callbacks {rays : List RequestRay} {K : ℕ} (fuel : ℕ → ℕ)
    (raw : SourceRule rays) (bounds : RayBounds rays K) :
    (∀ n, 0 < n → ReachesOne n) ↔ Callbacks fuel rays K := by
  constructor
  · intro all P hp B pb live _
    exact meet_sound hp ((convergence_iff_meet fuel raw bounds).mp all B pb live)
  · intro step n pn
    have labels (B : ℕ) (pb : 0 < B) (live : sparse fuel rays B = true) : Q ReachesOne B := by
      have profile := sparse_profile live
      exact agreement raw bounds reachesOne_shortcut_invariant (step _ reachesOne_shortcut_invariant)
        pb (by omega)
    exact (constant_of_sparse (fuel := fuel) raw bounds reachesOne_shortcut_invariant labels n pn).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

theorem old_step_iff_directed_meet :
    OneFamilyChainEndToEnd.StepOnS ↔ ∀ B, 0 < B → DirectedPrefixSourceRule.Support B → Meet B :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans
    (convergence_iff_meet Nat.size DirectedPrefixSourceRule.source_rule DirectedPrefixSourceRule.bounds)

theorem old_step_iff_directed_callbacks :
    OneFamilyChainEndToEnd.StepOnS ↔ Callbacks Nat.size DirectedPrefixSourceRule.remaining 196609 :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans
    (convergence_iff_callbacks Nat.size DirectedPrefixSourceRule.source_rule DirectedPrefixSourceRule.bounds)

#print axioms old_step_iff_directed_meet
#print axioms old_step_iff_directed_callbacks
end CollatzConjecture.DirectedPrefixEquivalence
