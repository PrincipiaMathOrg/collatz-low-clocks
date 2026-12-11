import Collatz.Community.Ledger.SourcePriceReduction
import Collatz.Community.Ledger.TriplingSingleGraphResidual

namespace CollatzConjecture.SourcePriceOriginalRankGap

open OneFamilyChainEndToEnd (V S_mod_nine)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q rank_at_sparse agreement constant_of_sparse)
open TriplingOrbitComponentResidual (Join upper join_implies_comparison)
open TriplingBandCapacity (callback_iff_some_join)
open TriplingSingleGraphResidual (ReplayResidual replayCap replay_excludes_subwallet)
open SourcePriceReduction (Support retainedRank retained_sourceRule retained_bounds)

/-- The original-rank premises for a fixed label, at the sparse parents marked keep. -/
def OldCallbacks (keep : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ B, 0 < B → S B → keep B → TriplingAgreementBelowWith V P B → Q P B

def LabelSufficient (keep : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    OldCallbacks keep P → ∀ n, 0 < n → (P n ↔ P 1)

private theorem earlier_of_below {P : ℕ → Prop} {C B : ℕ}
    (hp : 0 < C) (hc : S C) (hb : S B) (lt : C < B)
    (below : TriplingAgreementBelowWith V P B) : Q P C := by
  have rc : V C = C := rank_at_sparse hc
  have rb : V B = B := rank_at_sparse hb
  exact below C hp (S_mod_nine hc) (by simpa only [rc, rb] using lt)

/-- An omitted disagreement respecting Below satisfies the old retained
callbacks for its label. Before it, the compared labels agree. At any
later retained parent, Below demands the omitted comparison. -/
theorem old_callbacks_of_omitted_failure {keep P : ℕ → Prop} {B : ℕ}
    (pB : 0 < B) (sB : S B) (omitted : ¬ keep B)
    (below : TriplingAgreementBelowWith V P B) (bad : ¬ Q P B) :
    OldCallbacks keep P := by
  intro C pC sC kept belowC
  rcases lt_trichotomy C B with lt | eq | gt
  · exact earlier_of_below pC sC sB lt below
  · subst C
    exact False.elim (omitted kept)
  · exact False.elim (bad (earlier_of_below pB sB sC gt belowC))

/-- For any retention mask, a missing finite join at an omitted parent
gives a label with that parent as its first sparse disagreement. -/
theorem omitted_obstruction_iff {keep : ℕ → Prop} {B : ℕ}
    (pB : 0 < B) (sB : S B) (omitted : ¬ keep B) :
    (¬ ∃ M, Join B M) ↔
      ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧
        OldCallbacks keep P ∧ TriplingAgreementBelowWith V P B ∧ ¬ Q P B ∧
        ∀ C, 0 < C → S C → C < B → Q P C := by
  classical
  constructor
  · intro noJoin
    by_contra noLabel
    apply noJoin
    apply (callback_iff_some_join pB sB).mp
    intro P hp below
    by_contra bad
    exact noLabel ⟨P, hp, old_callbacks_of_omitted_failure pB sB omitted below bad,
      below, bad, fun C pC sC lt => earlier_of_below pC sC sB lt below⟩
  · rintro ⟨P, hp, _, below, bad, _⟩ ⟨M, walk⟩
    exact bad (join_implies_comparison hp sB below walk)

/-- Exact requirement for a fixed-label proof from the old conditional callbacks
on any subset of the original sparse parents. -/
theorem label_sufficient_iff {keep : ℕ → Prop} :
    LabelSufficient keep ↔
      ∀ B, 0 < B → S B → ¬ keep B → ∃ M, Join B M := by
  classical
  constructor
  · intro sufficient B pB sB omitted
    by_contra noJoin
    obtain ⟨P, hp, old, _, bad, _⟩ := (omitted_obstruction_iff pB sB omitted).mp noJoin
    have const := sufficient P hp old
    have pu : 0 < upper B := by change 0 < 9*B-1; omega
    exact bad ((const B pB).trans (const (upper B) pu).symm)
  · intro pay P hp old n pn
    have step (B : ℕ) (pB : 0 < B) (sB : S B)
        (below : TriplingAgreementBelowWith V P B) : Q P B := by
      by_cases kept : keep B
      · exact old B pB sB kept below
      · obtain ⟨M, walk⟩ := pay B pB sB kept
        exact join_implies_comparison hp sB below walk
    exact OneFamilyPaperSourceRule.constant_of_S hp
      (fun B pB sB => OneFamilyPaperSourceRule.agreement_of_S hp step pB (S_mod_nine sB)) n pn

theorem sufficient_iff_contains_unjoined {keep : ℕ → Prop} :
    LabelSufficient keep ↔
      ∀ B, 0 < B → S B → (¬ ∃ M, Join B M) → keep B := by
  classical
  rw [label_sufficient_iff]
  constructor
  · intro pay B pB sB missing
    by_contra removed
    exact missing (pay B pB sB removed)
  · intro keepForced B pB sB removed
    by_contra missing
    exact removed (keepForced B pB sB missing)

/-- The converse rank transfer, with the old assumptions and the new result
both about the same invariant label. -/
def RecoverRetainedRank : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OldCallbacks Support P →
    ∀ B, 0 < B → Support B → TriplingAgreementBelowWith retainedRank P B → Q P B

theorem recover_iff_label_sufficient : RecoverRetainedRank ↔ LabelSufficient Support := by
  constructor
  · intro lift P hp old n pn
    have gates (B : ℕ) (pb : 0 < B) (hb : Support B) : Q P B :=
      agreement retained_sourceRule retained_bounds hp (lift P hp old) pb
        (S_mod_nine (SourcePriceReduction.support_sub hb))
    exact constant_of_sparse (fuel := Nat.size) retained_sourceRule retained_bounds hp gates n pn
  · intro sufficient P hp old B pb _ _
    have const := sufficient P hp old
    have pu : 0 < upper B := by change 0 < 9*B-1; omega
    exact (const B pb).trans (const (upper B) pu).symm

/-- Only omitted parents still in the replay residual need a new path. -/
def DeletedReplayGap (B : ℕ) : Prop := ¬ Support B ∧ ReplayResidual B

theorem recover_iff_deleted_replay_gap :
    RecoverRetainedRank ↔
      ∀ B, 0 < B → S B → DeletedReplayGap B → ∃ M, Join B M := by
  rw [recover_iff_label_sufficient, label_sufficient_iff]
  constructor
  · intro pay B pB sB gap
    exact pay B pB sB gap.1
  · intro pay B pB sB omitted
    by_cases miss : ReplayResidual B
    · exact pay B pB sB ⟨omitted, miss⟩
    · exact ⟨replayCap B, Decidable.byContradiction miss⟩

theorem subwallet_not_in_gap {B : ℕ} (hs : S B) (cheap : B < 196609) :
    ¬ DeletedReplayGap B :=
  fun gap => replay_excludes_subwallet hs cheap gap.2

theorem collatz_of_original_retained_and_gap
    (old : OneFamilyResidual.StepOn Support)
    (pay : ∀ B, 0 < B → S B → DeletedReplayGap B → ∃ M, Join B M) :
    ∀ n, 0 < n → ReachesOne n := by
  apply SourcePriceReduction.collatz_iff_retained_step.mpr
  intro P hp B pB supported below
  apply (recover_iff_deleted_replay_gap.mpr pay) P hp _ B pB supported below
  intro C pC sC kept lower
  exact old P hp C pC sC kept lower

#print axioms omitted_obstruction_iff
#print axioms label_sufficient_iff
#print axioms recover_iff_deleted_replay_gap
#print axioms collatz_of_original_retained_and_gap

end CollatzConjecture.SourcePriceOriginalRankGap
