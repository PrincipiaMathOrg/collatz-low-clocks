import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! Localize failure of a rooted label at the original one-family Sparse rank.
The price bound uses OriginalSparseFirstFailure.paid_of_earlier. -/

namespace CollatzConjecture.OneFamilySparseLocalizedFailure

open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

/-- The least sparse separating buyer has its own original Below.
Every separately purchased family can be excluded at that very buyer. -/
theorem minimum_of_sparse_separation
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pB : 0 < B) (sB : S B) (fail : ¬Q P B) :
    ∃ c, 0 < c ∧ S c ∧ Residual4 c ∧ V c ≤ V B ∧
      TriplingAgreementBelowWith V P c ∧ ¬Q P c ∧
      (∀ A : ℕ → Prop, StepOn A → ¬A c) := by
  classical
  have existsBad : ∃ b, 0 < b ∧ S b ∧ ¬Q P b := ⟨B,pB,sB,fail⟩
  let c := Nat.find existsBad
  obtain ⟨pos, sparse, bad⟩ := Nat.find_spec existsBad
  have earlier (d : ℕ) (pd : 0 < d) (sd : S d) (smaller : d < c) : Q P d := by
    by_contra hd
    exact Nat.find_min existsBad smaller ⟨pd,sd,hd⟩
  have rc : V c = c := TriplingOneFamilySparseRequests.rank_at_sparse sparse
  have below : TriplingAgreementBelowWith V P c := by
    intro d pd _ cheaper
    rw [rc] at cheaper
    by_cases sd : S d
    · have rd : V d = d := TriplingOneFamilySparseRequests.rank_at_sparse sd
      exact earlier d pd sd (rd ▸ cheaper)
    · have rd : V d = 9 * 196609 * d := by
        unfold V TriplingOneFamilySparseRequests.rank
        exact ite_eq_right sd
      rw [rd] at cheaper
      have low := OriginalSparseFirstFailure.paid_of_earlier inv earlier pd
        (by omega : 196609 * d ≤ c)
      have high := OriginalSparseFirstFailure.paid_of_earlier inv earlier
        (by omega : 0 < 9*d-1) (by omega : 196609*(9*d-1) ≤ c)
      exact low.trans high.symm
  have avoids (A : ℕ → Prop) (paid : StepOn A) (h : A c) : False :=
    bad (paid P inv c pos sparse h below)
  have r4 : Residual4 c := by
    by_contra rejected
    exact avoids _ TriplingFullHorizonResidual.outside_r4_step rejected
  have bound : c ≤ B := Nat.find_min' existsBad ⟨pB,sB,fail⟩
  have rb : V B = B := TriplingOneFamilySparseRequests.rank_at_sparse sB
  exact ⟨c,pos,sparse,r4,by simpa only [rc,rb] using bound,below,bad,avoids⟩

/-- The strict cutoff is 196609 times the particular missing positive input. -/
theorem localized_of_label_failure
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (one : P 1)
    {n : ℕ} (pos : 0 < n) (missing : ¬P n) :
    ∃ c, 0 < c ∧ S c ∧ Residual4 c ∧ V c < 196609*n ∧
      TriplingAgreementBelowWith V P c ∧ ¬Q P c ∧
      (∀ A : ℕ → Prop, StepOn A → ¬A c) := by
  classical
  have sep : ∃ B, 0 < B ∧ S B ∧ B < 196609*n ∧ ¬Q P B := by
    by_contra none
    have earlier (d : ℕ) (pd : 0 < d) (sd : S d) (smaller : d < 196609*n) : Q P d := by
      by_contra hd
      exact none ⟨d,pd,sd,smaller,hd⟩
    exact missing ((OriginalSparseFirstFailure.paid_of_earlier inv earlier pos le_rfl).mpr one)
  obtain ⟨B,pB,sB,bound,fail⟩ := sep
  obtain ⟨c,pc,sc,r4,le,below,bad,avoids⟩ := minimum_of_sparse_separation inv pB sB fail
  have rb : V B = B := TriplingOneFamilySparseRequests.rank_at_sparse sB
  rw [rb] at le
  exact ⟨c,pc,sc,r4,le.trans_lt bound,below,bad,avoids⟩

theorem localized_of_missing_through {Z : ℕ}
    (missing : ∃ n, 0 < n ∧ n ≤ Z ∧ ¬ReachesOne n) :
    ∃ c, 0 < c ∧ S c ∧ Residual4 c ∧ V c < 196609*Z ∧
      TriplingAgreementBelowWith V ReachesOne c ∧ ¬Q ReachesOne c ∧
      (∀ A : ℕ → Prop, StepOn A → ¬A c) := by
  obtain ⟨n,pn,cap,hn⟩ := missing
  obtain ⟨c,pc,sc,r4,lt,below,bad,avoids⟩ :=
    localized_of_label_failure OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      (show ReachesOne 1 from ⟨0,rfl⟩) pn hn
  exact ⟨c,pc,sc,r4,lt.trans_le (Nat.mul_le_mul_left _ cap),below,bad,avoids⟩

/-- Paying only the original residual rooted comparisons below the cutoff
suffices for the stated finite ordinary interval. -/
theorem rooted_through_of_residual_prefix {Z : ℕ}
    (paid : ∀ c, 0 < c → S c → Residual4 c → V c < 196609*Z →
      TriplingAgreementBelowWith V ReachesOne c → Q ReachesOne c)
    (n : ℕ) (pn : 0 < n) (cap : n ≤ Z) : ReachesOne n := by
  by_contra h
  obtain ⟨c,pc,sc,r4,lt,below,bad,_⟩ := localized_of_missing_through ⟨n,pn,cap,h⟩
  exact bad (paid c pc sc r4 lt below)

#print axioms minimum_of_sparse_separation
#print axioms localized_of_label_failure
#print axioms localized_of_missing_through
#print axioms rooted_through_of_residual_prefix
end CollatzConjecture.OneFamilySparseLocalizedFailure
