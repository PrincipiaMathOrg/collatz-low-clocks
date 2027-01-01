import Collatz.Community.Ledger.Row314PairedOppositeWindows
import Collatz.Community.Ledger.OneFamilySparseExactIssuer

namespace CollatzConjecture.Row314PairedOppositeIssuer

open OneFamilyChainEndToEnd (V)
open Row314CriticalOriginal (old)
open Row314OriginalPriceWindow (FirstOpposite)
open TriplingOneFamilySparseRequests (Q source parent drops)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
open Row314PairedOppositeWindows (CommonWindow)

/-- Original request at the same index, with disagreement of the original predicate. -/
def Issues (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∃ r ∈ paperRequests, ∃ t, source r t = m ∧ (∀ h, drops m h m = false) ∧
    let d := parent r t
    0 < d ∧ S d ∧ Residual4 d ∧ V d = d ∧ d < 196609*m ∧
      d ≤ 196608*m+212362 ∧ ¬Q P d

/-- Changing the Boolean reference label preserves agreement between any two ports. -/
theorem reference_agreement (A B R : Prop) : ((A ↔ R) ↔ (B ↔ R)) ↔ (A ↔ B) := by
  classical
  by_cases a : A <;> by_cases b : B <;> by_cases r : R <;> simp [a,b,r]

/-- The exact issuer theorem applies even when the predicate is false at one. -/
theorem issues_at_opposite {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {m : ℕ} (first : FirstOpposite P m) : Issues P m := by
  let E := fun x => P x ↔ P 1
  have einv : ∀ x, E x ↔ E (shortcutStep x) := fun x =>
    (reference_agreement _ _ _).2 (inv x)
  obtain ⟨r,mem,t,src,live,pos,sd,rd,price,cap,sharp,diff⟩ :=
    OneFamilySparseExactIssuer.request_at_least_failure (P := E)
      einv Iff.rfl first.1 first.2.1 first.2.2
  refine ⟨r,mem,t,src,live,pos,sd,rd,price,cap,sharp,?_⟩
  intro same
  apply diff
  exact (reference_agreement _ _ _).2 same

/-- The original Sparse payer in the common window is itself fourth-residual. -/
theorem sparse_payer_residual {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b c m : ℕ} (h : CommonWindow P b c m) (keep : S c) (bad : ¬Q P c) : Residual4 c := by
  let E := fun x => P x ↔ P 1
  have einv : ∀ x, E x ↔ E (shortcutStep x) := fun x =>
    (reference_agreement _ _ _).2 (inv x)
  apply OneFamilySparseExactIssuer.residual_of_local_separation (P := E)
    einv h.first.2.2 keep (h.sparse_rank ▸ h.sparse_price)
  intro same
  exact bad ((reference_agreement _ _ _).1 same)

/-- A separating original issuer at that least opposite clears both original price floors. -/
def PricedIssue (P : ℕ → Prop) (b c m : ℕ) : Prop :=
  ∃ r ∈ paperRequests, ∃ t, source r t = m ∧ (∀ h, drops m h m = false) ∧
    let d := parent r t
    0 < d ∧ S d ∧ Residual4 d ∧ V d = d ∧ old b ≤ old d ∧ c ≤ d ∧
      d < 196609*m ∧ d ≤ 196608*m+212362 ∧ ¬Q P d

theorem issued_above_both {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b c m : ℕ} (h : CommonWindow P b c m)
    (belowB : Row314CommonRank.Below old P b) (belowC : TriplingAgreementBelowWith V P c) :
    PricedIssue P b c m := by
  obtain ⟨r,mem,t,src,live,pos,sd,rd,rank,cap,sharp,diff⟩ := issues_at_opposite inv h.first
  have profile := TriplingOneFamilySparseRequests.sparse_profile sd
  have admissible : parent r t % 9 = 1 := by omega
  have lowB : old b ≤ old (parent r t) := by
    by_contra! cheaper
    exact diff (belowB _ pos admissible cheaper)
  have lowC : V c ≤ V (parent r t) := by
    by_contra! cheaper
    exact diff (belowC _ pos admissible cheaper)
  rw [h.sparse_rank,rank] at lowC
  exact ⟨r,mem,t,src,live,pos,sd,rd,rank,lowB,lowC,cap,sharp,diff⟩

end CollatzConjecture.Row314PairedOppositeIssuer
