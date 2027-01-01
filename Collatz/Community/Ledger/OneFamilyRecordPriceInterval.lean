import Collatz.Community.Ledger.OneFamilySparseExactIssuer
import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

namespace CollatzConjecture.OneFamilyRecordPriceInterval

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V)
open OneFamilySparseMaximumIssuers (R18717 R18808)

/-- An original registration whose actual source guard survives and whose
physical buyer is no earlier than b. -/
def UnpricedSource (b m : ℕ) : Prop :=
  ∃ r ∈ paperRequests, ∃ t, source r t = m ∧
    drops m (Nat.size m) m = false ∧ b ≤ parent r t

/-- The named source and buyer use the same cofactor on an original maximum row. -/
def RecordSource (b m : ℕ) : Prop :=
  ∃ r t, (r = R18717 ∨ r = R18808) ∧ source r t = m ∧ b ≤ parent r t

def RootedBelow (P : ℕ → Prop) (L : ℕ) : Prop :=
  ∀ m, 0 < m → m < L → (P m ↔ P 1)

/-- Any missing label below L yields an actual live, unpriced source below
L for the same label. Only the original Below at the given Sparse b is used. -/
theorem missing {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b L : ℕ} (sb : S b) (below : TriplingAgreementBelowWith V P b)
    (gap : ¬RootedBelow P L) :
    ∃ m, 0 < m ∧ m < L ∧ UnpricedSource b m ∧ ¬(P m ↔ P 1) := by
  classical
  let A (m : ℕ) := P m ↔ P 1
  let F (m : ℕ) := 0 < m ∧ ¬A m
  have witness : ∃ x, F x ∧ x < L := by
    by_contra none
    apply gap
    intro x px xL
    by_contra fail
    exact none ⟨x,⟨px,fail⟩,xL⟩
  obtain ⟨x,fx,xL⟩ := witness
  have existsF : ∃ m, F m := ⟨x,fx⟩
  let m := Nat.find existsF
  obtain ⟨pm,bad⟩ : F m := Nat.find_spec existsF
  have mx : m ≤ x := Nat.find_min' existsF fx
  have prior (y : ℕ) (py : 0 < y) (ym : y < m) : A y := by
    by_contra h
    exact Nat.find_min existsF ym (show F y from ⟨py,h⟩)
  have invA (y : ℕ) : A y ↔ A (shortcutStep y) := iff_congr (inv y) Iff.rfl
  obtain ⟨r,reg,t,atM,survives,pc,sc,_,rankc,_,_,diff⟩ :=
    OneFamilySparseExactIssuer.request_at_least_failure invA (show A 1 from Iff.rfl) pm bad prior
  have high : b ≤ parent r t := by
    by_contra! earlier
    have rankb : V b = b := rank_at_sparse sb
    have cheap : V (parent r t) < V b := by
      rw [rankc, rankb]
      exact earlier
    have mod144 := sparse_profile (fuel := Nat.size) (rays := paperRequests) sc
    exact diff (iff_congr (below _ pc (by omega) cheap) Iff.rfl)
  exact ⟨m,pm,lt_of_le_of_lt mx xL,⟨r,reg,t,atM,survives _,high⟩,bad⟩

/-- A source classification may depend on b and L. When it leaves only the
two original record families, their live unpriced sources suffice. -/
theorem rooted_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b L : ℕ} (sb : S b) (below : TriplingAgreementBelowWith V P b)
    (classified : ∀ m, 0 < m → m < L → UnpricedSource b m → RecordSource b m) :
    RootedBelow P L ↔
      ∀ m, 0 < m → m < L → RecordSource b m →
        drops m (Nat.size m) m = false → (P m ↔ P 1) := by
  constructor
  · intro rooted m pm mL _ _
    exact rooted m pm mL
  · intro onRecords
    by_contra gap
    obtain ⟨m,pm,mL,live,opposite⟩ := missing inv sb below gap
    have record := classified m pm mL live
    obtain ⟨_,_,_,_,guard,_⟩ := live
    exact opposite (onRecords m pm mL record guard)

#print axioms missing
#print axioms rooted_iff

end CollatzConjecture.OneFamilyRecordPriceInterval
