import Collatz.Community.Ledger.Row314OriginalPriceWindow

namespace CollatzConjecture.Row314OriginalPeriodicAnchors
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open OneFamilyChainEndToEnd (V)
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow
set_option exponentiation.threshold 4096

/-- A physical meeting with a positive, affordable ordinary input. The two
clock offsets can be different. Each raw port can use its own input. -/
def At (C B X : ℕ) : Prop :=
  ∃ z i j : ℕ, 0<z ∧ C*z≤B ∧ shortcutStep^[i] X=shortcutStep^[j] z

theorem of_hit {C B X z i : ℕ} (pos : 0<z) (cost : C*z≤B)
    (hit : shortcutStep^[i] X=z) : At C B X :=
  ⟨z,i,0,pos,cost,hit⟩

private theorem labels {P : ℕ → Prop} (inv : Inv P) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

/-- The ordinary finite paths transport the original interval's payment to X. -/
theorem port {P : ℕ → Prop} {C B X : ℕ} (inv : Inv P)
    (interval : ∀ z, 0<z → C*z≤B → (P z ↔ P 1)) (anchor : At C B X) : P X ↔ P 1 := by
  obtain ⟨z,i,j,pos,cost,meet⟩ := anchor
  exact (labels inv i X).trans ((Iff.of_eq (congrArg P meet)).trans
    ((labels inv j z).symm.trans (interval z pos cost)))

theorem three_at {P : ℕ → Prop} {b : ℕ} (inv : Inv P) (cost : b≤old b)
    (below : Below old P b) (lo : At (2^1029) b b) (hi : At (2^1029) b (9*b-1)) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  have pay (z : ℕ) (pos : 0<z) (cash : 2^1029*z≤b) : P z ↔ P 1 :=
    Row314SignBudget.small inv below pos (Nat.le_trans cash cost)
  exact ⟨port inv pay lo,port inv pay hi⟩

/-- On the original raw Three Rows progression the named Below pays each port,
including marked and unmarked buyers. -/
theorem three {P : ℕ → Prop} (inv : Inv P) (u : ℕ)
    (below : Below old P (82+576*u))
    (lo : At (2^1029) (82+576*u) (82+576*u))
    (hi : At (2^1029) (82+576*u) (9*(82+576*u)-1)) :
    ThreeLowPairRank.Q P (82+576*u) := by
  obtain ⟨a,b⟩ := three_at inv (price_floor u) below lo hi
  exact a.trans b.symm

/-- The original Sparse rank always covers the physical buyer size.
Specializing to S retains the exact original Sparse price V b=b. -/
theorem sparse_at {P : ℕ → Prop} {b : ℕ} (inv : Inv P)
    (below : TriplingAgreementBelowWith V P b)
    (lo : At 196609 b b) (hi : At 196609 b (9*b-1)) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  have floor : b≤V b := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have pay (z : ℕ) (pos : 0<z) (cash : 196609*z≤b) : P z ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval (fuel:=Nat.size)
      OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below pos (Nat.le_trans cash floor)
  exact ⟨port inv pay lo,port inv pay hi⟩

theorem sparse {P : ℕ → Prop} {b : ℕ} (inv : Inv P)
    (below : TriplingAgreementBelowWith V P b)
    (lo : At 196609 b b) (hi : At 196609 b (9*b-1)) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨a,c⟩ := sparse_at inv below lo hi
  exact a.trans c.symm

#print axioms three
#print axioms sparse
end CollatzConjecture.Row314OriginalPeriodicAnchors
