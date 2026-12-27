import Collatz.Community.Ledger.Row314BoardT31SparseDescentClient

namespace CollatzConjecture.Row314JointRootedMinimum
open Row314CrossedFloorBatchCriterion (weight)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

/-- A common induction order on the same physical comparisons. -/
noncomputable def rank (b : ℕ) : ℕ := min (weight b) (2 * V b)

structure First (b : ℕ) : Prop where
  positive : 0 < b
  admissible : b % 9 = 1
  fails : ¬Q ReachesOne b
  earlier : ∀ d, 0 < d → d % 9 = 1 →
    (weight d < rank b ∨ 2 * V d < rank b) → Q ReachesOne d

theorem exists_first {n : ℕ} (pn : 0 < n) (miss : ¬ReachesOne n) :
    ∃ b, First b ∧ rank b < 2 * (196609 * n) := by
  classical
  obtain ⟨c,pc,sc,_,price,_,bad,_⟩ :=
    OneFamilySparseLocalizedFailure.localized_of_missing_through
      (Z := n) ⟨n,pn,le_rfl,miss⟩
  have profile := TriplingOneFamilySparseRequests.sparse_profile sc
  let Bad (r : ℕ) := ∃ b, rank b = r ∧ 0 < b ∧ b % 9 = 1 ∧ ¬Q ReachesOne b
  have witness : Bad (rank c) := ⟨c,rfl,pc,by omega,bad⟩
  have someBad : ∃ r, Bad r := ⟨_,witness⟩
  obtain ⟨b,eq,pos,adm,no⟩ := Nat.find_spec someBad
  have le : rank b ≤ rank c := eq ▸ Nat.find_min' someBad witness
  have cap : rank c ≤ 2 * V c := Nat.min_le_right _ _
  refine ⟨b,⟨pos,adm,no,?_⟩,by omega⟩
  intro d pd ad cheap
  by_contra hd
  have lower : rank d < rank b := by
    rcases cheap with w|v
    · exact lt_of_le_of_lt (Nat.min_le_left _ _) w
    · exact lt_of_le_of_lt (Nat.min_le_right _ _) v
  exact Nat.find_min someBad (eq ▸ lower) ⟨d,rfl,pd,ad,hd⟩

theorem three_below {b : ℕ} (h : First b) (three : weight b ≤ 2 * V b) :
    Row314CommonRank.Below weight ReachesOne b := by
  intro d pos adm cheaper
  apply h.earlier d pos adm (Or.inl ?_)
  simpa only [rank,min_eq_left three] using cheaper

theorem sparse_below {b : ℕ} (h : First b) (sparse : 2 * V b ≤ weight b) :
    TriplingAgreementBelowWith V ReachesOne b := by
  intro d pos adm cheaper
  apply h.earlier d pos adm (Or.inr ?_)
  rw [rank,min_eq_right sparse]
  omega

theorem sparse_branch {b : ℕ} (h : First b) (price : 2 * V b ≤ weight b) :
    S b ∧ Residual4 b ∧ TriplingAgreementBelowWith V ReachesOne b ∧
    (∀ A : ℕ → Prop, StepOn A → ¬A b) ∧
    (∀ d, 0 < d → d % 9 = 1 → weight d < 2 * b → Q ReachesOne d) := by
  have below := sparse_below h price
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have sb : S b := by
    by_contra off
    apply h.fails
    have vb : V b = 9 * 196609 * b := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right off
    have earlier (d : ℕ) (pd : 0 < d) (sd : S d) (lt : d < V b) : Q ReachesOne d := by
      have profile := TriplingOneFamilySparseRequests.sparse_profile sd
      apply below d pd (by omega)
      rwa [show V d = d from TriplingOneFamilySparseRequests.rank_at_sparse sd]
    have lo := OriginalSparseFirstFailure.paid_of_earlier inv earlier h.positive
      (by omega : 196609 * b ≤ V b)
    have hi := OriginalSparseFirstFailure.paid_of_earlier inv earlier
      (by have := h.positive; omega : 0 < 9*b-1) (by omega : 196609 * (9*b-1) ≤ V b)
    exact lo.trans hi.symm
  have avoid (A : ℕ → Prop) (paid : StepOn A) (hit : A b) : False :=
    h.fails (paid ReachesOne inv b h.positive sb hit below)
  have r4 : Residual4 b := by
    by_contra off
    exact avoid _ TriplingFullHorizonResidual.outside_r4_step off
  have vb : V b = b := TriplingOneFamilySparseRequests.rank_at_sparse sb
  refine ⟨sb,r4,below,avoid,?_⟩
  intro d pos adm cheaper
  apply h.earlier d pos adm (Or.inl ?_)
  rw [rank,min_eq_right price,vb]
  exact cheaper

/-- On the exact paid-address test, the smaller Sparse failure is available
inside the common induction order as soon as the Three rank is the buyer itself. -/
theorem excludes_marked_address (s : ℕ)
    (b : ℕ) (atAddress : b = Row314BoardPrefixRepresentatives.buyer
      (Row314BoardPrefixRepresentatives.markedIndex s))
    (h : First b) (three : weight b ≤ 2 * V b) (full : weight b = b) : False := by
  subst b
  apply h.fails
  apply Row314BoardT31SparseDescentClient.physical
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant s _ (three_below h three)
  intro c pc sc _ smaller _
  have profile := TriplingOneFamilySparseRequests.sparse_profile sc
  apply h.earlier c pc (by omega) (Or.inr ?_)
  rw [rank,min_eq_left three,full]
  omega

#print axioms exists_first
#print axioms three_below
#print axioms sparse_below
#print axioms sparse_branch
#print axioms excludes_marked_address
end CollatzConjecture.Row314JointRootedMinimum
