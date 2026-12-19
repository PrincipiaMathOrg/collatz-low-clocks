import Collatz.Community.Ledger.Row314InvariantMinimaClient
import Mathlib.Data.Finset.Lattice.Fold

namespace CollatzConjecture.Row314InvariantMixedPath
open Row314CriticalOriginal (old Two)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (source parent drops)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)

/-- The low comparison at a possible first opposite m. -/
def ThreeCandidate (m b : ℕ) : Prop :=
  0<b ∧ Two old b ∧ b≤old b ∧ m≤4*b-1 ∧ old b<2^1029*m

/-- An original retained fourth-residual buyer, bound to the exact source and finite horizon. -/
def SparseCandidate (H m d : ℕ) : Prop :=
  0<d ∧ S d ∧ Residual4 d ∧ V d=d ∧ m≤4*d-1 ∧ d<196609*m ∧ d≤196608*m+212362 ∧
    ∃ r∈paperRequests, ∃ t, source r t=m ∧ parent r t=d ∧ drops m H m=false

def Low (N : ℕ) (cut : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ m, 1 < m ∧ m≤N ∧ m%2=1 ∧ ThreeCandidate m b ∧ old b<cut m

def High (N H : ℕ) (cut : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ m, 1 < m ∧ m≤N ∧ m%2=1 ∧ SparseCandidate H m d ∧ cut m<old d

/-- The added comparison headers form a finite set even with the original Three price. -/
noncomputable def payers (N H : ℕ) (cut : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range ((2^1029+196609)*N)).filter (fun b => Low N cut b ∨ High N H cut b)

private theorem mem_low {N H b : ℕ} {cut : ℕ → ℕ} (h : Low N cut b) :
    b∈payers N H cut := by
  classical
  change b∈(Finset.range ((2^1029+196609)*N)).filter _
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Or.inl h⟩
  obtain ⟨m,_,mn,_,⟨_,_,floor,_,wb⟩,_⟩ := h
  exact ((floor.trans_lt wb).trans_le (Nat.mul_le_mul_left _ mn)).trans_le
    (Nat.mul_le_mul_right N (Nat.le_add_right _ _))

private theorem mem_high {N H d : ℕ} {cut : ℕ → ℕ} (h : High N H cut d) :
    d∈payers N H cut := by
  classical
  change d∈(Finset.range ((2^1029+196609)*N)).filter _
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Or.inr h⟩
  obtain ⟨m,_,mn,_,⟨_,_,_,_,_,cap,_,_⟩,_⟩ := h
  exact (cap.trans_le (Nat.mul_le_mul_left _ mn)).trans_le
    (Nat.mul_le_mul_right N (Nat.le_add_left _ _))

private theorem above_one {P : ℕ → Prop} {m : ℕ}
    (first : Row314OriginalPriceWindow.FirstOpposite P m) : 1 < m := by
  by_contra! small
  have pos := first.1
  exact first.2.1 (by rw [show m=1 by omega])

/-- Finite undirected walks along ordinary shortcuts and the displayed finite set of pairs. -/
inductive Path (N H : ℕ) (cut : ℕ → ℕ) : ℕ → ℕ → Prop where
  | stay (a : ℕ) : Path N H cut a a
  | step (a : ℕ) : Path N H cut a (shortcutStep a)
  | buy (a : ℕ) (h : a∈payers N H cut) : Path N H cut a (9*a-1)
  | reverse {a b : ℕ} : Path N H cut a b → Path N H cut b a
  | append {a b c : ℕ} : Path N H cut a b → Path N H cut b c → Path N H cut a c

/-- Every target through N has a finite walk, for every original source-dependent tariff
cut and every finite no-drop horizon. Both inequalities at the tariff boundary are strict. -/
theorem connected {N n : ℕ} (pn : 0<n) (bound : n≤N) (H : ℕ) (cut : ℕ → ℕ) :
    Path N H cut 1 n := by
  classical
  by_contra disconnected
  let P := fun a => Path N H cut 1 a
  have inv (a : ℕ) : P a ↔ P (shortcutStep a) :=
    ⟨fun p => p.append (.step a), fun p => p.append (.reverse (.step a))⟩
  have diff : ¬(P n ↔ P 1) := fun h => disconnected (h.mpr (.stay 1))
  obtain ⟨x,s,m,p,least,mn,odd,price,upper,_,_,r,mem,t,src,noDrop,
    pd,sd,rd,rank,strict,_,cap,sharp,bad,du,_⟩ :=
    Row314InvariantMinimaClient.witnesses inv pn diff
  have upto : m≤N := mn.trans bound
  have paid (a : ℕ) (inSet : a∈payers N H cut) : TriplingOneFamilySparseRequests.Q P a :=
    ⟨fun w => w.append (.buy a inSet), fun w => w.append (.reverse (.buy a inSet))⟩
  by_cases cheap : old x<cut m
  · exact p.three.fail.2.2 (paid x (mem_low ⟨m,(above_one least),upto,odd,
      ⟨p.three.fail.1,p.raw,Row314InvariantMinima.three_floor p,upper,price⟩,cheap⟩))
  · exact bad (paid _ (mem_high ⟨m,(above_one least),upto,odd,
      ⟨pd,sd,rd,rank,du,cap,sharp,r,mem,t,src,rfl,noDrop H⟩,
      (Nat.le_of_not_gt cheap).trans_lt strict⟩))

/-- Paying just the listed finite comparisons transports the invariant to every positive
target in the prefix. The ordinary steps carry the given invariant at no cost. -/
theorem labels_through {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {N H : ℕ} {cut : ℕ → ℕ}
    (payments : ∀ b∈payers N H cut, TriplingOneFamilySparseRequests.Q P b)
    {n : ℕ} (positive : 0<n) (upto : n≤N) : P n ↔ P 1 := by
  have transport {a b : ℕ} (walk : Path N H cut a b) : P a ↔ P b := by
    induction walk with
    | stay _ => rfl
    | step a => exact inv a
    | buy a h => exact payments a h
    | reverse _ ih => exact ih.symm
    | append _ _ ih jh => exact ih.trans jh
  exact (transport (connected positive upto H cut)).symm

/-- Exact separation criterion on two finite issuer lists. An empty high list sets the
canonical cutoff to zero. Equality between the two unpaid costs is allowed. -/
theorem cut_iff (A B : Finset ℕ) (paid : ℕ → Prop) :
    (∃ w, (∀ a∈A, ¬paid a → w≤old a) ∧ (∀ b∈B, ¬paid b → old b≤w)) ↔
    (∀ a∈A, ¬paid a → ∀ b∈B, ¬paid b → old b≤old a) := by
  classical
  constructor
  · rintro ⟨w,low,high⟩ a ha na b hb nb
    exact (high b hb nb).trans (low a ha na)
  · intro order
    let unknown := B.filter (fun b => ¬paid b)
    refine ⟨unknown.sup old,?_,?_⟩
    · intro a ha na
      apply Finset.sup_le
      intro b hb
      obtain ⟨mem,nb⟩ := Finset.mem_filter.mp hb
      exact order a ha na b mem nb
    · intro b hb nb
      exact Finset.le_sup (s:=unknown) (f:=old) (Finset.mem_filter.mpr ⟨hb,nb⟩)

theorem disjoint_sides {m H n b : ℕ} (l : ThreeCandidate m b) (h : SparseCandidate H n b) : False := by
  have left := l.2.1.1
  have right := TriplingOneFamilySparseRequests.sparse_profile h.2.1
  omega

/-- The finite bipartite comparison relation. A physical buyer can appear at many m. -/
def Cross (N H x d : ℕ) : Prop := ∃ m, 1 < m ∧ m≤N ∧ m%2=1 ∧
    ThreeCandidate m x ∧ SparseCandidate H m d ∧ old x<old d

/-- A set of already paid, distinct physical buyers covers every crossing precisely
when it contains the whole payer union of a single cutoff per possible source. -/
theorem cover_iff {N H : ℕ} (Paid : ℕ → Prop) :
    (∀ x d, Cross N H x d → Paid x ∨ Paid d) ↔
      ∃ cut, ∀ b∈payers N H cut, Paid b := by
  classical
  constructor
  · intro cover
    let unpaid (m : ℕ) := (Finset.range (196609*m)).filter (fun d => SparseCandidate H m d ∧ ¬Paid d)
    let cut (m : ℕ) := (unpaid m).sup old
    refine ⟨cut,?_⟩
    intro b mem
    have choice := (Finset.mem_filter.mp (show b∈(Finset.range ((2^1029+196609)*N)).filter
      (fun c => Low N cut c ∨ High N H cut c) from mem)).2
    by_contra bad
    rcases choice with ⟨m,pm,mn,odd,l,cheap⟩|⟨m,_,_,_,h,high⟩
    · have upper : cut m≤old b := by
        apply Finset.sup_le
        intro d hd
        have parts := (Finset.mem_filter.mp (show d∈(Finset.range (196609*m)).filter
          (fun y => SparseCandidate H m y ∧ ¬Paid y) from hd)).2
        by_contra! rises
        exact (cover b d ⟨m,pm,mn,odd,l,parts.1,rises⟩).elim bad parts.2
      exact (Nat.not_lt_of_ge upper) cheap
    · have joined : b∈unpaid m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr h.2.2.2.2.2.1, h, bad⟩
      exact (Nat.not_lt_of_ge (Finset.le_sup (f:=old) joined)) high
  · rintro ⟨cut,paid⟩ x d ⟨m,pm,mn,odd,l,h,strict⟩
    by_cases cheap : old x<cut m
    · exact Or.inl (paid x (mem_low ⟨m,pm,mn,odd,l,cheap⟩))
    · exact Or.inr (paid d (mem_high ⟨m,pm,mn,odd,h,(Nat.le_of_not_gt cheap).trans_lt strict⟩))

/-- At each possible first opposite it suffices to check the order of the unpaid
Three and Sparse candidates, without guessing an actual least failing label or a cutoff. -/
theorem prefix_of_unpaid_order {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {N H : ℕ} {Paid : ℕ → Prop} (sound : ∀ b, Paid b → TriplingOneFamilySparseRequests.Q P b)
    (order : ∀ m, 1 < m → m≤N → m%2=1 → ∀ b, ThreeCandidate m b → ¬Paid b →
      ∀ d, SparseCandidate H m d → ¬Paid d → old d≤old b)
    {n : ℕ} (positive : 0<n) (upto : n≤N) : P n ↔ P 1 := by
  classical
  by_contra diff
  obtain ⟨x,s,m,p,least,mn,odd,price,upper,_,_,r,mem,t,src,noDrop,
    pd,sd,rd,rank,strict,_,cap,sharp,bad,du,_⟩ :=
    Row314InvariantMinimaClient.witnesses inv positive diff
  have low : ThreeCandidate m x :=
    ⟨p.three.fail.1,p.raw,Row314InvariantMinima.three_floor p,upper,price⟩
  have high : SparseCandidate H m (parent r t) :=
    ⟨pd,sd,rd,rank,du,cap,sharp,r,mem,t,src,rfl,noDrop H⟩
  exact (Nat.not_le_of_lt strict) (order m (above_one least) (mn.trans upto) odd x low
    (fun h => p.three.fail.2.2 (sound x h)) (parent r t) high (fun h => bad (sound _ h)))

/-- The cutoff criterion with the actual two original Below hypotheses. The high side
can pay the minimum Sparse payer with its own Below, or pay its exact separated issuer
directly. No Below hypothesis at the possibly larger issued buyer is introduced. -/
theorem prefix_of_original_payments {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {N H : ℕ} (cut : ℕ → ℕ)
    (lowPay : ∀ m, 1 < m → m≤N → m%2=1 → ∀ b, ThreeCandidate m b → old b<cut m →
      Row314CommonRank.Below old P b → TriplingOneFamilySparseRequests.Q P b)
    (highPay : ∀ m, 1 < m → m≤N → m%2=1 → ∀ b s d, ThreeCandidate m b →
      0<s → S s → Residual4 s → V s=s → m≤4*s-1 → s<196609*m → s≤d →
      SparseCandidate H m d → cut m≤old b → old b<old s → old b<old d →
      Row314CommonRank.Below old P b → TriplingAgreementBelowWith V P s →
      TriplingOneFamilySparseRequests.Q P s ∨ TriplingOneFamilySparseRequests.Q P d)
    {n : ℕ} (positive : 0<n) (upto : n≤N) : P n ↔ P 1 := by
  classical
  by_contra diff
  obtain ⟨x,s,m,p,least,mn,odd,price,upper,scap,supper,r,mem,t,src,noDrop,
    pd,sd,rd,rank,strict,order,cap,sharp,bad,du,_⟩ :=
    Row314InvariantMinimaClient.witnesses inv positive diff
  have lm : ThreeCandidate m x :=
    ⟨p.three.fail.1,p.raw,Row314InvariantMinima.three_floor p,upper,price⟩
  have hm : SparseCandidate H m (parent r t) :=
    ⟨pd,sd,rd,rank,du,cap,sharp,r,mem,t,src,rfl,noDrop H⟩
  by_cases low : old x<cut m
  · exact p.three.fail.2.2 (lowPay m (above_one least) (mn.trans upto) odd x lm low
      (Row314InvariantMinima.below p.three))
  · exact (highPay m (above_one least) (mn.trans upto) odd x s (parent r t) lm
      p.sparse.fail.1 p.live p.fourth p.physical supper scap order hm
      (Nat.le_of_not_gt low) p.strictThree strict (Row314InvariantMinima.below p.three)
      (Row314InvariantMinima.below p.sparse)).elim p.sparse.fail.2.2 bad

/-- A funded comparison set certifies ordinary convergence through its target bound. -/
theorem rooted_through {N H : ℕ} {cut : ℕ → ℕ}
    (payments : ∀ b∈payers N H cut, TriplingOneFamilySparseRequests.Q ReachesOne b)
    {n : ℕ} (positive : 0<n) (upto : n≤N) : ReachesOne n :=
  (labels_through OneFamilyChainEndToEnd.reachesOne_shortcut_invariant payments positive upto).mpr ⟨0,rfl⟩

#print axioms rooted_through
#print axioms disjoint_sides
#print axioms prefix_of_original_payments
#print axioms cover_iff
#print axioms cut_iff
#print axioms prefix_of_unpaid_order
#print axioms connected
#print axioms labels_through
end CollatzConjecture.Row314InvariantMixedPath
