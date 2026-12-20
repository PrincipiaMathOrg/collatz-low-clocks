import Collatz.Community.Ledger.Row314JointPhysicalCharges

namespace CollatzConjecture.Row314WeightedRepresentatives
open Row314CrossedFloorBatchCriterion (weight Remaining)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open Row314JointPhysicalCharges (Unread degree_selects chargeRadius modulus)
open Row314CommonRank (parent Guard)
open Row314NestedSiblingRule (Mark Base)
open Row314BoardOriginalRemaining (Required)
open Row314MarkedIssuerSparseCut (small owner)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- A componentwise positive integer exchange factor; both original Below ranks stay intact. -/
noncomputable def rank (M b : ℕ) := min (M*weight b) (V b)

structure First (M b : ℕ) : Prop where
  pos : 0 < b
  adm : b%9=1
  fail : ¬Q ReachesOne b
  prior : ∀ c, 0 < c → c%9=1 → (M*weight c < rank M b ∨ V c < rank M b) → Q ReachesOne c

theorem exists_first (M : ℕ) {n : ℕ} (pos : 0 < n) (miss : ¬ReachesOne n) : ∃ b, First M b := by
  classical
  obtain ⟨c,pc,sc,_,_,_,bad,_⟩ := OneFamilySparseLocalizedFailure.localized_of_missing_through
    (Z:=n) ⟨n,pos,le_rfl,miss⟩
  have profile := TriplingOneFamilySparseRequests.sparse_profile sc
  let Bad (r : ℕ) := ∃ b, rank M b=r ∧ 0<b ∧ b%9=1 ∧ ¬Q ReachesOne b
  have someBad : ∃ r, Bad r := ⟨_,c,rfl,pc,by omega,bad⟩
  obtain ⟨b,eq,p,a,no⟩ := Nat.find_spec someBad
  refine ⟨b,p,a,no,?_⟩
  intro y py ay earlier
  by_contra ny
  have less : rank M y < rank M b := by
    rcases earlier with lo|hi
    · exact lt_of_le_of_lt (Nat.min_le_left ..) lo
    · exact lt_of_le_of_lt (Nat.min_le_right ..) hi
  exact Nat.find_min someBad (eq ▸ less) ⟨y,rfl,py,ay,ny⟩

private theorem three_first {M b : ℕ} (pm : 0 < M) (h : First M b) (wins : M*weight b ≤ V b) :
    Row314JointRootedMinimum.First b ∧ weight b ≤ 2*V b := by
  have large : weight b ≤ M*weight b := Nat.le_mul_of_pos_left _ pm
  have w : weight b ≤ 2*V b := by omega
  refine ⟨⟨h.pos,h.adm,h.fail,?_⟩,w⟩
  intro y py ay earlier
  rw [Row314JointRootedMinimum.rank,min_eq_left w] at earlier
  apply h.prior y py ay
  rw [rank,min_eq_left wins]
  rcases earlier with lo|hi
  · exact Or.inl (Nat.mul_lt_mul_of_pos_left lo pm)
  · exact Or.inr (by omega)

def EarlierSparse (M b : ℕ) : Prop := ∀ c, 0<c → S c → Residual4 c → V c < M*b →
  TriplingAgreementBelowWith V ReachesOne c → Q ReachesOne c

theorem root_interval {M b : ℕ} (earlier : EarlierSparse M b) {x : ℕ} (p : 0<x)
    (cash : 196609*x ≤ M*b) : ReachesOne x := by
  by_contra miss
  obtain ⟨c,pc,sc,rc,price,below,bad,_⟩ := OneFamilySparseLocalizedFailure.localized_of_missing_through
    (Z:=x) ⟨x,p,le_rfl,miss⟩
  exact bad (earlier c pc sc rc (by omega) below)

def Issuer (M b : ℕ) : Prop := ∃ h, Guard h ∧ Base Extra h ∧ h%8=7 ∧
  Row314CostedPointed.terminal h b ∧ parent h=owner (h/8) ∧ M*b < 196609*(9*small (h/8))

def Rows (M : ℕ) : Prop := ∀ i : Fin 19, i.val≠15 → ∀ u,
  HeightOneSparseJacobiOriginal.Accepts (parent (2*u)) (chargeRadius i) (modulus i) →
  Mark Extra (parent (2*u)) → Issuer M (parent (2*u)) → EarlierSparse M (parent (2*u)) →
  Required ReachesOne u

def Sparse (M : ℕ) : Prop := ∀ b, 0 < b → S b → Residual4 b → Unread b →
  TriplingAgreementBelowWith V ReachesOne b →
  (∀ d, 0 < d → d%9=1 → M*weight d < b → Q ReachesOne d) → Q ReachesOne b

private theorem tail : ∀ i : Fin 35, 19 ≤ i.val →
    (Row314BoardChargePartition.cell i).residue%524288=355491 ∧
    (Row314BoardChargePartition.cell i).stride%524288=0 := by decide +kernel

private theorem handle_three {M b : ℕ} (pm : 0 < M) (h : First M b) (wins : M*weight b ≤ V b)
    (rows : Rows M) : False := by
  obtain ⟨h2,w⟩ := three_first pm h wins
  have below := Row314JointRootedMinimum.three_below h2 w
  let act : Row314CriticalTransfer.Active weight b :=
    ⟨⟨h.pos,h.adm⟩,ReachesOne,OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,below,h.fail⟩
  obtain ⟨_,full,mark⟩ := Row314MixedFirstMark.actual_mark act w
  change weight b = b at full
  have earlier : EarlierSparse M b := by
    intro c p s _ cheap _
    have profile := TriplingOneFamilySparseRequests.sparse_profile s
    exact h.prior c p (by omega) (Or.inr (by rwa [rank,min_eq_left wins,full]))
  obtain ⟨g,gd,res,ph,term,ownerEq,_⟩ := Row314MarkedIssuerSparseCut.marked_witness mark
  obtain ⟨x,px,bound,miss⟩ := Row314MarkedIssuerSparseCut.actual_nonreach gd res ph
  have size : M*b < 196609*(9*small (g/8)) := by
    by_contra! tooMuch
    exact miss (root_interval earlier px (by omega))
  have issuer : Issuer M b := ⟨g,gd,res,ph,term,ownerEq,size⟩
  obtain ⟨k,addr,guard,call,unpaid,uncovered⟩ := Row314CriticalOriginal.critical act
  obtain ⟨u,ku⟩ : ∃ u, k=2*u := ⟨k/2,by unfold parent at addr; omega⟩
  subst k
  have no : ¬Required ReachesOne u := by
    intro ready
    apply h.fail
    rw [addr] at below ⊢
    exact ready guard call unpaid uncovered below
  obtain ⟨i,mem,_⟩ := Row314BoardChargePartition.total u
  have rep := Nat.mod_add_div u (Row314BoardChargePartition.cell i).stride
  change u % (Row314BoardChargePartition.cell i).stride=(Row314BoardChargePartition.cell i).residue at mem
  rw [mem] at rep
  by_cases inside : i.val < 19
  · by_cases b16 : i.val=15
    · have eqn : i=15 := Fin.ext b16
      subst i
      apply no
      rw [←rep]
      exact Row314BoardB16Family.b16 ReachesOne _
    · exact no (rows ⟨i.val,inside⟩ b16 u ((degree_selects ⟨i.val,inside⟩ u).mpr mem)
        (addr ▸ mark) (addr ▸ issuer) (addr ▸ earlier))
  · obtain ⟨r,d⟩ := tail i (by omega)
    have residue : u%524288=355491 := by
      calc
        _ = ((Row314BoardChargePartition.cell i).residue+
            (Row314BoardChargePartition.cell i).stride*(u/(Row314BoardChargePartition.cell i).stride))%524288 :=
          congrArg (· % 524288) rep.symm
        _ = _ := by simp [Nat.add_mod,Nat.mul_mod,r,d]
    have eqn : b=204762898+301989888*(u/524288) := by
      have expand := Nat.mod_add_div u 524288
      unfold parent at addr
      omega
    exact Row314JointRepresentativeCases.excludes_prefix _ (eqn ▸ h2)

private theorem handle_sparse {M b : ℕ} (h : First M b) (wins : V b ≤ M*weight b)
    (left : Sparse M) : False := by
  have below : TriplingAgreementBelowWith V ReachesOne b := by
    intro c pc ac cheap
    exact h.prior c pc ac (Or.inr (by rwa [rank,min_eq_right wins]))
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have sb : S b := by
    by_contra off
    apply h.fail
    have vb : V b=9*196609*b := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right off
    have paid (d : ℕ) (pd : 0<d) (sd : S d) (lt : d<V b) : Q ReachesOne d := by
      have profile := TriplingOneFamilySparseRequests.sparse_profile sd
      apply below d pd (by omega)
      rwa [show V d=d from TriplingOneFamilySparseRequests.rank_at_sparse sd]
    have lo := OriginalSparseFirstFailure.paid_of_earlier inv paid h.pos (by omega : 196609*b≤V b)
    have hi := OriginalSparseFirstFailure.paid_of_earlier inv paid
      (by have := h.pos; omega : 0<9*b-1) (by omega : 196609*(9*b-1)≤V b)
    exact lo.trans hi.symm
  have r4 : Residual4 b := by
    by_contra off
    exact h.fail (TriplingFullHorizonResidual.outside_r4_step ReachesOne inv b h.pos sb off below)
  apply h.fail
  by_cases six : HeightOneSparseSixCharge.Hits b
  · obtain ⟨lo,hi⟩ := HeightOneSparseSixCharge.payment inv six below
    exact lo.trans hi.symm
  by_cases two : OneFamilySparseBinaryJacobi.Extended b
  · obtain ⟨lo,hi⟩ := OneFamilySparseBinaryJacobi.extended_payment inv two below
    exact lo.trans hi.symm
  apply left b h.pos sb r4 ⟨six,two⟩ below
  intro d p a cheaper
  exact h.prior d p a (Or.inl (by rwa [rank,min_eq_right wins,
    show V b = b from TriplingOneFamilySparseRequests.rank_at_sparse sb]))

theorem reaches {M : ℕ} (pm : 0<M) (rows : Rows M) (left : Sparse M)
    (n : ℕ) (p : 0<n) : ReachesOne n := by
  by_contra miss
  obtain ⟨b,h⟩ := exists_first M p miss
  by_cases w : M*weight b ≤ V b
  · exact handle_three pm h w rows
  · exact handle_sparse h (by omega) left

private theorem complete (all : ∀ n, 0 < n → ReachesOne n) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  apply Row314JointPhysicalCharges.original_interfaces
  · intro _ _ u _ _ _ _ _ _ _ _ _
    exact ⟨fun _ => all _ (by unfold parent; omega),fun _ => all _ (by unfold parent; omega)⟩
  · intro b p _ _ _ _ _
    exact ⟨fun _ => all _ (by omega),fun _ => all _ p⟩

theorem original_interfaces {M : ℕ} (pm : 0<M) (rows : Rows M) (left : Sparse M) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := complete (reaches pm rows left)

/-- A uniform physical bound on the actual terminal licences removes the
entire Three Rows branch at this exchange factor. -/
theorem sparse_only_of_issuer_prices {M : ℕ} (pm : 0 < M) (left : Sparse M)
    (prices : ∀ u h, Guard h → Base Extra h → h%8=7 →
      Row314CostedPointed.terminal h (parent (2*u)) →
      parent h=owner (h/8) → 196609*(9*small (h/8)) ≤ M*parent (2*u)) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  apply original_interfaces pm _ left
  intro _ _ u _ _ issuer _
  obtain ⟨h,gd,res,phase,term,eqn,cheap⟩ := issuer
  exact False.elim ((Nat.not_lt_of_ge (prices u h gd res phase term eqn)) cheap)

/-- The original off-support Sparse rank itself supplies this baseline
without a census of terminal marks. -/
theorem large_reaches {M : ℕ} (big : 1769481 ≤ M) (left : Sparse M)
    (n : ℕ) (p : 0 < n) : ReachesOne n := by
  by_contra miss
  obtain ⟨b,h⟩ := exists_first M p miss
  by_cases wins : V b ≤ M*weight b
  · exact handle_sparse h wins left
  · obtain ⟨h2,w⟩ := three_first (by omega : 0 < M) h (by omega)
    let act : Row314CriticalTransfer.Active weight b :=
      ⟨⟨h.pos,h.adm⟩,ReachesOne,OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
        Row314JointRootedMinimum.three_below h2 w,h.fail⟩
    have full := (Row314MixedFirstMark.actual_mark act w).2.1
    change weight b = b at full
    have cap : V b ≤ 1769481*b := by
      unfold V TriplingOneFamilySparseRequests.rank
      split <;> omega
    rw [full] at wins
    exact wins (cap.trans (Nat.mul_le_mul_right b big))

theorem sparse_only_baseline {M : ℕ} (big : 1769481 ≤ M) (left : Sparse M) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := complete (large_reaches big left)

#print axioms sparse_only_baseline
#print axioms sparse_only_of_issuer_prices
#print axioms exists_first
#print axioms root_interval
#print axioms original_interfaces
end CollatzConjecture.Row314WeightedRepresentatives
