import Collatz.Community.Ledger.Row314JointRepresentativeCases
import Collatz.Community.Ledger.Row314MarkedIssuerSparseCut
import Collatz.Community.Ledger.HeightOneSparseSixCharge
import Collatz.Community.Ledger.OneFamilySparseBinaryJacobi

namespace CollatzConjecture.Row314JointPhysicalCharges
open Row314BoardChargePartition (cell packet charge Member)
open Row314JointRepresentativeCases (ThreeCases SparseCase)
open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Mark Base)
open Row314CrossedFloorBatchCriterion (weight Remaining)
open Row314BoardOriginalRemaining (Required)
open Row314MarkedIssuerSparseCut (small owner)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open HeightOneSparseJacobiOriginal (Accepts)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev boardIndex (i : Fin 19) : Fin 35 := ⟨i.val, by omega⟩
def chargeRadius (i : Fin 19) : ℕ := 82+576*(cell (boardIndex i)).residue
def modulus (i : Fin 19) : ℕ := 2^(i.val+7)*3^2

/-- Read the positive coefficient at the physical buyer degree. -/
theorem degree_selects (i : Fin 19) (u : ℕ) :
    Accepts (parent (2*u)) (chargeRadius i) (modulus i) ↔ Member (boardIndex i) u := by
  have shape : ∀ a : Fin 19,
      modulus a = 576*(cell (boardIndex a)).stride ∧
      (cell (boardIndex a)).residue < (cell (boardIndex a)).stride := by decide +kernel
  obtain ⟨step,good⟩ := shape i
  rw [show Accepts (parent (2*u)) (chargeRadius i) (modulus i) ↔
      ∃ j, parent (2*u) = chargeRadius i + modulus i*j from
      HeightOneSparseJacobiOriginal.actual_membership _ _ _ _]
  unfold Member
  rw [step]
  constructor
  · rintro ⟨j,addr⟩
    have scaled := Nat.mul_assoc 576 (cell (boardIndex i)).stride j
    unfold parent chargeRadius at addr
    have eqn : u=(cell (boardIndex i)).residue + (cell (boardIndex i)).stride*j := by omega
    rw [eqn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt good]
  · intro m
    refine ⟨u/(cell (boardIndex i)).stride,?_⟩
    have addr := Nat.mod_add_div u (cell (boardIndex i)).stride
    rw [m] at addr
    unfold parent chargeRadius
    rw [Nat.mul_assoc]
    omega

def SparsePrior (b : ℕ) : Prop := ∀ c, 0<c → S c → Residual4 c → 2*V c < b →
  TriplingAgreementBelowWith V ReachesOne c → Q ReachesOne c

def SmallSource (b : ℕ) : Prop := ∃ h, Guard h ∧ Base Extra h ∧ h%8=7 ∧
  Row314CostedPointed.terminal h b ∧ parent h=owner (h/8) ∧ b < 393218*(9*small (h/8))

theorem interval_of_prior {b : ℕ} (prior : SparsePrior b) {x : ℕ} (pos : 0<x)
    (price : 393218*x ≤ b) : ReachesOne x := by
  by_contra miss
  obtain ⟨c,pc,sc,r4,lt,below,no,_⟩ :=
    OneFamilySparseLocalizedFailure.localized_of_missing_through (Z:=x) ⟨x,pos,le_rfl,miss⟩
  exact no (prior c pc sc r4 (by omega) below)

theorem required_size {h b : ℕ} (gd : Guard h) (res : Base Extra h) (phase : h%8=7)
    (prior : SparsePrior b) : b < 393218*(9*small (h/8)) := by
  obtain ⟨x,px,cap,miss⟩ := Row314MarkedIssuerSparseCut.actual_nonreach gd res phase
  by_contra excess
  exact miss (interval_of_prior prior px (by omega))

theorem selected_source {b : ℕ} (mark : Mark Extra b) (prior : SparsePrior b) : SmallSource b := by
  obtain ⟨h,gd,res,phase,term,eqn,_⟩ := Row314MarkedIssuerSparseCut.marked_witness mark
  exact ⟨h,gd,res,phase,term,eqn,required_size gd res phase prior⟩

/-- All twenty registered B14 progressions at node 3629, slot 8 share
this one physical buyer/issuer equation. -/
theorem excludes_3629 {h b : ℕ} (gd : Guard h) (res : Base Extra h) (phase : h%8=7)
    (physical : b = 18874368*parent h+11300626) (prior : SparsePrior b) : False := by
  have bound := required_size gd res phase prior
  unfold parent at physical
  unfold small at bound
  omega

def Unread (b : ℕ) : Prop := ¬HeightOneSparseSixCharge.Hits b ∧
  ¬OneFamilySparseBinaryJacobi.Extended b

/-- The only two groups still requiring a proof. Both use the original buyer. -/
def MarkedRows : Prop := ∀ i : Fin 19, i.val ≠ 15 → ∀ u,
  Accepts (parent (2*u)) (chargeRadius i) (modulus i) → Mark Extra (parent (2*u)) →
  SmallSource (parent (2*u)) → SparsePrior (parent (2*u)) → Required ReachesOne u

def UnreadSparse : Prop := ∀ b, 0<b → S b → Residual4 b → Unread b →
  TriplingAgreementBelowWith V ReachesOne b →
  (∀ d, 0<d → d%9=1 → weight d < 2*b → Q ReachesOne d) → Q ReachesOne b

theorem early_of_marked (rows : MarkedRows) : ThreeCases := by
  intro i ne u seen mark earlier
  have m : Member (boardIndex i) u := by
    rw [Row314BoardChargePartition.coefficient] at seen
    split at seen
    · assumption
    · simp at seen
  exact rows i ne u ((degree_selects i u).mpr m) mark (selected_source mark earlier) earlier

theorem sparse_of_unread (left : UnreadSparse) : SparseCase := by
  intro b pos src r4 below earlier
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  by_cases six : HeightOneSparseSixCharge.Hits b
  · obtain ⟨lo,hi⟩ := HeightOneSparseSixCharge.payment inv six below
    exact lo.trans hi.symm
  by_cases other : OneFamilySparseBinaryJacobi.Extended b
  · obtain ⟨lo,hi⟩ := OneFamilySparseBinaryJacobi.extended_payment inv other below
    exact lo.trans hi.symm
  exact left b pos src r4 ⟨six,other⟩ below earlier

theorem original_interfaces (rows : MarkedRows) (left : UnreadSparse) :
    Remaining ReachesOne ∧ StepOn Residual4 :=
  Row314JointRepresentativeCases.original_interfaces (early_of_marked rows) (sparse_of_unread left)

#print axioms degree_selects
#print axioms required_size
#print axioms excludes_3629
#print axioms original_interfaces
end CollatzConjecture.Row314JointPhysicalCharges
