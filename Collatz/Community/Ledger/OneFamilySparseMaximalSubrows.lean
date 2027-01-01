import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilySparseTwoSiblings

namespace CollatzConjecture.OneFamilySparseMaximalSubrows
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open private contact label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings

inductive Row | first | second deriving DecidableEq

structure Data where
  sourceBase : ℕ
  sourceStride : ℕ
  buyerBase : ℕ
  buyerStride : ℕ
  lowerBase : ℕ
  lowerStride : ℕ
  upperBase : ℕ
  upperStride : ℕ
  upperClock : ℕ

def profile : Row → Data
  | .first => ⟨75145800475, 78364164096, 14774265540001162, 15407021574586368, 63404269151, 66119763456, 65897213951, 68719476736, 32⟩
  | .second => ⟨262230812443, 2821109907456, 51556675573005706, 554652776685109248, 221257247999, 2380311484416, 204405951487, 2199023255552, 35⟩

def source (r : Row) (t : ℕ) := (profile r).sourceBase+(profile r).sourceStride*t
def buyer (r : Row) (t : ℕ) := (profile r).buyerBase+(profile r).buyerStride*t
def sibling (r : Row) (t : ℕ) := 288*source r t+298
def lowSender (r : Row) (t : ℕ) := (profile r).lowerBase+(profile r).lowerStride*t
def upSender (r : Row) (t : ℕ) := (profile r).upperBase+(profile r).upperStride*t

theorem lower_clock (r : Row) (t : ℕ) :
    shortcutStep^[3] (lowSender r t)=shortcutStep^[24] (buyer r t) := by
  cases r <;> apply contact <;> decide +kernel

theorem upper_clock (r : Row) (t : ℕ) :
    shortcutStep^[(profile r).upperClock] (upSender r t)=shortcutStep^[26] (9*buyer r t-1) := by
  have pos : 0 < (profile r).buyerBase := by cases r <;> decide +kernel
  have eqn : 9*buyer r t-1 = 9*(profile r).buyerBase-1+9*(profile r).buyerStride*t := by
    simp only [buyer,Nat.mul_add, ←Nat.mul_assoc]
    omega
  rw [eqn]
  cases r <;> apply contact <;> decide +kernel

theorem prices (r : Row) (t : ℕ) : 0<lowSender r t ∧ 196609*lowSender r t<buyer r t ∧
    0<upSender r t ∧ 196609*upSender r t<buyer r t ∧ buyer r t<196609*source r t := by
  cases r <;> simp [lowSender,upSender,buyer,source,profile] <;> omega

theorem contacts {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : Row) (t : ℕ) :
    (P (buyer r t) ↔ P (lowSender r t)) ∧ (P (9*buyer r t-1) ↔ P (upSender r t)) := by
  constructor
  · apply (label inv 24 _).trans
    rw [←lower_clock]
    exact (label inv 3 _).symm
  · apply (label inv 26 _).trans
    rw [←upper_clock]
    exact (label inv (profile r).upperClock _).symm

def Hits (b : ℕ) := ∃ r : Row, Accepts b (profile r).buyerBase (profile r).buyerStride

theorem reading (b : ℕ) (r : Row) : Accepts b (profile r).buyerBase (profile r).buyerStride ↔
    ∃ t, b=buyer r t := by
  cases r with
  | first => exact HeightOneSparseJacobiOriginal.actual_membership b _ 30 15
  | second => exact HeightOneSparseJacobiOriginal.actual_membership b _ 32 17

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (seen : Hits b) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  obtain ⟨r,flag⟩ := seen
  obtain ⟨t,rfl⟩ := (reading _ r).mp flag
  obtain ⟨pl,cl,pu,cu,_⟩ := prices r t
  obtain ⟨lo,hi⟩ := contacts inv r t
  have cash : buyer r t ≤ V (buyer r t) := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  exact ⟨lo.trans (TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pl (cl.le.trans cash)),
    hi.trans (TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pu (cu.le.trans cash))⟩

theorem original_step : StepOn (fun b => Residual4 b ∧ Hits b) := by
  intro P inv b _ _ h below
  obtain ⟨l,u⟩ := pay inv h.2 below
  exact l.trans u.symm

theorem remaining : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Hits b) := by
  constructor
  · intro solve P inv b hp ss h below; exact solve P inv b hp ss h.1 below
  · intro solve P inv b hp ss h below
    by_cases readout : Hits b
    · exact original_step P inv b hp ss ⟨h,readout⟩ below
    · exact solve P inv b hp ss ⟨h,readout⟩ below

theorem sibling_lower (r : Row) (t : ℕ) :
    shortcutStep^[10] (sibling r t)=shortcutStep^[5] (source r t) := by
  have eqn : sibling r t = (288*(profile r).sourceBase+298)+(288*(profile r).sourceStride)*t := by
    unfold sibling source
    ring
  rw [eqn]
  cases r <;> apply contact <;> decide +kernel

theorem sibling_upper (r : Row) (t : ℕ) :
    shortcutStep^[15] (9*sibling r t-1)=shortcutStep^[26] (9*buyer r t-1) := by
  have pos : 0 < (profile r).buyerBase := by cases r <;> decide +kernel
  have lo : 9*sibling r t-1 = (2592*(profile r).sourceBase+2681)+(2592*(profile r).sourceStride)*t := by
    simp only [sibling,source,Nat.mul_add,←Nat.mul_assoc,show (9:ℕ)*288=2592 from rfl]
    omega
  have hi : 9*buyer r t-1 = (9*(profile r).buyerBase-1)+(9*(profile r).buyerStride)*t := by
    simp only [buyer,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [lo,hi]
  cases r <;> apply contact <;> decide +kernel

/-- At a least failed source the cheaper sibling is forced; the proof uses no Below at either buyer. -/
theorem exact_separator {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : Row) (t : ℕ)
    (bad : ¬P (source r t)) (prior : ∀ y, 0<y → y<source r t → P y) :
    P (buyer r t) ∧ P (9*buyer r t-1) ∧ ¬P (sibling r t) ∧ P (9*sibling r t-1) := by
  obtain ⟨pl,cl,pu,cu,cap⟩ := prices r t
  obtain ⟨ll,uu⟩ := contacts inv r t
  have low : P (buyer r t) := ll.mpr (prior _ pl (by omega))
  have up : P (9*buyer r t-1) := uu.mpr (prior _ pu (by omega))
  have l : P (sibling r t) ↔ P (source r t) := by
    apply (label inv 10 _).trans
    rw [sibling_lower]
    exact (label inv 5 _).symm
  have u : P (9*sibling r t-1) ↔ P (9*buyer r t-1) := by
    apply (label inv 15 _).trans
    rw [sibling_upper]
    exact (label inv 26 _).symm
  exact ⟨low,up,fun h => bad (l.mp h),u.mpr up⟩

#print axioms lower_clock
#print axioms upper_clock
#print axioms reading
#print axioms pay
#print axioms remaining
#print axioms exact_separator
end CollatzConjecture.OneFamilySparseMaximalSubrows
