import Collatz.Community.Ledger.OriginalTransientUpperJointBank
import Collatz.Community.Ledger.OriginalTransientUpperCyclePrice
import Collatz.Community.Ledger.OriginalPositiveCenterClocks
import Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-! # The exact remaining upper search along the 328-step reductions

At every node deep enough to fund the initial lower value, a miss of
the historical upper bank leaves precisely one unrestricted upper search.
Its words have an exact modular and integer size test. The same realized
positive chain can satisfy the bank hypotheses at every node and have a
genuine fourth-residual terminal.
-/
namespace CollatzConjecture.OriginalSeparatedResidualCriterion

open Function
open OriginalSinglePairReduction (upper)
open OriginalExpandingPairDescent (fee)
open OriginalTransientUpperCycleTerminal (Run)
open OriginalTwelveJointResidual (NoUpper)
open TriplingExactWordDecision (bank)
open TriplingFullHorizonResidual (Residual4)
open TriplingPhysicalBitHorizonWords (odds offset Route route_iff itinerary)
open TriplingInverseWordFirstAddress (Address address_iff_source)
open WidePaidDiophantine (CZRational23)
open private full_miss from Collatz.Community.Ledger.OriginalTwelveJointResidual
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000

/-- The address gives the unique positive starting value. The inequality
checks its literal original price without a second existential search. -/
def Pays (P : ℕ) (w : List Bool) : Prop := Address w (upper P) ∧
  fee*(2^w.length*upper P) ≤ 3^(odds w)*P+fee*offset w

theorem pays_iff {P : ℕ} (positive : 0<P) (w : List Bool) :
    Pays P w ↔ ∃ y>0, fee*y≤P ∧ Route w y (upper P) := by
  have up : 0<upper P := by unfold upper;omega
  constructor
  · rintro ⟨addr,small⟩
    obtain ⟨y,yp,route⟩:=(address_iff_source w up).mp addr
    have eqn:=(route_iff ..).mp route
    rw [eqn,Nat.mul_add,Nat.mul_left_comm fee (3^(odds w)) y] at small
    exact ⟨y,yp,Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right small) (by positivity),route⟩
  · rintro ⟨y,yp,cheap,route⟩
    refine ⟨(address_iff_source w up).mpr ⟨y,yp,route⟩,?_⟩
    rw [(route_iff ..).mp route,Nat.mul_add,Nat.mul_left_comm fee (3^(odds w)) y]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cheap) _

theorem upper_iff_words {P L : ℕ} (positive : 0<P) :
    NoUpper P L ↔ ∀ w : List Bool, w.length≤L → ¬Pays P w := by
  constructor
  · intro avoid w clock paid
    obtain ⟨y,yp,cheap,route⟩:=(pays_iff positive w).mp paid
    exact avoid yp cheap clock (itinerary route).1
  · intro all y j yp cheap clock hit
    obtain ⟨w,l,route⟩:=actual_word j y
    rw [hit] at route
    exact all w (l.trans_le clock) ((pays_iff positive w).mpr ⟨y,yp,cheap,route⟩)

theorem residual_of_upper {H j P Z : ℕ} (way : Run H j P Z) (noBank : bank P (6*P-1)=false)
    (no : NoUpper P (P.log2+1)) : Residual4 P :=
  full_miss way.first.large way.first.profile way.first.live noBank no

/-- Once the lower inverse fits its own binary horizon, failure of the
literal upper search is also necessary for fourth-residual membership. -/
theorem residual_iff_upper {H j P Z : ℕ} (way : Run H j P Z) (depth : 202≤j)
    (noBank : bank P (6*P-1)=false) : Residual4 P ↔ NoUpper P (P.log2+1) := by
  refine ⟨?_,residual_of_upper way noBank⟩
  intro miss y i yp price clock hit
  exact (OriginalTransientUpperCyclePrice.residual_upper way depth miss yp price hit).not_ge clock

theorem residual_iff_words {H j P Z : ℕ} (way : Run H j P Z) (depth : 202≤j)
    (noBank : bank P (6*P-1)=false) :
    Residual4 P ↔ ∀ w : List Bool, w.length≤P.log2+1 → ¬Pays P w :=
  (residual_iff_upper way depth noBank).trans
    (upper_iff_words ((by decide : 0<154).trans_le way.first.large))

/-- Every assertion is on the same positive terminal and actual ancestors.
All depths admit the sufficient upper test. At depths at least 202 it is
exact, including inverse words chosen after observing the parent. -/
theorem cofinal (cz : CZRational23) (k H L : ℕ) : ∃ P Z, L<Z ∧ Run H k P Z ∧ Residual4 Z ∧
    ∀ {j X}, j≤k → Run H j X Z →
      bank X (6*X-1)=false ∧
      (NoUpper X (X.log2+1) → Residual4 X) ∧
      (202≤j → (Residual4 X ↔ ∀ w : List Bool, w.length≤X.log2+1 → ¬Pays X w)) := by
  obtain ⟨P,Z,big,way,res,banks⟩:=OriginalTransientUpperJointBank.cofinal cz k H L
  refine ⟨P,Z,big,way,res,?_⟩
  intro j X scope path
  have noBank:=banks scope path
  exact ⟨noBank,residual_of_upper path noBank,fun deep=>residual_iff_words path deep noBank⟩

#print axioms pays_iff
#print axioms residual_iff_words
#print axioms cofinal
end CollatzConjecture.OriginalSeparatedResidualCriterion
