import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilySparseCycle254
import Collatz.Community.Ledger.OneFamilySparseMinusOne
import Collatz.Community.Ledger.OneFamilySparseTwoSiblings

namespace CollatzConjecture.HeightOneSparseFourCharge

open HeightOneSparseJacobiOriginal (Accepts)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)
set_option exponentiation.threshold 1000

inductive Port where
  | m41 | m44 | s201 | c254

def start : Port → ℕ
  | .m41 => OneFamilySparseMinusOne.base OneFamilySparseMinusOne.c41
  | .m44 => OneFamilySparseMinusOne.base OneFamilySparseMinusOne.c44
  | .s201 => OneFamilySparseTwoSiblings.base
  | .c254 => OneFamilySparseCycle254.base

def stride : Port → ℕ
  | .m41 => 2^4*3^43
  | .m44 => 2^4*3^46
  | .s201 => 2^11*3^203
  | .c254 => 2^4*3^256

def buyer : Port → ℕ → ℕ
  | .m41 => OneFamilySparseMinusOne.buyer OneFamilySparseMinusOne.c41
  | .m44 => OneFamilySparseMinusOne.buyer OneFamilySparseMinusOne.c44
  | .s201 => OneFamilySparseTwoSiblings.buyer
  | .c254 => OneFamilySparseCycle254.buyer

theorem address (p : Port) (b : ℕ) : Accepts b (start p) (stride p) ↔ ∃ t, b=buyer p t := by
  cases p <;> unfold stride <;> rw [HeightOneSparseJacobiOriginal.actual_membership] <;> rfl

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} {p : Port}
    (read : Accepts b (start p) (stride p)) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  obtain ⟨t,rfl⟩ := (address p b).mp read
  cases p with
  | m41 => exact OneFamilySparseMinusOne.paid (Or.inl rfl) inv t below
  | m44 => exact OneFamilySparseMinusOne.paid (Or.inr rfl) inv t below
  | s201 => exact OneFamilySparseTwoSiblings.paid inv t below
  | c254 => exact OneFamilySparseCycle254.paid inv t below

def Hits (b : ℕ) : Prop :=
  HeightOneSparseJacobiOriginal.Hits b ∨ ∃ p, Accepts b (start p) (stride p)

theorem original_payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : Hits b) (below : TriplingAgreementBelowWith V P b) : (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) :=
  hit.elim (fun old => HeightOneSparseJacobiOriginal.original_payment inv old below)
    (fun h => h.elim fun _ ok => pay inv ok below)

theorem remaining : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Hits b) := by
  constructor
  · intro all P inv b pos src residual below
    exact all P inv b pos src residual.1 below
  · intro outside P inv b pos src residual below
    by_cases hit : Hits b
    · obtain ⟨l,u⟩ := original_payment inv hit below
      exact l.trans u.symm
    · exact outside P inv b pos src ⟨residual,hit⟩ below

#print axioms address
#print axioms original_payment
#print axioms remaining
end CollatzConjecture.HeightOneSparseFourCharge
