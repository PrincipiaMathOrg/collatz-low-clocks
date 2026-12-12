import Collatz.Community.Ledger.OriginalBinaryForwardResidual
import Collatz.Community.Ledger.OriginalTwoGateCenteredDescent

/-! # Using two earlier directed comparisons at the end of the binary return -/
namespace CollatzConjecture.OriginalTwoGateForwardResidual

open OriginalSinglePairReduction (Invariant)
open OriginalOddForwardTransfer (At)
open OriginalTwoGateCenteredDescent (parent first second)
open OriginalCenteredForwardResidual (Previous)
open OriginalBinaryForwardResidual (Binary child)
open private before from Collatz.Community.Ledger.OriginalCenteredForwardResidual
set_option Elab.async false

def Two (u : ℕ) : Prop := ∃ w, 0<w ∧ u=parent w
def Residual (u : ℕ) : Prop := OriginalBinaryForwardResidual.Residual u ∧ ¬Two u

theorem links_iff {P : ℕ→Prop} (inv : Invariant P) :
    (∀ u, OriginalBinaryForwardResidual.Residual u → At P u) ↔ ∀ u, Residual u → At P u := by
  constructor
  · exact fun all u h => all u h.1
  · intro rule
    have all (u : ℕ) : 0<u → At P u := by
      induction u using Nat.strong_induction_on with
      | _ u ih =>
        intro up
        by_cases old : Previous u
        · by_cases binary : Binary u
          · obtain ⟨v,vp,less,_,links⟩:=OriginalBinaryForwardResidual.smaller binary
            exact (links.forward inv).mpr (ih _ (by omega) vp)
          · by_cases two : Two u
            · obtain ⟨w,wp,rfl⟩:=two
              obtain ⟨pos,mid,less⟩:=OriginalTwoGateCenteredDescent.ordered wp
              exact OriginalTwoGateCenteredDescent.forward wp inv
                (ih _ (mid.trans less) pos) (ih _ less (pos.trans mid))
            · exact rule u ⟨⟨old,binary⟩,two⟩
        · exact before inv up ih old
    exact fun u h => all u h.1.1.1.1

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ ∀ u, Residual u → At ReachesOne u :=
  OriginalBinaryForwardResidual.collatz_iff.trans
    (links_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)

abbrev parameter : ℕ := 51*2^397

theorem strict : OriginalBinaryForwardResidual.Residual child ∧ ¬Residual child ∧
    0<first parameter ∧ first parameter<second parameter ∧ second parameter<child ∧
    ∀ P : ℕ→Prop, Invariant P → At P (first parameter) → At P (second parameter) → At P child := by
  have wp : 0<parameter := by decide +kernel
  have form : child=parent parameter := by decide +kernel
  obtain ⟨one,two,three⟩:=OriginalTwoGateCenteredDescent.ordered wp
  refine ⟨OriginalBinaryForwardResidual.child_residual,fun h => h.2 ⟨parameter,wp,form⟩,one,two,?_,?_⟩
  · rwa [form]
  · rw [form]
    exact fun P inv => OriginalTwoGateCenteredDescent.forward wp inv

#print axioms collatz_iff
#print axioms strict
end CollatzConjecture.OriginalTwoGateForwardResidual
