import Collatz.Community.Ledger.PureExitBook
import Collatz.Community.Ledger.PureExitOriginalPayment
namespace CollatzConjecture.PureExitPayments
open Function TriplingNineStackedThree EvenCoverActualParent MixedLateSquare

theorem controlled (t : ℕ) (limit : t<192) :
    (∃ p,9*p≤exponent t ∧ 196609*shortcutStep^[p+exponent t] (9*source t-1)<81000*source t) ∧
    MixedLateActualWallet.witness (source t) (5*exponent t) :=
  PureExitOriginalPayment.controlled (PureExitBook.all t limit)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ) (limit : t<192)
    (below : TriplingAgreementBelowWith W P (source t)) : P (source t) ↔ P (9*source t-1) :=
  PureExitOriginalPayment.pay inv t (PureExitBook.all t limit) below

theorem strict (t : ℕ) (low : 20≤t) (limit : t<192) :
    ¬MixedLateActualWallet.witness (source t) (exponent t) ∧
    MixedLateActualWallet.witness (source t) (5*exponent t) ∧
    ExactEvenGateCriterion.accepts (source t)=false :=
  PureExitOriginalPayment.strict t low (PureExitBook.all t limit)
#print axioms controlled
#print axioms pay
#print axioms strict
end CollatzConjecture.PureExitPayments
