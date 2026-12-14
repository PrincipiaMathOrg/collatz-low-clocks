import Collatz.Community.Ledger.PureGradePayment
import Collatz.Community.Ledger.PureCurrentRemainingRay
namespace CollatzConjecture.PureGradeResidual
open TriplingNineStackedThree ThreeHeightSixRank MixedLateSquare PureCurrentIndices
open ThreeHeightFourNineRank (Nine)
open PureGradePayment PureGradeNineteen
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

theorem new_duty (side : Bool) (u : ℕ) :
    let t:=PureGradeNineteen.index side u
    (¬2^8∣56+72*(2*centre t)) ∧ ¬HeightThreeResidualRank.covered (2*centre t) ∧
      ¬PureCurrentResidualRank.covered (2*centre t) ∧ Removed (244+288*(2*centre t)) := by
  let t:=PureGradeNineteen.index side u
  have other (v : Fin 12) : t≠(PureCurrentSeedBook.cases v).1 := by
    have bound : (PureCurrentSeedBook.cases v).1≤191 := by fin_cases v <;> decide +kernel
    have large : 4096<t := later side u
    omega
  obtain ⟨old,first,second⟩:=PureCurrentRemainingRay.unlisted other
  refine ⟨old,first,second,?_⟩
  have exp : exponent t=812+66*t := by
    unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have eq : source t=2^(812+66*t)-12 := by
    rw [←exp];unfold source MixedBundleTrajectory.B exponent;rw [Nat.mul_one]
  have form : 244+288*(2*centre t)=2^(812+66*t)-12 := by rw [←eq,shape];ring
  change Removed (244+288*(2*centre t))
  rw [form]
  obtain ⟨n,hit⟩:=PureGradeNineteen.lift side u
  exact ⟨entry side,n,checked side,hit,Zero81LiveClasses.safe_of_residue _ (clean side n)⟩
theorem criterion {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k → ¬HeightThreeResidualRank.covered k → ¬PureCurrentResidualRank.covered k → ¬Removed (244+288*k) →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  rw [PureCurrentResidualRank.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k h prev old _ => row k h prev old,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k h prev old below
    by_cases paid : Removed (244+288*k)
    · obtain ⟨w,n,ok,e,safe⟩:=paid
      rw [e] at below ⊢
      exact successor ok inv n safe below
    · exact row k h prev old paid below
#print axioms new_duty
#print axioms criterion
end CollatzConjecture.PureGradeResidual
