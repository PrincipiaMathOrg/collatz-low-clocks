import Collatz.Community.Ledger.MixedAllElevenRows
import Collatz.Community.Ledger.OriginalPaidCallers
namespace CollatzConjecture.MixedAllElevenPurchase
open MixedNamedEvenHelper TriplingNineStackedThree EvenCoverActualParent

theorem direct {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (member : s%22528∈MixedAllElevenRows.book)
    (below : TriplingAgreementBelowWith W P (B (9*s))) : P (B (9*s)) ↔ P (9*B (9*s)-1) :=
  (ActualMixedParentClosure.paired inv s below).mpr ((MixedTerminalCriterion.reduced inv s).mpr
    (MixedAllElevenRows.terminal inv s member))

def covered (b : ℕ) : Bool :=
  let e:=(b+12).log2
  decide (b+12=2^e ∧ 770≤e ∧ e%54=14 ∧ (e-770)/54%22528∈MixedAllElevenRows.book)

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (h : covered b=true) (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  let e:=(b+12).log2
  have ok : b+12=2^e ∧ 770≤e ∧ e%54=14 ∧ (e-770)/54%22528∈MixedAllElevenRows.book :=
    of_decide_eq_true h
  let s:=(e-770)/54
  have exp : a (9*s)=e := by dsimp [a,s];omega
  have form : b=B (9*s) := by unfold B;rw [exp,←ok.1];omega
  rw [form] at below ⊢
  exact direct inv s ok.2.2.2 below

theorem recognizes (s : ℕ) (member : s%22528∈MixedAllElevenRows.book) :
    covered (B (9*s))=true := by
  have cap:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤a (9*s) by unfold a;omega)
  have eqn : B (9*s)+12=2^(a (9*s)) := by unfold B;omega
  unfold covered
  simp only [eqn,Nat.log2_two_pow]
  apply decide_eq_true
  refine ⟨True.intro,by unfold a;omega,by unfold a;omega,?_⟩
  rwa [show (a (9*s)-770)/54=s by unfold a;omega]

theorem strict : covered (B (9*37))=true ∧ OriginalPaidCallers.bought (B (9*37))=false := by
  constructor
  · apply recognizes;decide +kernel
  · have pos:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4≤a (9*37) by unfold a;omega)
    have eqn : B (9*37)+12=2^(a (9*37)) := by unfold B;omega
    unfold OriginalPaidCallers.bought
    simp only [eqn,Nat.log2_two_pow]
    decide +kernel

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ b, Bottom b → OriginalPaidCallers.bought b=false → covered b=false →
      TriplingAgreementBelowWith W P b → ∀ d∈SingleBottomPrice.frontier b,P d ↔ P (9*d-1)) := by
  constructor
  · intro all b bot prior _ below
    exact (OriginalPaidCallers.criterion inv).mp all b bot prior below
  intro required
  have solve (b : ℕ) (bot : Bottom b) (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
    by_cases hit : covered b=true
    · exact pay inv hit below
    by_cases old : OriginalPaidCallers.bought b=true
    · rcases OriginalPaidCallers.recognize old with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ActualMixedParentClosure.closes inv u below
      · exact MixedAlternativePurchase.closes inv u below
    exact OriginalPaidCallers.local_purchase inv bot below
      (required b bot (Bool.eq_false_iff.mpr old) (Bool.eq_false_iff.mpr hit) below)
  apply (SeparateWalletCriterion.criterion inv).mpr
  exact ⟨fun _ _ _ => solve _ (Or.inl (by omega)),
    fun _ _ _ => solve _ (Or.inr (Or.inl (by omega))),
    fun _ _ _ => solve _ (Or.inr (Or.inr (by omega)))⟩
#print axioms direct
#print axioms strict
#print axioms criterion
end CollatzConjecture.MixedAllElevenPurchase
