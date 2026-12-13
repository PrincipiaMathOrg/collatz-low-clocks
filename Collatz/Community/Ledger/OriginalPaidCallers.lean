import Collatz.Community.Ledger.MixedAlternativePurchase
import Collatz.Community.Ledger.SingleBottomPrice
namespace CollatzConjecture.OriginalPaidCallers
open Function Finset MixedNamedEvenHelper TriplingNineStackedThree EvenCoverActualParent
open EightGateMixedRow (source)
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

def bought (b : ℕ) : Bool :=
  let e:=(b+12).log2
  decide (b+12=2^e ∧ (e%608256=110768 ∨ e%38016=8276))

theorem recognize {b : ℕ} (h : bought b=true) :
    (∃ u,b=B (9*MixedOriginalWallPurchase.index u)) ∨
    (∃ u,b=B (9*MixedAlternativeDonors.index u)) := by
  let e:=(b+12).log2
  have ok : b+12=2^e ∧ (e%608256=110768 ∨ e%38016=8276) := of_decide_eq_true h
  rcases ok with ⟨form,x|x⟩
  · left;use e/608256
    have q:=Nat.mod_add_div e 608256
    rw [x] at q
    have exp : a (9*MixedOriginalWallPurchase.index (e/608256))=e := by unfold a MixedOriginalWallPurchase.index;omega
    unfold B;rw [exp,←form];omega
  · right;use e/38016
    have q:=Nat.mod_add_div e 38016
    rw [x] at q
    have exp : a (9*MixedAlternativeDonors.index (e/38016))=e := by unfold a MixedAlternativeDonors.index;omega
    unfold B;rw [exp,←form];omega

private theorem restore {P : ℕ→Prop} {b : ℕ} (F : Finset ℕ) (gain : ℕ→ℕ)
    (receipt : ∀ q, W (source q)≤gain q*W b → (P (source q) ↔ P (9*source q-1)))
    (other : ∀ n∈F.filter (fun d=>¬(d%3456=298 ∧ W d≤gain (d/3456)*W b)),P n ↔ P (9*n-1)) :
    ∀ n∈F,P n ↔ P (9*n-1) := by
  intro n mem
  by_cases hit : n%3456=298 ∧ W n≤gain (n/3456)*W b
  · let q:=n/3456
    have eqn : n=source q := by unfold source q;omega
    have fee : W (source q)≤gain q*W b := eqn ▸ hit.2
    rw [eqn];exact receipt q fee
  exact other n (mem_filter.mpr ⟨mem,hit⟩)

theorem local_purchase {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (bot : Bottom b) (outer : TriplingAgreementBelowWith W P b)
    (holes : ∀ n∈SingleBottomPrice.frontier b,P n ↔ P (9*n-1)) : P b ↔ P (9*b-1) := by
  apply ScaledOuterWallet.bottom inv bot outer
  apply ScaledResidualRecursion.close inv bot outer
  apply restore _ (fun _=>128) (fun _ fee=>EightGateOuterPurchase.pay inv fee outer)
  change ∀ n∈EightGateOuterPurchase.frontier b,_
  apply restore _ DeepTypedWords.gain (fun _ fee=>DeepTypedPurchase.pay inv fee outer)
  change ∀ n∈DeepTypedPurchase.frontier b,_
  apply restore _ ThirdTypedWords.gain (fun _ fee=>ThirdTypedPurchase.pay inv fee outer)
  change ∀ n∈ThirdTypedPurchase.frontier b,_
  intro n mem
  by_cases ok : n%3456=298 ∧ OneBottomTransport.hit (n/3456) ∧ 81000*OneBottomTransport.G (n/3456)<W b
  · have form : n=OneBottomTransport.d (n/3456) := by unfold OneBottomTransport.d;omega
    exact form ▸ SingleBottomPrice.pay inv ok.2.1 ok.2.2 outer
  exact holes n (mem_filter.mpr ⟨mem,ok⟩)

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ b, Bottom b → bought b=false → TriplingAgreementBelowWith W P b →
      ∀ d∈SingleBottomPrice.frontier b,P d ↔ P (9*d-1)) := by
  constructor
  · intro all b bot _ outer
    exact (SingleBottomPrice.criterion inv).mp all b bot outer
  intro required
  have solve (b : ℕ) (bot : Bottom b) (outer : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
    by_cases h : bought b=true
    · rcases recognize h with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ActualMixedParentClosure.closes inv u outer
      · exact MixedAlternativePurchase.closes inv u outer
    exact local_purchase inv bot outer (required b bot (Bool.eq_false_iff.mpr h) outer)
  apply (SeparateWalletCriterion.criterion inv).mpr
  exact ⟨fun _ _ _ => solve _ (Or.inl (by omega)),
    fun _ _ _ => solve _ (Or.inr (Or.inl (by omega))),
    fun _ _ _ => solve _ (Or.inr (Or.inr (by omega)))⟩

#print axioms local_purchase
#print axioms criterion
end CollatzConjecture.OriginalPaidCallers
