import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyNominalIssuerPrice
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd OneFamilyIssuerPayment OneFamilySparseIssuerLabels
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

theorem funded_issuer (f : Filing) (c : Receipt) (ok : checked f c = true) (k : ℕ) (pick : reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P (buyer f k)) : P (issuer f k) ↔ P 1 := by
  unfold checked at ok
  obtain ⟨small,pos,baseFee,strideFee,sourcePath,walletPath⟩ := of_decide_eq_true ok
  unfold reads at pick
  obtain ⟨z,hz⟩ := (HeightOneE4TensorPort.charge_selects _ _ (by omega)).mp pick
  obtain ⟨j,addr⟩ : ∃ j, k = c.r+3^c.d*j := by
    cases z with
    | zero => rw [Nat.mul_zero] at hz; omega
    | succ z => rw [Nat.mul_succ] at hz; exact ⟨z,by omega⟩
  have src : issuer f k=(f.n+f.s*c.r)+(f.s*3^c.d)*j := by rw [addr];unfold issuer;ring
  have cost : 196609*(c.walletBase+c.walletStride*j) ≤ buyer f k := by
    rw [addr];unfold buyer
    calc _ = 196609*c.walletBase+(196609*c.walletStride)*j := by ring
         _ ≤ (f.b+f.t*c.r)+(f.t*3^c.d)*j := Nat.add_le_add baseFee (Nat.mul_le_mul_right j strideFee)
         _ = _ := by ring
  have meeting : shortcutStep^[c.sourceClock] (issuer f k) =
      shortcutStep^[c.walletClock] (c.walletBase+c.walletStride*j) := by
    rw [src]
    exact (result _ _ _ c.head.1 c.head.2 j sourcePath).trans (result _ _ _ c.head.1 c.head.2 j walletPath).symm
  have floor : buyer f k ≤ V (buyer f k) := by unfold V rank;split <;> omega
  have priced := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below
    (show 0<c.walletBase+c.walletStride*j by omega) (cost.trans floor)
  exact (label_iterate inv _ _).trans ((Iff.of_eq (congrArg P meeting)).trans
    ((label_iterate inv _ _).symm.trans priced))

/-- Any genuine filing can use an already paid issuer at this buyer. The earlier
refilings in the two label paths keep their own original source hypothesis. -/
theorem other_issuer {B M x N : ℕ} {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P B) (live : drops M (Nat.size M) M=false)
    (link : Evidence B M x N) (wallet : P N ↔ P 1) : P x ↔ P 1 :=
  (label link inv live below).trans wallet

#print axioms funded_issuer
#print axioms other_issuer
end CollatzConjecture.OneFamilyNominalIssuerPrice
