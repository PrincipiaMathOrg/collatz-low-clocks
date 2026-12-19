import Collatz.Community.Ledger.Row314PairedSelectedEnvelope

namespace CollatzConjecture.Row314SelectedTerminalFee
open ThreeHeightSixGateCertificates (value)
open Row314EnvelopePaths (Claim)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314CompFiveLocate (pick pick_spec)
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private rebase_at cost_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

/-- The physical fee bound is inherited along each actual validated dependency. -/
theorem used_bound {i v c : ℕ} {d : Claim} (hd : header i=some d)
    (used : Used i v c) : c ≤ d.fee*value d.form v := by
  induction used generalizing d with
  | @primitive i u n e hit mem bare =>
    obtain ⟨headerMatch,_,_,_,checked,_⟩ := book.valid i n hit
    have hd0 : header (0+i)=some d := by simpa only [Nat.zero_add] using hd
    have eq := matches_eq headerMatch hd0
    rw [eq]
    obtain ⟨_,_,pay⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp checked e mem)
    simp only [Cost,bare] at pay
    obtain ⟨_,_,_,base,step⟩ := pay
    simpa using cost_at (f:=n.claim.form) (g:=e.gate.form) (fee:=n.claim.fee) (cost:=1) u
      (by simpa using base) (by simpa using step)
  | @via i u n e k dep j c hit mem ref depFound member depHeader child ih =>
    obtain ⟨headerMatch,_,_,_,checked,_⟩ := book.valid i n hit
    have hd0 : header (0+i)=some d := by simpa only [Nat.zero_add] using hd
    have eq := matches_eq headerMatch hd0
    rw [eq]
    obtain ⟨_,_,pay⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp checked e mem)
    simp only [Cost,ref,depFound] at pay
    obtain ⟨rebase,base,step⟩ := pay
    have below := ih depHeader
    rw [rebase_at rebase u] at below
    exact below.trans (cost_at u base step)

/-- The explicit fee test preserves every actual selected terminal. -/
theorem selected_bound {t c : ℕ} {z : Row314EnvelopeLocate.Contact}
    (chosen : pick t=some z) (used : Used z.index z.parameter c) :
    c ≤ z.claim.fee*(2098+2304*t) := by
  obtain ⟨w,selected,hd,addr,_⟩ := pick_spec t
  have same : w=z := Option.some.inj (selected.symm.trans chosen)
  subst w
  simpa only [addr] using used_bound hd used

open Row314Selected (Covers)
open Row314PairedSelectedEnvelope (budgetHit budget_exact paired_exact)

theorem budgetHit_iff_envelope (seed : Row314Selected.Ray) (c : ℕ) :
    budgetHit seed c=true ↔ Covers (Row314Selected.envelope seed) c := by
  rw [budget_exact,Row314Selected.envelope_exact]
  constructor
  · rintro ⟨t,K,hit,_⟩
    obtain ⟨u,z,addr,chosen,used,_⟩ := (paired_exact seed t c K).mp hit
    exact ⟨u,z,addr.symm ▸ chosen,used⟩
  · rintro ⟨u,z,chosen,used⟩
    exact ⟨_,z.claim.fee,(paired_exact _ _ _ _).mpr ⟨u,z,rfl,chosen,used,rfl⟩,
      selected_bound chosen used⟩

open Row314CommonRank (Guard parent)
open Row314BatchPointed (Discounted Residual)
open Row314BatchQuarterTransport (stock)
open Row314PairedSelectedEnvelope (ownerHit owner_exact)

/-- The joint owner query refines the graph witness without removing either
of the actual discounted-owner guards or the original stock comparison. -/
theorem discounted_iff_owner (c : ℕ) : Discounted c ↔ Row314OwnTwoLift.OwnOne c ∧
    ∃ h K, Guard h ∧ Residual h ∧ ownerHit (0,1) h c K=true ∧ stock (parent h) ≤ stock c := by
  constructor
  · rintro ⟨own,h,guard,residual,row,⟨z,picked,used,fit⟩,stockBound⟩
    refine ⟨own,h,z.claim.fee,guard,residual,(owner_exact _ _ _ _).mpr ?_,stockBound⟩
    have chart : parent h=2098+2304*(h/8) := by unfold parent; omega
    refine ⟨h/8,by omega,(paired_exact _ _ _ _).mpr ?_,?_⟩
    · exact ⟨h/8,z,by simp [Row314Selected.atN],picked,used,rfl⟩
    · simpa only [chart] using fit
  · rintro ⟨own,h,K,guard,residual,hit,stockBound⟩
    obtain ⟨t,rfl,paired,fit⟩ := (owner_exact _ _ _ _).mp hit
    obtain ⟨_,z,_,picked,used,fee⟩ := (paired_exact _ _ _ _).mp paired
    refine ⟨own,7+8*t,guard,residual,by omega,⟨z,?_,used,?_⟩,stockBound⟩
    · simpa only [show (7+8*t)/8=t by omega] using picked
    · rw [fee,show parent (7+8*t)=2098+2304*t by unfold parent; omega]
      exact fit

#print axioms discounted_iff_owner
#print axioms used_bound
#print axioms selected_bound
#print axioms budgetHit_iff_envelope
end CollatzConjecture.Row314SelectedTerminalFee
