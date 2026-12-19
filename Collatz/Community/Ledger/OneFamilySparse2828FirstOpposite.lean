import Collatz.Community.Ledger.OneFamilySparse2828StopPayment

namespace CollatzConjecture.OneFamilySparse2828FirstOpposite
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer wallet)
open OneFamilySparse2828UnitBuyer (issued)
open OneFamilySparse2828StopPayment (first)
open private move from Collatz.Community.Ledger.OneFamilySparse15063Direct

/-- A failed original comparison at this buyer selects an actually issued, over-budget
paper request at the least positive opposite. Its source is below the first drop at
the actual earlier issuer and survives every ordinary horizon. -/
theorem necessary (t : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t)) (bad : ¬ Q P (buyer t)) :
    ∃ (z m : ℕ) (r : RequestRay) (j : ℕ),
      first (issued t) (Nat.size (issued t)) (issued t) = some z ∧
      m ≤ z ∧ 1 < m ∧ ¬ (P m ↔ P 1) ∧
      (∀ y, 0 < y → y < m → (P y ↔ P 1)) ∧
      (∀ f, drops m f m = false) ∧ r ∈ paperRequests ∧ source r j = m ∧
      S (parent r j) ∧ V (buyer t) ≤ parent r j ∧ ¬ Q P (parent r j) ∧
      8192*m < 81*buyer t := by
  classical
  have floor : buyer t ≤ V (buyer t) := by unfold V rank; split <;> omega
  cases out : first (issued t) (Nat.size (issued t)) (issued t) with
  | none =>
    exact False.elim (bad (OneFamilySparse2828EarlierBuyer.original t
      (OneFamilySparse2828UnitBuyer.physical t
        ((OneFamilySparse2828StopPayment.first_none _ _ _).mp out)) inv below))
  | some z =>
    obtain ⟨pz,lt,lab⟩ := OneFamilySparse2828StopPayment.first_sound inv _ _ _ _ out
    have opposed : ¬ (P z ↔ P 1) := by
      intro same
      have low := (move inv (OneFamilySparse2828StopPayment.heads t)).trans (lab.trans same)
      obtain ⟨_,_,upper⟩ := OneFamilySparse2828EarlierBuyer.paths t
      have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
        OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0 < wallet t-1 by unfold wallet; omega)
        (show 196609*(wallet t-1) ≤ V (buyer t) from
          le_trans (by unfold wallet buyer; omega : 196609*(wallet t-1) ≤ buyer t) floor)
      exact bad (low.trans ((move inv upper).trans hi).symm)
    have ex : ∃ n : ℕ, 0 < n ∧ ¬ (P n ↔ P 1) := ⟨z,pz,opposed⟩
    let m := Nat.find ex
    have spec : 0 < m ∧ ¬ (P m ↔ P 1) := Nat.find_spec ex
    have mz : m ≤ z := Nat.find_min' ex ⟨pz,opposed⟩
    have large : 1 < m := by
      by_contra! small
      have eqn : m = 1 := by omega
      exact spec.2 (by rw [eqn])
    have earlier (y : ℕ) (py : 0 < y) (sm : y < m) : P y ↔ P 1 := by
      by_contra no
      exact (Nat.find_min ex sm) ⟨py,no⟩
    have keep (f : ℕ) : drops m f m = false := by
      cases e : drops m f m with
      | false => rfl
      | true =>
        obtain ⟨y,py,sm,same⟩ := drops_sound inv m f m e
        exact False.elim (spec.2 (same.trans (earlier y py sm)))
    have failure : ¬ ∀ r ∈ paperRequests, ∀ j, source r j = m → Q P (parent r j) := by
      intro all
      obtain ⟨y,py,sm,same⟩ := OneFamilyPaperSourceRule.sourceRule_paperRequests P inv m large all
      exact spec.2 (same.trans (earlier y py sm))
    have witness : ∃ (r : RequestRay), r ∈ paperRequests ∧
        ∃ j : ℕ, source r j = m ∧ ¬ Q P (parent r j) := by
      by_contra missing
      apply failure
      intro r mem j src
      by_contra opposite
      exact missing ⟨r,mem,j,src,opposite⟩
    obtain ⟨r,mem,j,src,no⟩ := witness
    obtain ⟨stride,rule⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨pos,profile,_⟩ := rule j
    have retained : sparse Nat.size paperRequests (parent r j) = true :=
      sparse_of_request mem stride profile (by simpa only [src] using keep (Nat.size m))
    have cost : V (buyer t) ≤ parent r j := by
      by_contra! cheap
      apply no
      apply below _ pos (by omega)
      change rank Nat.size paperRequests 196609 (parent r j) < V (buyer t)
      rwa [rank_at_sparse retained]
    have tariff := OneFamilySparse2828StopPayment.tariff t
    exact ⟨z,m,r,j,rfl,mz,large,spec.2,earlier,keep,mem,src,retained,cost,no,by omega⟩

#print axioms necessary
end CollatzConjecture.OneFamilySparse2828FirstOpposite
