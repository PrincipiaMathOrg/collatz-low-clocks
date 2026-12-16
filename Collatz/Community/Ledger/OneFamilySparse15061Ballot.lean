import Collatz.Community.Ledger.OneFamilySparse15063Parent

namespace CollatzConjecture.OneFamilySparse15061Ballot
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse15063Parent OneFamilySparseDeadCylinder

/-- A checked affine drop at the unique live issuer pays the physical buyer
at every natural cofactor of the supplied progression. -/
theorem paid_of_contract (r m h : ℕ) (within : h ≤ Nat.size (issuer r))
    (pass : contracts (issuer r) (995328*m) h (issuer r) (995328*m) = true)
    (u : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (11+8*(r+m*u)))) :
    Q P (buyer (11+8*(r+m*u))) := by
  apply paid_of_outside inv _ _ below
  intro hs
  obtain ⟨t, coord, alive⟩ := (exact_source _).mp hs
  have et : t = r+m*u := by omega
  subst t
  have val : issuer (r+m*u) = issuer r+(995328*m)*u := by
    unfold issuer
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [val] at alive
  have le := Nat.size_le_size (Nat.le_add_right (issuer r) ((995328*m)*u))
  have dead := drops_mono (issuer r+(995328*m)*u) _ h _ (within.trans le)
    (contracts_sound _ _ _ _ _ pass u)
  simp_all

def pass8 (r : ℕ) : Bool :=
  contracts (issuer r) (995328*256) 20 (issuer r) (995328*256)

theorem count8 : ((List.range 256).filter pass8).length = 211 := by decide +kernel

theorem payment8 (r u : ℕ) (ok : pass8 r = true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (11+8*(r+256*u)))) :
    Q P (buyer (11+8*(r+256*u))) := by
  have bound : 20 ≤ Nat.size (issuer 0) := by decide
  have mono : issuer 0 ≤ issuer r := by unfold issuer; omega
  exact paid_of_contract r 256 20 (bound.trans (Nat.size_le_size mono)) ok u inv below

#print axioms paid_of_contract
#print axioms count8
#print axioms payment8
end CollatzConjecture.OneFamilySparse15061Ballot
