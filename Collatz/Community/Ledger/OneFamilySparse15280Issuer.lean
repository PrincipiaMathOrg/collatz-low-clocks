import Collatz.Community.Ledger.OneFamilySparse15280Owner

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

/-- The literal row-14860 input is retained whenever its eligible original buyer is issued. -/
theorem owner_retained_of_table (table : paperRequests.all ownerCheck = true)
    (v : ℕ) (live : S (buyer (176+256*v))) :
    drops (167326791+241864704*v) (Nat.size (167326791+241864704*v))
      (167326791+241864704*v) = false := by
  obtain ⟨r, mem, j, _, filing, _, guard⟩ := sparse_iff.mp live
  have ok := List.all_eq_true.mp table r mem
  simp only [ownerCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with dead | rfl
  · have drop := OneFamilySparseDeadCylinder.sound dead
        (show parent r j = 1902016522+1719926784*(176+256*v) from filing)
    exact False.elim (Bool.noConfusion (drop.symm.trans guard))
  · have val : source owner j = 167326791+241864704*v := by
      change 2015262730+1811939328*j = 1902016522+1719926784*(176+256*v) at filing
      change 1107015+995328*j = _
      omega
    simpa only [val] using guard

#print axioms owner_retained_of_table
end CollatzConjecture.OneFamilySparse15280
