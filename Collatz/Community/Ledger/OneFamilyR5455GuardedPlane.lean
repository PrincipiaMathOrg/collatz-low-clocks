import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

namespace CollatzConjecture.OneFamilyR5455GuardedPlane

open Function TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

def request : RequestRay := ⟨962559, 497664, 92405674, 47775744⟩
def point (j : ℕ) := 35755181271835 + 70368744177664*j
def index (j : ℕ) := 184341422 + 362797056*j
def issuer (j : ℕ) := 91740090400767 + 180551034077184*j
def price (j : ℕ) := 8807048678473642 + 17332899271409664*j
def smaller (j : ℕ) := 537539592191 + 1057916215296*j
def issuerAt (M : ℕ) := 4*((43046721*M + 104898853)/67108864)-1

private def block := numericGroup05[5]'(by decide +kernel)

/-- Original packed registration R5455. -/
theorem registered : request ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block, List.mem_flatten.mpr ⟨numericGroup05, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 5) (show verifiedPackedGroups[5]? = some numericGroup05 from rfl)
  · exact List.getElem_mem (n := 5) (by decide +kernel : 5 < numericGroup05.length)
  · exact List.mem_of_getElem? (i := 13) (by decide +kernel :
      (certifiedReader block.count block.start block.bits)[13]? = some request)

/-- First and stride for the issuer, its original buyer and the exact price. -/
theorem coordinates (j : ℕ) :
    source request (index j) = issuer j ∧ parent request (index j) = price j ∧
    issuerAt (point j) = issuer j ∧ 524288*price j = 129140163*point j + 269607791 := by
  have scaled : 43046721*point j + 104898853 = 67108864*(22935022600192+45137758519296*j) := by
    unfold point
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 962559+497664*(184341422+362797056*j) = 91740090400767+180551034077184*j
    omega
  · change 92405674+47775744*(184341422+362797056*j) = 8807048678473642+17332899271409664*j
    omega
  · unfold issuerAt
    rw [scaled, Nat.mul_div_cancel_left _ (by decide)]
    unfold issuer
    omega
  · unfold point price
    omega

/-- The lower and upper rails, including both natural first lifts. -/
theorem paths (j : ℕ) :
    shortcutStep^[8] (price j) = shortcutStep^[27] (point j) ∧
    shortcutStep^[27] (9*price j-1) = shortcutStep^[13] (smaller j) := by
  have upper : 9*price j-1 = 79263438106262777 + 155996093442686976*j := by
    unfold price
    omega
  constructor
  · exact (row 8807048678473642 17332899271409664 8 103207601700863 203119913336832 j (by decide) (by decide +kernel)).trans
      (row 35755181271835 70368744177664 27 103207601700863 203119913336832 j (by decide) (by decide +kernel)).symm
  · rw [upper]
    exact (row 79263438106262777 155996093442686976 27 104615690337197 205891132094649 j (by decide) (by decide +kernel)).trans
      (row 537539592191 1057916215296 13 104615690337197 205891132094649 j (by decide) (by decide +kernel)).symm

theorem issued (j : ℕ) (guard : drops (issuer j) (Nat.size (issuer j)) (issuer j) = false) :
    S (price j) := by
  obtain ⟨z,c,_,_⟩ := coordinates j
  rw [←c]
  apply sparse_of_request (fuel := Nat.size) (r := request) (t := index j) registered (by decide)
  · rw [c]
    unfold price
    omega
  · rw [z]
    exact guard

/-- The authentic earlier-price hypothesis bounds b by this specific registered offer. -/
theorem price_bound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j b : ℕ) (opposite : ¬(P (point j) ↔ P 1))
    (prior : ∀ n, 0 < n → n < point j → (P n ↔ P 1))
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (guard : drops (issuer j) (Nat.size (issuer j)) (issuer j) = false) : b ≤ price j := by
  by_contra! too_big
  have truth := earlier _ (by unfold price; omega) (issued j guard) too_big
  obtain ⟨lower,upper⟩ := paths j
  have small : smaller j < point j := by unfold smaller point; omega
  exact opposite (((move inv lower).symm.trans truth).trans ((move inv upper).trans
    (prior _ (by unfold smaller; omega) small)))

/-- The width-46 source plane with the original same-label, least-opposite and
earlier Sparse hypotheses and the actual inclusive guard on the R5455 source. -/
theorem plane {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (M b : ℕ) (_positive : 0 < M) (opposite : ¬(P M ↔ P 1))
    (prior : ∀ n, 0 < n → n < M → (P n ↔ P 1))
    (earlier : ∀ x, 0 < x → S x → x < b → Q P x)
    (sectionM : M % 70368744177664 = 35755181271835)
    (guard : drops (issuerAt M) (Nat.size (issuerAt M)) (issuerAt M) = false) :
    524288*b ≤ 129140163*M + 269607791 := by
  let j := M/70368744177664
  have eq : point j = M := by
    have split := Nat.mod_add_div M 70368744177664
    rw [sectionM] at split
    exact split
  obtain ⟨_,_,z,fee⟩ := coordinates j
  rw [←eq,z] at guard
  rw [←eq] at opposite prior ⊢
  have bound := price_bound inv j b opposite prior earlier guard
  rw [←fee]
  exact Nat.mul_le_mul_left _ bound

#print axioms registered
#print axioms coordinates
#print axioms paths
#print axioms issued
#print axioms price_bound
#print axioms plane

end CollatzConjecture.OneFamilyR5455GuardedPlane
