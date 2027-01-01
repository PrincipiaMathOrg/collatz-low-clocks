import Collatz.Community.Ledger.OneFamilySparse15280Owner
import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

private theorem paid_arm {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (b ds a d k x xs h target stride j : ℕ)
    (below : TriplingAgreementBelowWith V P (b+ds*j))
    (ok : 0 < x ∧ 196609*x ≤ b ∧ 196609*xs ≤ ds ∧
      2^k ∣ d ∧ coeff a d k = (target,stride) ∧
      2^h ∣ xs ∧ coeff x xs h = (target,stride)) : P (a+d*j) ↔ P 1 := by
  obtain ⟨pos, baseFee, strideFee, divA, pathA, divX, pathX⟩ := ok
  have same := (row a d k target stride j divA pathA).trans
    (row x xs h target stride j divX pathX).symm
  have minimum : b+ds*j ≤ V (b+ds*j) := by unfold V rank; split <;> omega
  have cash : 196609*(x+xs*j) ≤ b+ds*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add baseFee (Nat.mul_le_mul_right j strideFee)
  have paid := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by omega : 0<x+xs*j) (cash.trans minimum)
  exact (move inv same).trans paid

/-- The two original interval inputs on this eligible cofactor class. -/
theorem eligible_19649528070 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(19649528070+94143178827*j)))) :
    Q P (buyer (176+256*(19649528070+94143178827*j))) := by
  have form : buyer (176+256*(19649528070+94143178827*j)) = 8651711903166132811786+41451359947637504606208*j := by unfold buyer; omega
  rw [form] at below ⊢
  change P (8651711903166132811786+41451359947637504606208*j) ↔ P (9*(8651711903166132811786+41451359947637504606208*j)-1)
  have upper : 9*(8651711903166132811786+41451359947637504606208*j)-1 = 77865407128495195306073+373062239528737541455872*j := by omega
  rw [upper]
  have lo := paid_arm inv 8651711903166132811786 41451359947637504606208 8651711903166132811786 41451359947637504606208 26
    38069578063871999 182395784908505088 51 2537543257922217134 12157665459056928801 j below (by decide +kernel)
  have hi := paid_arm inv 8651711903166132811786 41451359947637504606208 77865407128495195306073 373062239528737541455872 26
    30079666618367999 144115188075855872 57 7612629773766651398 36472996377170786403 j below (by decide +kernel)
  exact lo.trans hi.symm

/-- The two original interval inputs on this eligible cofactor class. -/
theorem eligible_26590458628 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(26590458628+94143178827*j)))) :
    Q P (buyer (176+256*(26590458628+94143178827*j))) := by
  have form : buyer (176+256*(26590458628+94143178827*j)) = 11707812350548728772618+41451359947637504606208*j := by unfold buyer; omega
  rw [form] at below ⊢
  change P (11707812350548728772618+41451359947637504606208*j) ↔ P (9*(11707812350548728772618+41451359947637504606208*j)-1)
  have upper : 9*(11707812350548728772618+41451359947637504606208*j)-1 = 105370311154938558953561+373062239528737541455872*j := by omega
  rw [upper]
  have lo := paid_arm inv 11707812350548728772618 41451359947637504606208 11707812350548728772618 41451359947637504606208 26
    40704902830391295 144115188075855872 57 3433896161554018088 12157665459056928801 j below (by decide +kernel)
  have hi := paid_arm inv 11707812350548728772618 41451359947637504606208 105370311154938558953561 373062239528737541455872 26
    51517142644713983 182395784908505088 51 10301688484662054260 36472996377170786403 j below (by decide +kernel)
  exact lo.trans hi.symm

/-- The two original interval inputs on this eligible cofactor class. -/
theorem eligible_55087618911 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(55087618911+94143178827*j)))) :
    Q P (buyer (176+256*(55087618911+94143178827*j))) := by
  have form : buyer (176+256*(55087618911+94143178827*j)) = 24255147835648945059850+41451359947637504606208*j := by unfold buyer; omega
  rw [form] at below ⊢
  change P (24255147835648945059850+41451359947637504606208*j) ↔ P (9*(24255147835648945059850+41451359947637504606208*j)-1)
  have upper : 9*(24255147835648945059850+41451359947637504606208*j)-1 = 218296330520840505538649+373062239528737541455872*j := by omega
  rw [upper]
  have lo := paid_arm inv 24255147835648945059850 41451359947637504606208 24255147835648945059850 41451359947637504606208 26
    106728385585987583 182395784908505088 51 7114024085537764217 12157665459056928801 j below (by decide +kernel)
  have hi := paid_arm inv 24255147835648945059850 41451359947637504606208 218296330520840505538649 373062239528737541455872 26
    84328600956829695 144115188075855872 57 21342072256613292647 36472996377170786403 j below (by decide +kernel)
  exact lo.trans hi.symm

/-- The two original interval inputs on this eligible cofactor class. -/
theorem eligible_58315001380 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(58315001380+94143178827*j)))) :
    Q P (buyer (176+256*(58315001380+94143178827*j))) := by
  have form : buyer (176+256*(58315001380+94143178827*j)) = 25676168392614103382026+41451359947637504606208*j := by unfold buyer; omega
  rw [form] at below ⊢
  change P (25676168392614103382026+41451359947637504606208*j) ↔ P (9*(25676168392614103382026+41451359947637504606208*j)-1)
  have upper : 9*(25676168392614103382026+41451359947637504606208*j)-1 = 231085515533526930438233+373062239528737541455872*j := by omega
  rw [upper]
  have lo := paid_arm inv 25676168392614103382026 41451359947637504606208 25676168392614103382026 41451359947637504606208 26
    112981212035739647 182395784908505088 51 7530808783647766664 12157665459056928801 j below (by decide +kernel)
  have hi := paid_arm inv 25676168392614103382026 41451359947637504606208 231085515533526930438233 373062239528737541455872 26
    89269105806016511 144115188075855872 57 22592426350943299988 36472996377170786403 j below (by decide +kernel)
  exact lo.trans hi.symm

/-- The two original interval inputs on this eligible cofactor class. -/
theorem eligible_70147529281 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(70147529281+94143178827*j)))) :
    Q P (buyer (176+256*(70147529281+94143178827*j))) := by
  have form : buyer (176+256*(70147529281+94143178827*j)) = 30886045297409546680330+41451359947637504606208*j := by unfold buyer; omega
  rw [form] at below ⊢
  change P (30886045297409546680330+41451359947637504606208*j) ↔ P (9*(30886045297409546680330+41451359947637504606208*j)-1)
  have upper : 9*(30886045297409546680330+41451359947637504606208*j)-1 = 277974407676685920122969+373062239528737541455872*j := by omega
  rw [upper]
  have lo := paid_arm inv 30886045297409546680330 41451359947637504606208 30886045297409546680330 41451359947637504606208 26
    107382441313828863 144115188075855872 57 9058863365484954527 12157665459056928801 j below (by decide +kernel)
  have hi := paid_arm inv 30886045297409546680330 41451359947637504606208 277974407676685920122969 373062239528737541455872 26
    135905902287814655 182395784908505088 51 27176590096454863577 36472996377170786403 j below (by decide +kernel)
  exact lo.trans hi.symm

/-- The two original interval inputs on this eligible cofactor class. -/
theorem eligible_74800928710 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (176+256*(74800928710+94143178827*j)))) :
    Q P (buyer (176+256*(74800928710+94143178827*j))) := by
  have form : buyer (176+256*(74800928710+94143178827*j)) = 32934942913943922702346+41451359947637504606208*j := by unfold buyer; omega
  rw [form] at below ⊢
  change P (32934942913943922702346+41451359947637504606208*j) ↔ P (9*(32934942913943922702346+41451359947637504606208*j)-1)
  have upper : 9*(32934942913943922702346+41451359947637504606208*j)-1 = 296414486225495304321113+373062239528737541455872*j := by omega
  rw [upper]
  have lo := paid_arm inv 32934942913943922702346 41451359947637504606208 32934942913943922702346 41451359947637504606208 26
    114505905193615359 144115188075855872 57 9659804126250121454 12157665459056928801 j below (by decide +kernel)
  have hi := paid_arm inv 32934942913943922702346 41451359947637504606208 296414486225495304321113 373062239528737541455872 26
    144921536260669439 182395784908505088 51 28979412378750364358 36472996377170786403 j below (by decide +kernel)
  exact lo.trans hi.symm

#print axioms eligible_74800928710

end CollatzConjecture.OneFamilySparse15280
