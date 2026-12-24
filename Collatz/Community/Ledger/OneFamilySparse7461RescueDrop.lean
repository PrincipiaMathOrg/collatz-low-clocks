import Collatz.Community.Ledger.OneFamilySparse7461InnerPole

namespace CollatzConjecture.OneFamilySparse7461RescueDrop
open TriplingMersenneSupport TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd OneFamilySparse7461ThreeIssuers OneFamilySparse7461InnerPole
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

def offset : ℕ := 54685664777212068085039005697930109388520824437141238435692502938826880582640927126026873646297997656843013944019905942165704955370451721171779724977083218968371098
def stride : ℕ := 57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724416

theorem checked : acceptedAt 573 offset stride = true := by decide +kernel

theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (offset + stride*j))) :
    Q P (buyer (offset + stride*j)) :=
  original_of_drop checked j inv below

#print axioms checked
#print axioms original
end CollatzConjecture.OneFamilySparse7461RescueDrop
