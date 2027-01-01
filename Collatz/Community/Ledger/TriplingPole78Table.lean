import Collatz.Community.Ledger.TriplingPole78Header

namespace CollatzConjecture.TriplingPole78ThreeRows
open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
theorem check00 : groupScore numericGroup00 = (78,true) := by decide +kernel
theorem check01 : groupScore numericGroup01 = (14,true) := by decide +kernel
theorem check02 : groupScore numericGroup02 = (10,true) := by decide +kernel
theorem check03 : groupScore numericGroup03 = (24,true) := by decide +kernel
theorem check04 : groupScore numericGroup04 = (2,true) := by decide +kernel
theorem check05 : groupScore numericGroup05 = (16,true) := by decide +kernel
theorem check06 : groupScore numericGroup06 = (28,true) := by decide +kernel
theorem check07 : groupScore numericGroup07 = (14,true) := by decide +kernel
theorem check08 : groupScore numericGroup08 = (59,true) := by decide +kernel
theorem check09 : groupScore numericGroup09 = (9,true) := by decide +kernel
theorem check10 : groupScore numericGroup10 = (13,true) := by decide +kernel
theorem check11 : groupScore numericGroup11 = (15,true) := by decide +kernel
theorem check12 : groupScore numericGroup12 = (6,true) := by decide +kernel
theorem check13 : groupScore numericGroup13 = (7,true) := by decide +kernel
theorem check14 : groupScore numericGroup14 = (26,true) := by decide +kernel
theorem check15 : groupScore numericGroup15 = (8,true) := by decide +kernel
theorem check16 : groupScore numericGroup16 = (9,true) := by decide +kernel
theorem check17 : groupScore numericGroup17 = (21,true) := by decide +kernel
theorem check18 : groupScore numericGroup18 = (11,true) := by decide +kernel

private theorem fold_scores {g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 : List PackedChunk}
    (h0 : groupScore g0=(78,true))
    (h1 : groupScore g1=(14,true))
    (h2 : groupScore g2=(10,true))
    (h3 : groupScore g3=(24,true))
    (h4 : groupScore g4=(2,true))
    (h5 : groupScore g5=(16,true))
    (h6 : groupScore g6=(28,true))
    (h7 : groupScore g7=(14,true))
    (h8 : groupScore g8=(59,true))
    (h9 : groupScore g9=(9,true))
    (h10 : groupScore g10=(13,true))
    (h11 : groupScore g11=(15,true))
    (h12 : groupScore g12=(6,true))
    (h13 : groupScore g13=(7,true))
    (h14 : groupScore g14=(26,true))
    (h15 : groupScore g15=(8,true))
    (h16 : groupScore g16=(9,true))
    (h17 : groupScore g17=(21,true))
    (h18 : groupScore g18=(11,true)) :
    [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18].foldr (fun g v => merge (groupScore g) v) (0,true)=(370,true) := by
  simp only [List.foldr_cons,List.foldr_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
  rfl

private theorem aggregate (raw init : List RequestRay) (gg : List (List PackedChunk))
    (heq : raw=init++gg.flatten.flatMap readChunk) (init_ok : score init=(1,true))
    (group_ok : gg.foldr (fun g v => merge (groupScore g) v) (0,true)=(370,true)) :
    raw.countP possible=371 ∧ raw.all allowed=true := by
  have h : score raw=(371,true) := by
    rw [heq,score_append,group_split,init_ok,group_ok]
    rfl
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem pole_table_certificate : paperRequests.countP possible=371 ∧ paperRequests.all allowed=true :=
  aggregate paperRequests initialRequests verifiedPackedGroups original_numeric_rows
    (by decide) (fold_scores check00 check01 check02 check03 check04 check05 check06 check07 check08 check09 check10 check11 check12 check13 check14 check15 check16 check17 check18)

#print axioms pole_table_certificate
end CollatzConjecture.TriplingPole78ThreeRows
