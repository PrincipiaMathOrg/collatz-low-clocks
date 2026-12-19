import Collatz.Community.Ledger.Row314Depth14ShieldContacts
import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.Row314Depth14ShieldCuts

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314PrepaidFrontier (old)
open Row314Depth14ShieldContacts

private theorem no_source_of_merge {h : ℕ} (join : OriginalPaidRayResidual.Merged (parent h)) :
    ¬Source h := fun source =>
  source.crossed (show Row314PaidCrossed.PaidCrossed old h from Or.inl (Or.inl join))

theorem cut1 (v : ℕ) : ¬Source (7967806504960+8463329722368*(136+1024*v)) := by
  apply no_source_of_merge
  refine ⟨31,?_⟩
  rw [show parent (7967806504960+8463329722368*(136+1024*v))=parent1 (136+1024*v) by
    unfold parent parent1; ring]
  exact merge1 v

theorem cut2 (v : ℕ) : ¬Source (440167633289216+641959232274432*(282+1024*v)) := by
  apply no_source_of_merge
  refine ⟨42,?_⟩
  rw [show parent (440167633289216+641959232274432*(282+1024*v))=parent2 (282+1024*v) by
    unfold parent parent2; ring]
  exact merge2 v

theorem cut3 (v : ℕ) : ¬Source (1441037111443456+1925877696823296*(1802+2048*v)) := by
  apply no_source_of_merge
  refine ⟨43,?_⟩
  rw [show parent (1441037111443456+1925877696823296*(1802+2048*v))=parent3 (1802+2048*v) by
    unfold parent parent3; ring]
  exact merge3 v

theorem cut4 (v : ℕ) : ¬Source (157118646894592+1925877696823296*(1120+2048*v)) := by
  apply no_source_of_merge
  refine ⟨43,?_⟩
  rw [show parent (157118646894592+1925877696823296*(1120+2048*v))=parent4 (1120+2048*v) by
    unfold parent parent4; ring]
  exact merge4 v

theorem cut5 (v : ℕ) : ¬Source (11427853287424+641959232274432*(849+2048*v)) := by
  apply no_source_of_merge
  refine ⟨43,?_⟩
  rw [show parent (11427853287424+641959232274432*(849+2048*v))=parent5 (849+2048*v) by
    unfold parent parent5; ring]
  exact merge5 v

theorem cut6 (v : ℕ) : ¬Source (1583694718615552+1925877696823296*(740+2048*v)) := by
  apply no_source_of_merge
  refine ⟨43,?_⟩
  rw [show parent (1583694718615552+1925877696823296*(740+2048*v))=parent6 (740+2048*v) by
    unfold parent parent6; ring]
  exact merge6 v

end CollatzConjecture.Row314Depth14ShieldCuts
