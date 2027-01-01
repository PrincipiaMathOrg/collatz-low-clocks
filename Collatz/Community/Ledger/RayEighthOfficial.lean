import Collatz.Community.Ledger.RayEighthClass3889
import Collatz.Community.Ledger.RayFortyPaidDoors

namespace CollatzConjecture.RayEighthOfficial
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open RayFortyPaidDoors (b)
open FifthBatchPhysical (cost)

theorem exact_price {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ)
    (below : Below (cost extra) P (b (3889+4096*z))) :
    Q P (b (3889+4096*z)) := by
  have addr : b (3889+4096*z)=RayEighthLabelGraph.B z :=
    (RayEighthClass3889.on_ray z).symm
  rw [addr] at below ⊢
  exact RayEighthClass3889.all_extra inv extra z below

theorem exact_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (b (3889+4096*z))) :
    Q P (b (3889+4096*z)) := by
  have addr : b (3889+4096*z)=RayEighthLabelGraph.B z :=
    (RayEighthClass3889.on_ray z).symm
  rw [addr] at below ⊢
  exact RayEighthClass3889.original_rank inv z below

theorem union_price {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (1841+2048*w))) :
    Q P (b (1841+2048*w)) :=
  RayEighthClass3889.family_all inv extra w below

theorem union_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (w : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (b (1841+2048*w))) :
    Q P (b (1841+2048*w)) :=
  RayEighthClass3889.family_support w P inv below

#print axioms union_price
#print axioms union_original
#print axioms exact_price
#print axioms exact_original
end CollatzConjecture.RayEighthOfficial
