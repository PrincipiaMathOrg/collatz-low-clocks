import Collatz.Community.Ledger.RayFortyClass1841
import Collatz.Community.Ledger.RayFortyPaidDoors

namespace CollatzConjecture.RayFortyOfficial
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open RayFortyPaidDoors (b)
open FifthBatchPhysical (cost)

theorem exact_price {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ)
    (below : Below (cost extra) P (b (1841+16384*z))) :
    Q P (b (1841+16384*z)) := by
  have addr : b (1841+16384*z)=RayFortyLabelGraph.B z :=
    (RayFortyClass1841.on_ray z).symm
  rw [addr] at below ⊢
  exact RayFortyClass1841.all_extra inv extra z below

theorem exact_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (b (1841+16384*z))) :
    Q P (b (1841+16384*z)) := by
  have addr : b (1841+16384*z)=RayFortyLabelGraph.B z :=
    (RayFortyClass1841.on_ray z).symm
  rw [addr] at below ⊢
  exact RayFortyClass1841.original_rank inv z below

#print axioms exact_price
#print axioms exact_original
end CollatzConjecture.RayFortyOfficial
