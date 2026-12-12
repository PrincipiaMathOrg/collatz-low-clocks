import Collatz.Community.Ledger.RaySiblingShiftBook
import Collatz.Community.Ledger.RaySiblingClass10033
import Collatz.Community.Ledger.RayFortyPaidDoors

namespace CollatzConjecture.RaySiblingOfficial
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open RayFortyPaidDoors (b)
open FifthBatchPhysical (cost)

theorem exact_price {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ)
    (below : Below (cost extra) P (b (10033+16384*z))) :
    Q P (b (10033+16384*z)) := by
  have addr : b (10033+16384*z)=RaySiblingLabelGraph.B z :=
    (RaySiblingClass10033.on_ray z).symm
  rw [addr] at below ⊢
  exact RaySiblingClass10033.all_extra inv extra z below

theorem exact_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (b (10033+16384*z))) :
    Q P (b (10033+16384*z)) := by
  have addr : b (10033+16384*z)=RaySiblingLabelGraph.B z :=
    (RaySiblingClass10033.on_ray z).symm
  rw [addr] at below ⊢
  exact RaySiblingClass10033.original_rank inv z below

theorem union_price {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (w : ℕ)
    (below : Below (cost extra) P (b (1841+8192*w))) :
    Q P (b (1841+8192*w)) :=
  RaySiblingClass10033.family_all inv extra w below

theorem union_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (w : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (b (1841+8192*w))) :
    Q P (b (1841+8192*w)) :=
  RaySiblingClass10033.family_support w P inv below

theorem translated_price (extra : ℕ → Prop) (z : ℕ)
    (x : RaySiblingShift.Checked) (_entry : x ∈ RaySiblingShift.book) :
    let c := x.val.1+x.val.2.1/2+x.val.2.1*z
    0<c ∧ c%9=1 ∧ cost extra c < cost extra (b (10033+16384*z)) := by
  have addr : b (10033+16384*z)=RaySiblingLabelGraph.B z :=
    (RaySiblingClass10033.on_ray z).symm
  rw [addr]
  exact RaySiblingClass10033.wallet extra (z:=z)
    (c:=x.val.1+x.val.2.1/2+x.val.2.1*z) (RaySiblingShift.all_ready x _entry z)

#print axioms translated_price
#print axioms union_price
#print axioms union_original
#print axioms exact_price
#print axioms exact_original
end CollatzConjecture.RaySiblingOfficial
