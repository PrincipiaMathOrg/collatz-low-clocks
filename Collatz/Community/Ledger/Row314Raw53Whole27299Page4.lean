import Collatz.Community.Ledger.Row314RegisteredCarryCharts
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53Whole27299
open Function
open Row314DirectAffineCoupons (stock val)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314SignedCarryBuyer (Crest)
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

theorem wallet20 (k : ℕ) : stock (13971347200213428109778885822448178 + 23365335863406724328387233481490432 * k) = (13971347200213428109778885822448178 + 23365335863406724328387233481490432 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_51378,.b124416_51378Path,Row314JointInterior.b124416_51378[1]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (13971347200213428109778885822448178 + 23365335863406724328387233481490432 * k) % 309237645312 = 746176709170 % 309237645312
  omega


theorem chart20 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2084929391+3486784401*k))) :
    ThreeLowPairRank.Q P (buyer (2084929391+3486784401*k)) :=
  Row314SignedFloorBuyer.original 2084929391 3486784401 (13971347200213428109778885822448178,23365335863406724328387233481490432) 111 false .zero wallet20 (by decide +kernel) k True.intro inv below

private def foot_b81_73_0 : FootEntry :=
  ⟨⟨710578,373248⟩, Row314FootRank.b81_73[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_73, .b81_73, .of81_73, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_158_7 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_158[7]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_158, .breplace243_158, List.getElem_mem (by decide +kernel)⟩⟩

private def c21 : Chart := ⟨foot_b81_73_0,unit_replace243_158_7,(1688782163586441858405368,1813388729421943762059264),(4397870217673025672929,4722366482869645213696),3247190858,3486784401,92,true⟩

theorem chart21 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (3247190858+3486784401*k))) :
    ThreeLowPairRank.Q P (buyer (3247190858+3486784401*k)) :=
  Row314RegisteredCarryCharts.original c21 (by decide +kernel) k inv below

#print axioms chart20
#print axioms chart21
end CollatzConjecture.Row314Raw53Whole27299
