import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314B08PricedNegativeCentres
open Axis36OddGate (Agree B N)
open Axis36ReturnPrice (buyer Matching)
open Row314B08GateFourInterior (BuyerExclusion buyer_price helpers35 live35)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314CommonRank (Below)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

theorem affine_pair {i j a s c t u w : ℕ}
    (left : replay i a s = some (u,w)) (right : replay j c t = some (u,w)) (n : ℕ) :
    ShortcutMeets (a+s*n) (c+t*n) :=
  ⟨i,j,(replay_sound i a s u w left n).trans (replay_sound j c t u w right n).symm⟩

namespace Pole10
def wallet (j : ℕ) := 269733682+301989888*j
def row (n : ℕ) := 11658982285231511797563+18889465931478580854784*n
def idx (n : ℕ) := 98673811307161840928278636585287478+159867778457540412217457710844608512*n

theorem cap (j : ℕ) : old (wallet j) ≤ K*wallet j := by
  classical
  by_cases h : Discounted (wallet j)
  · rw [show old (wallet j) = wallet j from Row314CostlyTerminalLift.at_discount h]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · rw [show old (wallet j) = K*Row314BatchRetainedShield.stock (wallet j) from
        Row314CostlyTerminalLift.at_retained h]
    exact le_of_eq (congrArg (fun c => K*c) (Row314Shared54Coupons.wallet24 j))

theorem words0 : replay 74 13550785854560189336464046160896 21954498384366816863359365808128 = some (2463230792751687050426835851320615779029,3990838394187339929534246675572349035227) ∧
    replay 115 268186439026646441458242133456653013788805313 434506072600812976569214971684297389484539904 = some (2463230792751687050426835851320615779029,3990838394187339929534246675572349035227) := by decide +kernel

theorem words1 : replay 74 121957072691041704028176415448066 197590485459301351770234292273152 = some (515000367502211921178421990884869,834385168331080533771857328695283) ∧
    replay 115 29798493225182937939804681495183668198756146 48278452511201441841023885742699709942726656 = some (515000367502211921178421990884869,834385168331080533771857328695283) := by decide +kernel

theorem paths (n : ℕ) : Matching (row n) (wallet (idx n)) := by
  right
  constructor
  · rw [show N (row n) = 13550785854560189336464046160896+21954498384366816863359365808128*n by unfold N row; omega,
        show 9*wallet (idx n)-1 = 268186439026646441458242133456653013788805313+434506072600812976569214971684297389484539904*n by unfold wallet idx; omega]
    exact affine_pair words0.1 words0.2 n
  · rw [show 9*N (row n)+2 = 121957072691041704028176415448066+197590485459301351770234292273152*n by unfold N row; omega,
        show wallet (idx n) = 29798493225182937939804681495183668198756146+48278452511201441841023885742699709942726656*n by unfold wallet idx; omega]
    exact affine_pair words1.1 words1.2 n

theorem price (excluded : BuyerExclusion) (n : ℕ) : old (wallet (idx n)) < old (buyer (row n)) := by
  rw [show old (buyer (row n)) = L * buyer (row n) from buyer_price _ (live35 _) (excluded _)]
  have small : wallet (idx n) < 2^30 * buyer (row n) := by unfold wallet idx buyer B row; omega
  calc
    old (wallet (idx n)) ≤ K * wallet (idx n) := cap _
    _ < K * (2^30 * buyer (row n)) := Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)
    _ = L * buyer (row n) := by change K * (2^30 * buyer (row n)) = (K*2^30)*buyer (row n); exact (Nat.mul_assoc _ _ _).symm

theorem original (excluded : BuyerExclusion) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (below : Below old P (buyer (row n))) : Agree P (buyer (row n)) := by
  apply ((paths n).transport inv (helpers35 excluded _ below)).mpr
  exact below _ (by unfold wallet; omega) (by unfold wallet; omega) (price excluded n)

#print axioms words0
#print axioms words1
#print axioms paths
#print axioms price
#print axioms original
end Pole10

namespace Pole28
def wallet (j : ℕ) := 222758829874+309237645312*j
def row (n : ℕ) := 1585375496321152387590124226541570875+340282366920938463463374607431768211456*n
def idx (n : ℕ) := 25591956251389939960153477475728423647182624+5493015041274475160578717666724944775705788416*n

theorem cap (j : ℕ) : old (wallet j) ≤ K*wallet j := by
  classical
  by_cases h : Discounted (wallet j)
  · rw [show old (wallet j) = wallet j from Row314CostlyTerminalLift.at_discount h]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · rw [show old (wallet j) = K*Row314BatchRetainedShield.stock (wallet j) from
        Row314CostlyTerminalLift.at_retained h]
    exact le_of_eq (congrArg (fun c => K*c) (Row314Shared54Coupons.wallet1 j))

theorem words0 : replay 128 1842620850100075677131050378252446502328729600 395497082971762211561667672004196023850816765952 = some (2790756905703343789290492142613724816771367381054886975,599003433304810403471059943169868346577158542512617035467) ∧
    replay 160 7913996290107543360402916480722687360644333931360288562 1698647037027117190145995738478476697212493992652326305792 = some (2790756905703343789290492142613724816771367381054886975,599003433304810403471059943169868346577158542512617035467) := by decide +kernel

theorem words1 : replay 128 16583587650900681094179453404272018520958566402 3559473746745859904055009048037764214657350893568 = some (121990742854256550899928516578344856471615,26183890704263137277674192438430182020124347) ∧
    replay 160 71225966610967890243626248326504186245799005382242597057 15287823333244054711313961646306290274912445933870936752128 = some (121990742854256550899928516578344856471615,26183890704263137277674192438430182020124347) := by decide +kernel

theorem paths (n : ℕ) : Matching (row n) (wallet (idx n)) := by
  left
  constructor
  · rw [show N (row n) = 1842620850100075677131050378252446502328729600+395497082971762211561667672004196023850816765952*n by unfold N row; omega,
        show wallet (idx n) = 7913996290107543360402916480722687360644333931360288562+1698647037027117190145995738478476697212493992652326305792*n by unfold wallet idx; omega]
    exact affine_pair words0.1 words0.2 n
  · rw [show 9*N (row n)+2 = 16583587650900681094179453404272018520958566402+3559473746745859904055009048037764214657350893568*n by unfold N row; omega,
        show 9*wallet (idx n)-1 = 71225966610967890243626248326504186245799005382242597057+15287823333244054711313961646306290274912445933870936752128*n by unfold wallet idx; omega]
    exact affine_pair words1.1 words1.2 n

theorem price (excluded : BuyerExclusion) (n : ℕ) : old (wallet (idx n)) < old (buyer (row n)) := by
  rw [show old (buyer (row n)) = L * buyer (row n) from buyer_price _ (live35 _) (excluded _)]
  have small : wallet (idx n) < 2^30 * buyer (row n) := by unfold wallet idx buyer B row; omega
  calc
    old (wallet (idx n)) ≤ K * wallet (idx n) := cap _
    _ < K * (2^30 * buyer (row n)) := Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)
    _ = L * buyer (row n) := by change K * (2^30 * buyer (row n)) = (K*2^30)*buyer (row n); exact (Nat.mul_assoc _ _ _).symm

theorem original (excluded : BuyerExclusion) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (below : Below old P (buyer (row n))) : Agree P (buyer (row n)) := by
  apply ((paths n).transport inv (helpers35 excluded _ below)).mpr
  exact below _ (by unfold wallet; omega) (by unfold wallet; omega) (price excluded n)

#print axioms words0
#print axioms words1
#print axioms paths
#print axioms price
#print axioms original
end Pole28

end CollatzConjecture.Row314B08PricedNegativeCentres
