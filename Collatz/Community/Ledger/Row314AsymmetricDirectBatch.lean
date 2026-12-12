import Collatz.Community.Ledger.Row314AsymmetricDirectShield
import Collatz.Community.Ledger.Row314AsymmetricDirectUnmarked

namespace CollatzConjecture.Row314AsymmetricDirectBatch

open Row314AsymmetricDirect (Cell zeroCell oneCell sixCell named_batch)
open Row314AsymmetricDirectShield (SourcePhase named index cofactor)
open Row314BatchPointed (Discounted weight)
open Row314CommonRank (Below parent)
open Original54CrossedRank (Swapped)
open OriginalPaidRayResidual (Merged)
open ThreeLowPairRank (Q)
open private ownOne_address from Collatz.Community.Ledger.Row314AsymmetricDirectShield

theorem unmarked {f : Cell} {v : ℕ} (hit : SourcePhase f v) : ¬Discounted (f.buyer.value v) := by
  have eq : f.buyer.value v=82+576*((f.buyer.value v-82)/576) := by
    obtain ⟨address,even⟩ := ownOne_address hit
    unfold parent at address
    omega
  have outside := Row314AsymmetricDirectUnmarked.of_cofactor (cofactor hit)
  rwa [←eq] at outside

theorem batch_source {f : Cell} {v : ℕ} (hit : SourcePhase f v) : Swapped weight (f.buyer.value v) :=
  named_batch (named hit) v (unmarked hit)

theorem pay {f : Cell} {v : ℕ} (hit : SourcePhase f v) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below weight P (parent (index f v))) :
    Q P (parent (index f v)) := by
  rw [(ownOne_address hit).1] at below ⊢
  exact Original54CrossedRank.buy inv (batch_source hit) below

theorem examples :
    (Swapped weight (zeroCell.buyer.value (78200+131072*2)) ∧
      ¬Merged (zeroCell.buyer.value (78200+131072*2))) ∧
    (Swapped weight (oneCell.buyer.value (34509+131072*2)) ∧
      ¬Merged (oneCell.buyer.value (34509+131072*2))) ∧
    (Swapped weight (sixCell.buyer.value (36025+131072*4)) ∧
      ¬Merged (sixCell.buyer.value (36025+131072*4))) :=
  ⟨⟨batch_source (.zero 2),Row314AsymmetricDirectShield.zero_not_merged⟩,
   ⟨batch_source (.one 2),Row314AsymmetricDirectShield.one_not_merged⟩,
   ⟨batch_source (.six 4),Row314AsymmetricDirectShield.six_not_merged⟩⟩

#print axioms batch_source
#print axioms pay
#print axioms examples
end CollatzConjecture.Row314AsymmetricDirectBatch
