import Collatz.Community.Ledger.Row314Exact30ExportedTable
import Collatz.Community.Ledger.Row314Exact30InteriorBuyer
import Collatz.Community.Ledger.Row314Exact30Physical32D542D647Page00671ViaPortable
import Collatz.Community.Ledger.Row314Exact30TableRouter

namespace CollatzConjecture.Row314Exact30PortableSectorR161M6561B64S1R161M6561
open Row314Exact30TernaryTables (Table Covers)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
private def pages : Array Table := #[Row314Exact30ExportedTable.ofPage Row314Exact30Physical32D542D647Page00671ViaPortable.coupons (by decide +kernel) (@Row314Exact30Physical32D542D647Page00671ViaPortable.authentic)]
private def addresses : Array (Nat × Nat) := #[(0, 14)]
private def nodes : List Row314OrderedTernaryShape.ShapeNode := []
theorem funded : Covers 1 161 6561 :=
  Row314Exact30TableRouter.purchased (pages := pages) (whereAt := fun i => addresses[i]?)
    (nodes := nodes) (root := 0) (offset := 0) (by decide +kernel)
end CollatzConjecture.Row314Exact30PortableSectorR161M6561B64S1R161M6561

namespace CollatzConjecture.Row314Exact30PortableSectorR161M6561B64S0R161M6561
open Row314Exact30TernaryTables (Table Covers)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
private def pages : Array Table := #[Row314Exact30ExportedTable.ofPage Row314Exact30Physical32D542D647Page00671ViaPortable.coupons (by decide +kernel) (@Row314Exact30Physical32D542D647Page00671ViaPortable.authentic)]
private def addresses : Array (Nat × Nat) := #[(0, 14)]
private def nodes : List Row314OrderedTernaryShape.ShapeNode := []
theorem funded : Covers 0 161 6561 :=
  Row314Exact30TableRouter.purchased (pages := pages) (whereAt := fun i => addresses[i]?)
    (nodes := nodes) (root := 0) (offset := 0) (by decide +kernel)
end CollatzConjecture.Row314Exact30PortableSectorR161M6561B64S0R161M6561

namespace CollatzConjecture.Row314Exact30PortableSectorR161M6561B64Original
open Row314Exact30OriginalClient (buyer)
open Row314Exact30InteriorBuyer (markedIndex)
open Row314Exact30SignedPortfolio (physical)
theorem original (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex (161+6561*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (161+6561*k))) := by
  apply Row314Exact30InteriorBuyer.at_buyer _ inv prior
  apply Row314Exact30SignedPortfolio.selected
  have bound : physical (161+6561*k) < 2 :=
    (Row314Common13UpperPorts.sign ((shortcutStep^[42]) (9*Row314Exact30OriginalClient.source (161+6561*k)-1))).isLt
  rcases (show physical (161+6561*k) = 0 ∨ physical (161+6561*k) = 1 by omega) with h | h
  · rw [h]; exact Row314Exact30PortableSectorR161M6561B64S0R161M6561.funded k
  · rw [h]; exact Row314Exact30PortableSectorR161M6561B64S1R161M6561.funded k
#print axioms original
end CollatzConjecture.Row314Exact30PortableSectorR161M6561B64Original
