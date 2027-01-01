import Collatz.Community.Ledger.WalletMixedPoleRank
import Collatz.Community.Ledger.WalletFivePolePurchases
import Collatz.Community.Ledger.WalletPoleRawUpgrade
namespace CollatzConjecture.WalletMixedPolePurchases
open ThreeHeightSixGateCertificates (Form value)
open WalletMixedPoleSheets
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open OriginalMarkedOwner (tariff)
private theorem native (o t : ℕ) :
    o∈[237093,1521168,17829888,114241740,846641625] →
    old (value (ownerForm o) t)=K*value (ownerForm o) t := by
  intro mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h <;> subst o
  · exact WalletFivePolePurchases.native (by change (7892904754+14693280768*t)%2304=2098;omega) (WalletActualPolePrices.unit_237093 t)
  · exact WalletFivePolePurchases.native (by change (301043708722+396718580736*t)%2304=2098;omega) (WalletActualPolePrices.unit_1521168 t)
  · exact WalletFivePolePurchases.native (by change (338618999602+1190155742208*t)%2304=2098;omega) (WalletActualPolePrices.unit_17829888 t)
  · exact WalletFivePolePurchases.native (by change (560751906610+1190155742208*t)%2304=2098;omega) (WalletActualPolePrices.unit_114241740 t)
  · exact WalletFivePolePurchases.native (by change (7306363146034+10711401679872*t)%2304=2098;omega) (WalletActualPolePrices.unit_846641625 t)
theorem pay {s : Sheet} (mem : s∈book) (t : ℕ) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below old P (value s.edge.b t)) :
    ThreeLowPairRank.Q P (value s.edge.b t) := WalletMixedPoleRank.pay (Nat.succ_pos _) native mem t inv below
#print axioms pay
end CollatzConjecture.WalletMixedPolePurchases
