import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletSixTritPurchase
open WalletWholeCalledExit (B O Y common)
open private short combine from Collatz.Community.Ledger.WalletSoleLockPurchases
open private iter from Collatz.Community.Ledger.WalletWholeCalledExit
local notation "T" =>shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
private theorem path (k : ℕ) : T^[45] (26784076295935+35184372088832*k)=Y (554+729*k) :=by
  have p8:=short (a:=26784076295935) (s:=35184372088832) (j:=8) (b:=686446580381390) (z:=901736973729792) (by decide +kernel)
  have p16:=short (a:=686446580381390) (s:=901736973729792) (j:=8) (b:=1954763894914199) (z:=2567836929097728) (by decide +kernel)
  have p24:=short (a:=1954763894914199) (s:=2567836929097728) (j:=8) (b:=206166504541732) (z:=270826551115776) (by decide +kernel)
  have p32:=short (a:=206166504541732) (s:=270826551115776) (j:=8) (b:=65232370577659) (z:=85691213438976) (by decide +kernel)
  have p40:=short (a:=65232370577659) (s:=85691213438976) (j:=8) (b:=185759367777791) (z:=244019119519584) (by decide +kernel)
  have p45:=short (a:=185759367777791) (s:=244019119519584) (j:=5) (b:=1410610199062607) (z:=1853020188851841) (by decide +kernel)
  exact ((combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p45) k).trans (by unfold Y;ring)

def N (k : ℕ) := 26784076295935+35184372088832*k
theorem receipt (k : ℕ) : 0<N k ∧ N k<2*B (554+729*k) ∧ T^[45] (N k)=Y (554+729*k) :=by
  refine ⟨by unfold N;omega,by unfold N B;omega,path k⟩

theorem original (k : ℕ) : let v:=554+729*k
    T^[45] (N k)=T^[27] (9*B v-1) ∧ T^[45] (N k)=T^[26] (9*O v-1) :=by
  exact ⟨(receipt k).2.2.trans (common _).1.symm,(receipt k).2.2.trans (common _).2.symm⟩

theorem discharge {v : ℕ} (trit : v%729=554) (small : ∀ n,0<n → n≤2*B v → ReachesOne n) :
    ReachesOne (9*B v-1) ∧ ReachesOne (9*O v-1) :=by
  obtain ⟨k,rfl⟩ : ∃ k,v=554+729*k := ⟨v/729,by omega⟩
  have h := (iter 45 (N k)).mp (small _ (receipt k).1 (receipt k).2.1.le)
  exact ⟨(iter 27 _).mpr ((original k).1 ▸ h),(iter 26 _).mpr ((original k).2 ▸ h)⟩
#print axioms receipt
#print axioms original
#print axioms discharge
end CollatzConjecture.WalletSixTritPurchase
