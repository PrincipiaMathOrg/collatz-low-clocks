import Collatz.Community.Ledger.WalletWholeCalledExit
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.WalletPairedAll
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletCalledSisterCore
open WalletWholeCalledExit (B O Y common)
open private short combine from Collatz.Community.Ledger.WalletSoleLockPurchases
open Row314FootRank (Foot b243_0)
open Row314JointCheap (book729_13)
open Row314CommonRank (parent Paid)
local notation "T" =>shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
def D (v : ℕ) :=132444697906+139314069504*v
def F (v : ℕ) :=427474+419904*(230+243*v)
def Z (v : ℕ) :=268503351977+282429536481*v
def L (v : ℕ) :=122772455+129140163*v
def M (v : ℕ) :=9944568593+10460353203*v

theorem foot (v : ℕ) (rem : v%64=3) : Foot (F v) :=by
  let g:=b243_0[12]'(by decide +kernel)
  refine ⟨b243_0,.of243_0,g,List.getElem_mem (by decide +kernel),?_⟩
  change (427474+419904*(230+243*v))%8957952=8965522%8957952;omega

theorem prices (v : ℕ) (hit : Foot (F v)) : Row314FootCallerCheap.Called (D v) ∧ Row314FootCallerCheap.Called (O v) ∧ D v<O v :=by
  have owner : Row314FootCallerCheap.Called (O v) :=by
    let g:=book729_13[0]'(by decide +kernel)
    refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),230+243*v,hit,?_⟩
    change 139530216754+146767085568*v=614868274+603979776*(230+243*v);omega
  have donor : Row314FootCallerCheap.Called (D v) :=by
    let g:=book729_13[8]'(by decide +kernel)
    refine ⟨⟨427474,419904⟩,book729_13,.of729_13,g,List.getElem_mem (by decide +kernel),230+243*v,hit,?_⟩
    change 132444697906+139314069504*v=583644466+573308928*(230+243*v);omega
  exact ⟨donor,owner,by unfold D O;omega⟩
private theorem ol (k : ℕ) : T^[26] (139530216754+146767085568*k)=122772455+129140163*k :=by
  have p8:=short (a:=139530216754) (s:=146767085568) (j:=8) (b:=44148232646) (z:=46438023168) (by decide +kernel)
  have p16:=short (a:=44148232646) (s:=46438023168) (j:=8) (b:=1552086304) (z:=1632586752) (by decide +kernel)
  have p24:=short (a:=1552086304) (s:=1632586752) (j:=8) (b:=54565535) (z:=57395628) (by decide +kernel)
  have p26:=short (a:=54565535) (s:=57395628) (j:=2) (b:=122772455) (z:=129140163) (by decide +kernel)
  exact (combine (combine (combine p8 p16) p24) p26) k
private theorem dl (k : ℕ) : T^[18] (132444697906+139314069504*k)=9944568593+10460353203*k :=by
  have p8:=short (a:=132444697906) (s:=139314069504) (j:=8) (b:=41906330198) (z:=44079842304) (by decide +kernel)
  have p16:=short (a:=41906330198) (s:=44079842304) (j:=8) (b:=13259424790) (z:=13947137604) (by decide +kernel)
  have p18:=short (a:=13259424790) (s:=13947137604) (j:=2) (b:=9944568593) (z:=10460353203) (by decide +kernel)
  exact (combine (combine p8 p16) p18) k
private theorem du (k : ℕ) : T^[18] (1192002281153+1253826625536*k)=268503351977+282429536481*k :=by
  have p8:=short (a:=1192002281153) (s:=1253826625536) (j:=8) (b:=377156971772) (z:=396718580736) (by decide +kernel)
  have p16:=short (a:=377156971772) (s:=396718580736) (j:=8) (b:=1074013407908) (z:=1129718145924) (by decide +kernel)
  have p18:=short (a:=1074013407908) (s:=1129718145924) (j:=2) (b:=268503351977) (z:=282429536481) (by decide +kernel)
  exact (combine (combine p8 p16) p18) k

theorem arms (v : ℕ) : T^[26] (O v)=L v ∧ T^[18] (D v)=M v ∧ T^[18] (9*D v-1)=Z v :=by
  have eq : 9*D v-1=1192002281153+1253826625536*v :=by unfold D;omega
  exact ⟨ol v,dl v,eq ▸ du v⟩

theorem buy {tariff : ℕ → ℕ} {h v : ℕ} (address : parent h=O v) (cheap : tariff (D v)<tariff (O v))
    (lo : Row314SmallerTransfers.Meets (L v) (M v)) (hi : Row314SmallerTransfers.Meets (Y v) (Z v)) :
    Paid tariff h :=by
  obtain ⟨ld,hd,meet⟩:=lo
  obtain ⟨lu,hu,same⟩:=hi
  have low : T^[ld+26] (O v)=T^[hd+18] (D v) :=by
    rw [Function.iterate_add_apply,Function.iterate_add_apply,(arms v).1,(arms v).2.1,meet]
  have high : T^[lu+26] (9*O v-1)=T^[hu+18] (9*D v-1) :=by
    rw [Function.iterate_add_apply,Function.iterate_add_apply,(common v).2,(arms v).2.2,same]
  refine Or.inr (Or.inr (Or.inl ⟨D v,by unfold D;omega,by unfold D;omega,?_,?_,?_⟩))
  · rwa [address]
  · rw [address];exact ⟨_,_,low⟩
  · rw [address];exact ⟨_,_,high⟩

theorem buy_below {tariff : ℕ → ℕ} {h v : ℕ} (address : parent h=O v) (cheap : tariff (D v)<tariff (O v))
    (below : ∀ n,0<n → n≤2*B v → ReachesOne n) (hi : Row314SmallerTransfers.Meets (Y v) (Z v)) :
    Paid tariff h :=by
  obtain ⟨j,lo⟩:=(reachesOne_iff_shortcut _).mp (below (L v) (by unfold L;omega) (by unfold L B;omega))
  obtain ⟨k,tt⟩:=(reachesOne_iff_shortcut _).mp (below (M v) (by unfold M;omega) (by unfold M B;omega))
  exact buy address cheap ⟨j,k,lo.trans tt.symm⟩ hi

#print axioms prices
#print axioms arms
#print axioms buy_below
end CollatzConjecture.WalletCalledSisterCore
