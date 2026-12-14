import Collatz.Community.Ledger.Original54HeightOneBook
import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.TernaryRow82Book
namespace CollatzConjecture.DepthEightWideGates
open Function
open EvenCoverActualParent (W)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace A
def v (u : ℕ) := 179044601+268435456*u
def k (u : ℕ) := 1991630+2985984*u
def gate (u : ℕ) := 2520658+3779136*u
def origin (u : ℕ) := 244+288*k u

theorem geometry (u : ℕ) :
    2048*(origin u+12)=6561*v u+70247 ∧ (56+72*k u)%16=8 ∧ (origin u+12)%128=64 ∧
    0<gate u ∧ gate u%576=82 ∧ 3*gate u<origin u := by unfold origin k v gate;omega

theorem heads (u : ℕ) : shortcutStep^[22] (81*v u-1)=gate u ∧ shortcutStep^[22] (v u-1)=9*gate u-1 := by
  have high:=lift (by decide +kernel : pair 22 0 14502612680 2520658 21743271936 3779136) u
  have low:=lift (by decide +kernel : pair 22 0 179044600 22685921 268435456 34012224) u
  rw [show 81*v u-1=14502612680+21743271936*u by unfold v;omega,
    show v u-1=179044600+268435456*u by unfold v;omega,
    show 9*gate u-1=22685921+34012224*u by unfold gate;omega]
  exact ⟨high,low⟩

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (origin u)) :
    W (gate u)=243000*gate u ∧ W (origin u)=81000*origin u ∧
    W (gate u)<W (origin u) ∧ (P (81*v u-1) ↔ P (v u-1)) := by
  obtain ⟨_,_,_,pos,row,sm⟩:=geometry u
  have norm : MersenneFiveWords.normal (origin u) := by
    left;unfold origin k;refine ⟨by omega,?_,by omega⟩;rintro ⟨n,hn⟩;omega
  have a:=TernaryRow82Book.fee82 row
  have b:=MersenneAdjacentPrice.exact_fee norm
  have cheap : W (gate u)<W (origin u) := by rw [a,b];omega
  have paid:=below _ pos (by omega) cheap
  obtain ⟨hi,lo⟩:=heads u
  have e:=lab inv 22 (81*v u-1)
  have f:=lab inv 22 (v u-1)
  rw [hi] at e;rw [lo] at f
  exact ⟨a,b,cheap,e.trans (paid.trans f.symm)⟩

theorem outside (n : ℕ) : v (8+9*n)%9=7 := by unfold v;omega

#print axioms original
#print axioms outside
end A

namespace B
def v (u : ℕ) := 262668537+268435456*u
def k (u : ℕ) := 2921834+2985984*u
def gate (u : ℕ) := 11093842+11337408*u
def origin (u : ℕ) := 244+288*k u

theorem geometry (u : ℕ) :
    2048*(origin u+12)=6561*v u+70247 ∧ (56+72*k u)%16=8 ∧ (origin u+12)%128=64 ∧
    0<gate u ∧ gate u%576=82 ∧ 3*gate u<origin u := by unfold origin k v gate;omega

theorem heads (u : ℕ) : shortcutStep^[22] (81*v u-1)=gate u ∧ shortcutStep^[22] (v u-1)=9*gate u-1 := by
  have high:=lift (by decide +kernel : pair 22 0 21276151496 11093842 21743271936 11337408) u
  have low:=lift (by decide +kernel : pair 22 0 262668536 99844577 268435456 102036672) u
  rw [show 81*v u-1=21276151496+21743271936*u by unfold v;omega,
    show v u-1=262668536+268435456*u by unfold v;omega,
    show 9*gate u-1=99844577+102036672*u by unfold gate;omega]
  exact ⟨high,low⟩

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (origin u)) :
    W (gate u)=243000*gate u ∧ W (origin u)=81000*origin u ∧
    W (gate u)<W (origin u) ∧ (P (81*v u-1) ↔ P (v u-1)) := by
  obtain ⟨_,_,_,pos,row,sm⟩:=geometry u
  have norm : MersenneFiveWords.normal (origin u) := by
    left;unfold origin k;refine ⟨by omega,?_,by omega⟩;rintro ⟨n,hn⟩;omega
  have a:=TernaryRow82Book.fee82 row
  have b:=MersenneAdjacentPrice.exact_fee norm
  have cheap : W (gate u)<W (origin u) := by rw [a,b];omega
  have paid:=below _ pos (by omega) cheap
  obtain ⟨hi,lo⟩:=heads u
  have e:=lab inv 22 (81*v u-1)
  have f:=lab inv 22 (v u-1)
  rw [hi] at e;rw [lo] at f
  exact ⟨a,b,cheap,e.trans (paid.trans f.symm)⟩

theorem outside (n : ℕ) : v (1+9*n)%9=7 := by unfold v;omega

#print axioms original
#print axioms outside
end B
end CollatzConjecture.DepthEightWideGates
