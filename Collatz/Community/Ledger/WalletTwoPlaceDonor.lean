import Collatz.Community.Ledger.WalletCalledSisterCore
import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletTwoPlaceDonor
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (D F L M Z)
open PairedWalk (Sparse)
open Row314CommonRank (parent Paid)
open Row314FootRank (Foot b81_64 b243_22 b729_188)
local notation "T" =>shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
def Pair (v : ℕ) : Prop:=(∃ j : ℕ,T^[j] (L v)=T^[j] (M v)) ∧
    ∃ k : ℕ,T^[k] (Y v)=T^[k] (Z v)

/-- Both comparisons use one named physical donor. The density conclusion holds for every positive
stride and every translate, including a whole mixed CRT cylinder. -/
theorem sparse (r s : ℕ) (pos : 0<s) : Sparse (fun t=>¬Pair (r+s*t)) :=by
  let Low:ℕ→Prop:=fun t=>∀ j : ℕ,T^[j] (L (r+s*t))≠T^[j] (M (r+s*t))
  let Up:ℕ→Prop:=fun t=>∀ j : ℕ,T^[j] (Y (r+s*t))≠T^[j] (Z (r+s*t))
  have low : Sparse Low :=by
    apply PairedWalk.sparse_affine (L r) (M r) 4 (129140163*s) (by positivity)
    intro t ht j eq
    apply ht j
    convert eq using 2 <;> simp only [L,M] <;> ring
  have up : Sparse Up :=by
    apply PairedWalk.sparse_affine (Z r) (Y r) 2 (282429536481*s) (by positivity)
    intro t ht j eq
    apply ht j
    convert eq.symm using 2 <;> simp only [Y,Z] <;> ring
  apply (low.union up).subset
  intro t hd
  dsimp [Low,Up]
  by_contra! both
  exact hd both

theorem buys {tariff : ℕ→ℕ} {v : ℕ} (q : Pair v) (cheap : tariff (D v)<tariff (O v)) :
    Paid tariff (O v/288) :=by
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩:=q
  apply WalletCalledSisterCore.buy (v:=v) (by unfold parent O;omega) cheap
  · exact ⟨j,j,hj⟩
  · exact ⟨k,k,hk⟩

def Active (v : ℕ) :=v%128=15 ∨ v%64=3 ∨ v%2048=1901 ∨ v%4096=2083

private theorem foot128 (v : ℕ) (rem : v%128=15) : Foot (F v) :=by
  let g:=b81_64[0]'(by decide +kernel)
  refine ⟨b81_64,.of81_64,g,List.getElem_mem (by decide +kernel),?_⟩
  change (427474+419904*(230+243*v))%663552=1189522%663552
  omega

private theorem foot2048 (v : ℕ) (rem : v%2048=1901) : Foot (F v) :=by
  let g:=b243_22[0]'(by decide +kernel)
  refine ⟨b243_22,.of243_22,g,List.getElem_mem (by decide +kernel),?_⟩
  change (427474+419904*(230+243*v))%1179648=1287442%1179648
  omega

private theorem foot4096 (v : ℕ) (rem : v%4096=2083) : Foot (F v) :=by
  let g:=b729_188[0]'(by decide +kernel)
  refine ⟨b729_188,.of729_188,g,List.getElem_mem (by decide +kernel),?_⟩
  change (427474+419904*(230+243*v))%21233664=26715538%21233664
  omega

theorem genuine {v : ℕ} (active : Active v) : Foot (F v) :=by
  rcases active with h|h|h|h
  · exact foot128 v h
  · exact WalletCalledSisterCore.foot v h
  · exact foot2048 v h
  · exact foot4096 v h

theorem qualified {r s : ℕ} (pos : 0<s) (axis : ∀ t,Active (r+s*t)) :
    Sparse (fun t=>¬(Foot (F (r+s*t)) ∧ Pair (r+s*t))) :=by
  apply (sparse r s pos).subset
  intro t miss yes
  exact miss ⟨genuine (axis t),yes⟩

#print axioms sparse
#print axioms genuine
#print axioms qualified
end CollatzConjecture.WalletTwoPlaceDonor
