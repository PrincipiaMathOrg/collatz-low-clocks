import Collatz.Community.Ledger.WalletSecondRelease
import Collatz.Community.Ledger.WalletSignedNativeKernel
namespace CollatzConjecture.WalletSecondReleasePurchase
open WalletSecondRelease (J K E N)
open WalletWholeCalledExit (B O Y)
open WalletSignedNativeKernel (f Fits apply_fit cast_iter)
open private iter from Collatz.Community.Ledger.WalletWholeCalledExit
local notation "T" => shortcutStep

theorem cells (r : ℕ) (h : r=147 ∨ r=185) : Fits (-1) 9 r 8=true :=by
  rcases h with h|h <;> subst r <;> decide +kernel

theorem earliest : ∀ d∈List.range 8, ∀ r∈List.range (2^d), Fits (-1) 9 r d=false :=by
  decide +kernel

theorem contact {t s v u w : ℕ} (axis : Y v+112=2^(J t)*(3*u))
    (exit2 : 3^(E t)*(3*u)=5+2^(K s)*w)
    (cell : (3^(39+2*s)*w)%256=147 ∨ (3^(39+2*s)*w)%256=185) :
    T^[8+(K s+J t)] (Y v)=T^[8+(K s+(195+3*t))] (N v) :=by
  obtain ⟨high,low,_⟩:=WalletSecondRelease.phases axis exit2
  let X:=3^(39+2*s)*w
  have win:=apply_fit (s:=-1) (x:=X) (P:=9) (r:=X%256) (d:=8) (cells _ cell) rfl
  have e : (3:ℤ)^(41+2*s)=9*3^(39+2*s) :=by
    rw [show 41+2*s=2+(39+2*s) by omega,pow_add];ring
  change f^[8] (-1+(9:ℤ)*(X:ℤ))=f^[8] (-1+(X:ℤ)) at win
  dsimp [X] at win;push_cast at win
  apply Int.ofNat_inj.mp
  rw [Function.iterate_add_apply T 8 (K s+J t),Function.iterate_add_apply T 8 (K s+(195+3*t)),cast_iter 8,cast_iter 8,high,low,e]
  rw [mul_assoc]
  exact win

theorem reaches_of_native {v n j l : ℕ} (below : ∀ h,0<h → h≤2*B v → ReachesOne h)
    (pos : 0<n) (cheap : n≤2*B v) (hit : T^[j] (Y v)=T^[l] n) :
    ReachesOne (O v) ∧ ReachesOne (9*O v-1) ∧ ReachesOne (9*B v-1) :=by
  have target : ReachesOne (Y v) := (iter j _).mpr (by rw [hit];exact (iter l _).mp (below _ pos cheap))
  have base:=below (WalletCalledSisterCore.L v) (by unfold WalletCalledSisterCore.L;omega)
    (by unfold WalletCalledSisterCore.L B;omega)
  refine ⟨(iter 26 _).mpr (by rwa [(WalletCalledSisterCore.arms v).1]),?_,?_⟩
  · exact (iter 26 _).mpr (by rwa [(WalletWholeCalledExit.common v).2])
  · exact (iter 27 _).mpr (by rwa [(WalletWholeCalledExit.common v).1])

theorem funded {t s v u w : ℕ} (below : ∀ h,0<h → h≤2*B v → ReachesOne h)
    (axis : Y v+112=2^(J t)*(3*u)) (exit2 : 3^(E t)*(3*u)=5+2^(K s)*w)
    (cell : (3^(39+2*s)*w)%256=147 ∨ (3^(39+2*s)*w)%256=185) :
    ReachesOne (O v) ∧ ReachesOne (9*O v-1) ∧ ReachesOne (9*B v-1) :=
  reaches_of_native below (WalletSecondRelease.stock v).1 (WalletSecondRelease.stock v).2
    (contact axis exit2 cell)

#print axioms contact
#print axioms funded
end CollatzConjecture.WalletSecondReleasePurchase
