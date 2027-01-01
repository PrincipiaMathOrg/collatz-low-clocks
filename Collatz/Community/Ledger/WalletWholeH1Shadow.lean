import Collatz.Community.Ledger.WalletSixArmBarrier
import Collatz.Community.Ledger.WalletWholeH1
namespace CollatzConjecture.WalletWholeH1Shadow
open WalletSixArmBarrier (floorRate Miss)
open WalletWholeH1 (b low high)
open private ratio lift from Collatz.Community.Ledger.WalletSixArmBarrier
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option exponentiation.threshold 10000
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
theorem raw {t v H : ℕ} (vp : 0<v) (bounded : v≤2^2131) (lock : 2^H∣low t+v) :
    Miss (b t) (b t) H ∧ Miss (b t) (9*b t-1) H :=by
  have lin : high t+(9*v+28)=9*(low t+v):=by dsimp [high,low];omega
  have bl : 81*b t≤64*low t:=by dsimp [b,low];omega
  have bu : 729*b t≤64*high t:=by dsimp [b,high];omega
  have lf : 64*v≤81*floorRate:=(Nat.mul_le_mul_left 64 bounded).trans (by decide +kernel : 64*2^2131≤81*floorRate)
  have uf : 64*(9*v+28)≤729*floorRate:=(Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.mul_le_mul_left 9 bounded) 28)).trans (by decide +kernel : 64*(9*2^2131+28)≤729*floorRate)
  have lo:=ratio (by omega : 0<v) (by decide : 0<81) lock bl lf
  have cap : 2^H∣high t+(9*v+28):=by rw [lin];exact dvd_mul_of_dvd_right lock _
  have hi:=ratio (by omega : 0<9*v+28) (by decide : 0<729) cap bu uf
  have bp : 0<b t:=by dsimp [b];omega
  exact ⟨lift (baseSix t).1 (by omega) (by decide) lo,lift (baseSix t).2 (by omega) (by decide) hi⟩
theorem fixed (d seed m H : ℕ) (small : d≤2131) (odd : Odd m) :
    ∃ r<2^H,∀ n,let t:=seed+2^d*m*(r+2^H*n)
      Miss (b t) (b t) H ∧ Miss (b t) (9*b t-1) H :=by
  obtain ⟨v,vr,w,pre⟩:=WalletSuffixKernel.residue (low seed+1) 1 d (by decide)
  have base : low seed+(1+v)=2^d*w:=by have s:=pre 0;simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul] at s;omega
  have os : Odd (729*m):=(show Odd (729:ℕ) by decide).mul odd
  obtain ⟨r,rb,u,tail⟩:=WalletSuffixKernel.residue w (729*m) H os
  refine ⟨r,rb,?_⟩
  intro n
  apply raw (v:=1+v) (by omega) ((by omega : 1+v≤2^d).trans (Nat.pow_le_pow_right (by decide) small))
  refine ⟨2^d*(u+729*m*n),?_⟩
  have line (i : ℕ) : low (seed+i)=low seed+729*i:=by dsimp [low];ring
  rw [line,show low seed+729*(2^d*m*(r+2^H*n))+(1+v)=
    (low seed+(1+v))+2^d*((729*m)*(r+2^H*n)) by ring,base,←Nat.mul_add,tail n];ring
#print axioms raw
#print axioms fixed
end CollatzConjecture.WalletWholeH1Shadow
