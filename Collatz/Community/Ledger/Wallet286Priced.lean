import Collatz.Community.Ledger.Wallet286OriginalClocks
import Collatz.Community.Ledger.WalletBoundedPaid
namespace CollatzConjecture.Wallet286Priced
open WalletWholeCalledExit (O Y)
open Wallet286OriginalClocks (seed)
open WalletAdditiveArithmetic (C)
open WalletBoundedPaid (Bounded)
open Row314CommonRank (parent Paid)

private theorem dv6 (t V : ℕ) : 64∣2^(123+2*t)*V:=dvd_mul_of_dvd_left
  (show 2^6∣2^(123+2*t) from Nat.pow_dvd_pow _ (by omega)) _

private theorem addr0 (v : ℕ) : parent (O v/288)=O v :=by unfold parent O;omega

private theorem co9 (c : ℕ) (row : c%419904=320914) : c%9=1 :=by
  have m:=Nat.mod_mod_of_dvd c (by decide : 9∣419904)
  rw [row] at m
  exact m.symm

set_option maxHeartbeats 75000
theorem bounded {v U V : ℕ} (W : ℕ→ℕ)
    (cap : ∀ c,c%419904=320914 → W c≤2^128*c) (floor : O v≤W (O v))
    (h : ℕ) (head : Y v+112=2^199*U)
    (shell : 3^130*U=5+2^(240+2*(2^284*h))*V) (phase : V ≡ seed [MOD 2^286]) :
    Bounded W (O v/288) (751+2*(2^284*h)) :=by
  let t:=2^284*h
  let n:=2^(123+2*t)*V
  have sh : 3^130*U=5+2^117*n :=by
    dsimp only [n];rw [←Nat.mul_assoc,←pow_add,show 117+(123+2*t)=240+2*t by ring]
    exact shell
  have dv : 64∣n:=dv6 t V
  have row:=WalletAdditiveArithmetic.row sh dv
  have cheap:W (C n)<W (O v) :=(cap _ row).trans_lt ((WalletAdditiveArithmetic.cash sh head).trans_le floor)
  have cpos:0<C n :=by unfold C;positivity
  have co : C n%9=1:=co9 _ row
  have eq:=Wallet286OriginalClocks.on_class h head shell phase
  have addr:=addr0 v
  have within : 409+2*t≤751+2*t:=Nat.add_le_add_right (by decide) _
  refine Or.inr (Or.inr (Or.inl ⟨C n,cpos,co,?_,?_,?_⟩))
  · rw [addr];exact cheap
  · rw [addr];exact ⟨751+2*t,le_rfl,409+2*t,within,eq.1⟩
  · rw [addr];exact ⟨751+2*t,le_rfl,409+2*t,within,eq.2⟩

#print axioms bounded
end CollatzConjecture.Wallet286Priced
