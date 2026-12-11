import Collatz.Community.Ledger.MixedParentTwoDonors
import Collatz.Community.Ledger.CommonRankMixedCentre
namespace CollatzConjecture.MixedOriginalWallPurchase
open Function MixedNamedEvenHelper MersenneFiveWords
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
open private follow lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

def index (u : ℕ) := 2037+11264*u
def block (u : ℕ) := 10069+55296*u
def v (u : ℕ) := (3:ℕ)^(7*block u+3)

theorem exponent (u : ℕ) : a (9*index u)=11*block u+9 := by unfold a block index;omega

theorem phase (u : ℕ) : v u%8192=2329 := by
  unfold v
  induction u with
  | zero => rw [←Nat.powMod_def];decide +kernel
  | succ u ih =>
    change 3^(7*block (u+1)+3)%8192=2329
    rw [show 7*block (u+1)+3=(7*block u+3)+387072 by unfold block;omega,pow_add,Nat.mul_mod,ih,
      show 3^387072%8192=1 by rw [←Nat.powMod_def];decide +kernel]

theorem hit {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ) :
    P (27*2^(a (9*index u)-5)-17) ↔ P (729*2^(a (9*index u)-9)-17) := by
  let g:=block u
  have e:=exponent u
  have shapeL : 27*2^(a (9*index u)-5)=2^(11*g)*432 := by
    rw [show a (9*index u)-5=11*g+4 by omega,pow_add];ring
  have shapeU : 729*2^(a (9*index u)-9)=2^(11*g)*729 := by
    rw [show a (9*index u)-9=11*g by omega];ring
  have pwr : (2187:ℕ)^g=3^(7*g) := by rw [show (2187:ℕ)=3^7 by decide,←pow_mul]
  have vv : v u=3^(7*g)*27 := by unfold v g;rw [pow_add];rfl
  have lo:=lab inv (11*g) (2^(11*g)*432-17)
  have hi:=lab inv (11*g) (2^(11*g)*729-17)
  rw [blocks _ _ (by decide),pwr,show 3^(7*g)*432=16*v u by rw [vv];ring] at lo
  rw [blocks _ _ (by decide),pwr,show 3^(7*g)*729=27*v u by rw [vv];ring] at hi
  let k:=v u/8192
  have repr:=Nat.mod_add_div (v u) 8192
  rw [phase] at repr
  have x : 16*v u-17=val k (16*2329-17,16*8192) := by dsimp [val,k];omega
  have y : 27*v u-17=val k (27*2329-17,27*8192) := by dsimp [val,k];omega
  have paid:=follow inv k (16*2329-17,16*8192) (27*2329-17,27*8192) 17 13 (by decide +kernel)
  rw [←x,←y] at paid
  rw [shapeL,shapeU];exact lo.trans (paid.trans hi.symm)

#print axioms hit
end CollatzConjecture.MixedOriginalWallPurchase
