import Collatz.Community.Ledger.WalletWholeH1Shadow
namespace CollatzConjecture.WalletWholePairBook
open WalletWholeH1 (b low high)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxHeartbeats 1600000
set_option cbv.maxSteps 1800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 6000
def arm (hi : Bool) (t : ℕ) :=if hi then 9*b t-1 else b t
def start (hi : Bool) (t : ℕ) :=if hi then high t else low t
def coeff (hi : Bool) : ℕ :=if hi then 6561 else 729
def base (hi : Bool) (r : ℕ) :=shortcutStep^[9] (start hi r)
def slope (hi : Bool) (r : ℕ) :=shortcutSlope 9 (start hi r)*coeff hi
def Good (hi : Bool) (r : ℕ) :=b r≤5*base hi r ∧ 576*512≤5*slope hi r
instance (hi : Bool) (r : ℕ) : Decidable (Good hi r) :=by unfold Good;infer_instance
theorem table : ∀ r : Fin 512,Good false r ∨ Good true r :=by decide_cbv
theorem affine (hi : Bool) (r k : ℕ) :
    shortcutStep^[15] (arm hi (r+512*k))=base hi r+slope hi r*k :=by
  have origin (t : ℕ) : shortcutStep^[6] (arm hi t)=start hi t:=by
    cases hi
    · exact (baseSix t).1
    · exact (baseSix t).2
  have line : start hi (r+512*k)=start hi r+2^9*(coeff hi*k):=by cases hi <;> dsimp [start,coeff,low,high] <;> ring
  rw [show 15=9+6 by decide,Function.iterate_add_apply,origin,line,shortcutIterate_add_pow]
  unfold base slope;ring
theorem ratio {a : Bool} {r : ℕ} (ok : Good a r) (k : ℕ) : b (r+512*k)≤5*(base a r+slope a r*k) :=by
  have step:=Nat.mul_le_mul_right k ok.2
  have first:=ok.1
  dsimp [b] at first ⊢;rw [Nat.mul_add 5,Nat.mul_add 576,←Nat.mul_assoc 576,←Nat.mul_assoc 5];omega
private theorem odd_coeff (k y : ℕ) : Odd (shortcutSlope k y) :=by
  induction k generalizing y with
  | zero=>exact ⟨0,rfl⟩
  | succ k ih=>
    rw [shortcutSlope];apply Odd.mul _ (ih _)
    split <;> decide
theorem odd (a : Bool) (r : ℕ) : Odd (slope a r) :=
  (odd_coeff _ _).mul (by cases a <;> decide +kernel)
#print axioms table
#print axioms affine
end CollatzConjecture.WalletWholePairBook
