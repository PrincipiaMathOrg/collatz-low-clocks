import Mathlib
import Collatz.Ledger.TriplingIntervalRoute
namespace CollatzConjecture.TriplingClockTwoSimultaneousEscape
open TriplingAffineRoute
open private walk walk_label fits fits_sound from Collatz.Ledger.TriplingIntervalRoute
abbrev source : Form := (1125899906842623,3377699720527872)
abbrev target : Form := (801543976648703,2404631929946112)
def permit (x : Form) : Bool := decide (x.1%1099511627776=1099511627768 ∧ x.2%1099511627776=0) && fits source.1 source.2 38 1 x
def word : List ℕ := [2,2,0,0,0,4,2,2,2,1,1,2,2,1,1,1,2,2,2,2,1,2,0,0,3,3,3,5,1,1,1,3,3,3]
theorem verified : walk permit source word=some target := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem mixed_descent {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (cut : ∀ c,c%1099511627776=1099511627768 → V c ≤ c) {B n : ℕ}
    (ternary : n%3=0) (binary : n%1125899906842624=1125899906842623)
    (below : TriplingAgreementBelowWith V P B) (wallet : 38*n < V B) :
    ∃ m,0 < m ∧ m < n ∧ 1024*m+295=729*n ∧ (P n↔P m) := by
  let k:=n/3377699720527872
  have crt := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 1125899906842624)).mp
    (show Nat.ModEq 3 n 1125899906842623 ∧ Nat.ModEq 1125899906842624 n 1125899906842623 from ⟨ternary,binary⟩)
  change n%3377699720527872=1125899906842623 at crt
  have start : value source k=n := by
    dsimp only [value,source,k];rw [←crt];exact Nat.mod_add_div .. 
  have gate (c : Form) (pos : 0 < value c k) (ad : value c k%9=1) (ok : permit c=true) :
      P (value c k)↔P (9*value c k-1) := by
    obtain ⟨marked,finite⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨a,s⟩:=of_decide_eq_true marked
    have residue : value c k%1099511627776=1099511627768 := by
      unfold value;rw [Nat.add_mod,Nat.mul_mod,s,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,a]
    have bound:=fits_sound k finite
    change 1*value c k ≤ 38*value source k at bound
    rw [one_mul,start] at bound
    exact below _ pos ad ((cut _ residue).trans_lt (bound.trans_lt wallet))
  have eqv:=walk_label hp gate word source target verified
  rw [start] at eqv
  refine ⟨value target k,?_,?_,?_,eqv⟩ <;> clear * -start <;> dsimp only [value,target,source] at start ⊢ <;> omega
#print axioms verified
#print axioms mixed_descent
end CollatzConjecture.TriplingClockTwoSimultaneousEscape
