import Mathlib
import Collatz.Ledger.TriplingIntervalRoute

/-!
# The clock-two mixed point at its exact optimal wallet

The 34 letter word below (here cut into four chunks) is the one found by @svenullrich for the
clock-two mixed point `n % 3 = 0`, `n % 2^50 = 2^50 - 1`
(`TriplingClockTwoSimultaneousEscape.lean`, wallet `38*n < V B`).

An exhaustive minimax search over the whole six letter affine grammar of
`Collatz.Ledger.TriplingIntervalRoute` at this source form shows that the first purchase of the word
sits at `18*n + 10` and the second at `(3^9/2^10)*n + 11491/2^60`, that no descending word at this
point has a cheaper most expensive purchase, and that therefore the factor `38` is slack:
`77/4 = 19.25` suffices and no budget below `3^9/2^10 = 19.2216796875` is possible. This file
replays the same word under the sharper permit `fits source.1 source.2 77 4`, so the wallet
hypothesis becomes `77*n < 4*V B` instead of `38*n < V B`.
-/

namespace CollatzConjecture.ClockTwoMixedWalletSharp
open TriplingAffineRoute
open private walk walk_label fits fits_sound from Collatz.Ledger.TriplingIntervalRoute

abbrev source : Form := (1125899906842623,3377699720527872)
abbrev m1 : Form := (615585774066204428,1846757322198614016)
abbrev m2 : Form := (97387593162817499,292162779488452608)
abbrev m3 : Form := (194775186325634999,584325558976905216)
abbrev target : Form := (801543976648703,2404631929946112)

/-- The dyadic zero charge class `2^40-8` together with the sharpened budget `77/4`. -/
def permit (x : Form) : Bool :=
  decide (x.1%1099511627776=1099511627768 ∧ x.2%1099511627776=0) && fits source.1 source.2 77 4 x

def w1 : List ℕ := [2,2,0,0,0,4,2,2,2]
def w2 : List ℕ := [1,1,2,2,1,1,1,2,2]
def w3 : List ℕ := [2,2,1,2,0,0,3,3,3]
def w4 : List ℕ := [5,1,1,1,3,3,3]

set_option maxHeartbeats 1000000 in
theorem v1 : walk permit source w1=some m1 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem v2 : walk permit m1 w2=some m2 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem v3 : walk permit m2 w3=some m3 := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem v4 : walk permit m3 w4=some target := by decide +kernel

set_option maxHeartbeats 2500000 in
/-- The clock-two mixed point under a `19.25*n` wallet. -/
theorem mixed_descent_sharp {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (cut : ∀ c,c%1099511627776=1099511627768 → V c ≤ c) {B n : ℕ}
    (ternary : n%3=0) (binary : n%1125899906842624=1125899906842623)
    (below : TriplingAgreementBelowWith V P B) (wallet : 77*n < 4*V B) :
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
    change 4*value c k ≤ 77*value source k at bound
    rw [start] at bound
    exact below _ pos ad (lt_of_le_of_lt (cut _ residue)
      (Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt bound wallet)))
  have eqv:=(((walk_label hp gate w1 source m1 v1).trans (walk_label hp gate w2 m1 m2 v2)).trans
    (walk_label hp gate w3 m2 m3 v3)).trans (walk_label hp gate w4 m3 target v4)
  rw [start] at eqv
  refine ⟨value target k,?_,?_,?_,eqv⟩ <;> clear * -start <;> dsimp only [value,target,source] at start ⊢ <;> omega

#print axioms v1
#print axioms v2
#print axioms v3
#print axioms v4
#print axioms mixed_descent_sharp

end CollatzConjecture.ClockTwoMixedWalletSharp
