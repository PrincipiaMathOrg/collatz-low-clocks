import Collatz.Community.Ledger.OriginalSharedTowerInputs
import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction

/-! # Survival of the donor that enters the fourth upper iterate

Once the common ternary height is at least 31, the initial odd run
pays for all seventeen remaining steps before contact. The parent's
surviving row-zero source then supplies the donor's full bit horizon.
-/
namespace CollatzConjecture.OriginalSharedTowerDonorSurvival

open Function
open OriginalSharedTowerInputs (Physical)
open OriginalFourthSharedTowerReduction (upperStart)
open OriginalRowZeroInheritedCallback (rowSource)
open TriplingOneFamilySparseRequests (drops)
local notation "T" => shortcutStep
set_option Elab.async false

/-- The ordinary path of a donor with an initial odd run stays above its
start through any suffix whose worst possible halvings fit the run's gain. -/
theorem funded_run {y g d : ℕ} (oddRun : 2^g∣y+1) (gain : 2^(g+d)≤3^g) :
    ∀ i≤g+d,y≤T^[i] y := by
  intro i time
  by_cases early : i≤g
  · exact le_shortcutIterate_of_allOdd (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 early).trans oddRun))
  let z:=T^[g] y
  let k:=i-g
  have kmax : k≤d := by dsimp only [k];omega
  have high:=Nat.mul_le_mul_right (y+1) gain
  rw [pow_add,Nat.mul_assoc,←shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one oddRun)] at high
  have top : 2^d*(y+1)≤z+1 := Nat.le_of_mul_le_mul_left high (by positivity)
  have pos : 0<(2:ℕ)^d := by positivity
  have budget : 2^d*y≤z := by rw [Nat.mul_add,Nat.mul_one] at top;omega
  have halving : z≤2^k*T^[k] z :=
    (Nat.le_mul_of_pos_left z (shortcutSlope_pos k z)).trans (shortcutSlope_mul_le_shortcutIterate k z)
  have enough:=budget.trans (halving.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) kmax)))
  rw [show i=k+g by dsimp only [k];omega,iterate_add_apply]
  exact Nat.le_of_mul_le_mul_left enough pos

private theorem seventeen (g : ℕ) (tall : 30≤g) : 2^(g+17)≤3^g := by
  induction g, tall using Nat.le_induction with
  | base => decide +kernel
  | succ g _ ih =>
    calc 2^(g+1+17) = 2^(g+17)*2 := by rw [show g+1+17=(g+17)+1 by omega,pow_succ]
         _ ≤ 3^g*3 := Nat.mul_le_mul ih (by decide)
         _ = _ := (pow_succ ..).symm

theorem of_row_source {B a u : ℕ} (binary : B%128=106)
    (live : drops (rowSource B) (rowSource B).size (rowSource B)=false)
    (height : 31≤a) (mass : 8192*B+25=3^a*u) :
    drops (upperStart a u) (upperStart a u).size (upperStart a u)=false := by
  have up : 0<u := by by_contra! hu;rw [show u=0 by omega,Nat.mul_zero] at mass;omega
  have pos : 0<2^(a-1)*u := by positivity
  have run : 2^(a-1)∣upperStart a u+1 := by
    change 2^(a-1)∣(2^(a-1)*u-1)+1
    rw [Nat.sub_add_cancel pos];exact dvd_mul_right .. 
  have paths:=OriginalFourthSharedTowerReduction.paired binary (by omega : 8≤a) mass
  have arrival : T^[a-1+17] (upperStart a u)=T^[6] (rowSource B) := by
    rw [show 6=4+2 by decide,iterate_add_apply T 4 2,OriginalRowZeroInheritedCallback.source_upper]
    exact paths.upper_hit
  have home : 106≤B := binary ▸ Nat.mod_le B 128
  have small := (OriginalFourthSharedTowerReduction.small binary (by omega : 21≤a) mass).2
  have earlier : upperStart a u<rowSource B := by unfold rowSource;omega
  have length:=Nat.size_le_size earlier.le
  exact OriginalRowZeroInheritedCallback.inherited earlier live arrival
    (funded_run run (seventeen _ (by omega))) (by omega)

theorem physical {B a u : ℕ} (p : Physical B) (height : 31≤a) (mass : 8192*B+25=3^a*u) :
    drops (upperStart a u) (upperStart a u).size (upperStart a u)=false :=
  of_row_source p.binary p.live height mass

#print axioms funded_run
#print axioms of_row_source
end CollatzConjecture.OriginalSharedTowerDonorSurvival
