import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction
import Collatz.Community.Ledger.OriginalSharedTowerInputs
import Collatz.Community.Ledger.OriginalOrdinaryCutContact

/-! # A paid two-partner reduction inside the historical fourth residual

Both affordable paths meet shifted endpoints. A complete inverse
certificate excludes every affordable path to the literal upper endpoint
in the one-hundred-step search, and the live row-zero source excludes the
forward test. The parent's lower and upper arms stay strictly ordered
for independently chosen clocks throughout the original bit horizon.
-/
namespace CollatzConjecture.OriginalSharedTowerPaidWitness

open Function
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalFourthSharedTowerReduction (Contacts lowerStart upperStart)
open OriginalSharedTowerInputs (Physical)
open OriginalTwelveJointResidual (NoUpper)
open OriginalTwoDonorInterval (Affordable)
open OriginalRowZeroPrimitiveChains (RowLive)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private full_miss from Collatz.Community.Ledger.OriginalTwelveJointResidual
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def limit (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => (3*limit m k+1)/2

private theorem growth {y m j d : ℕ} (small : y ≤ m) (time : j ≤ d) : T^[j] y ≤ limit m d := by
  induction d generalizing j with
  | zero => simpa [show j=0 by omega,limit] using small
  | succ d ih =>
    have move (z : ℕ) : T z ≤ (3*z+1)/2 := by unfold shortcutStep;split <;> omega
    cases j with
    | zero =>
      have h:=ih (j:=0) (Nat.zero_le d)
      change y ≤ limit m d at h
      change y ≤ (3*limit m d+1)/2;omega
    | succ j =>
      rw [iterate_succ_apply']
      exact (move _).trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (ih (by omega))) 1))

private def excludes (m : ℕ) : ℕ → ℕ → Bool
  | 0,x => decide (m<x)
  | d+1,x => if x ≤ m then false else
      if x%3=0 ∨ limit m (d+1)<x then true else
      excludes m d (2*x) && (if x%3=2 then excludes m d ((2*x-1)/3) else true)

private theorem excludes_sound {m d x y j : ℕ} (ok : excludes m d x=true)
    (cheap : y ≤ m) (time : j ≤ d) : T^[j] y≠x := by
  intro hit
  induction d generalizing x j with
  | zero =>
    have zero : j=0 := by omega
    have high : m<x := of_decide_eq_true ok
    subst j;simpa using (show y≠x from by omega) (by simpa using hit)
  | succ d ih =>
    by_cases low : x ≤ m
    · simp [excludes,low] at ok
    have large : m<x := by omega
    by_cases mult : x%3=0
    · have start:=OriginalOrdinaryCutContact.ancestor_of_three (Nat.dvd_of_mod_eq_zero mult) hit
      have grow : x ≤ 2^j*x := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    by_cases far : limit m (d+1)<x
    · exact far.not_ge (hit ▸ growth cheap time)
    simp only [excludes,ite_eq_right low,ite_eq_right (not_or_intro mult far),Bool.and_eq_true] at ok
    cases j with
    | zero => change y=x at hit;omega
    | succ j =>
      let z:=T^[j] y
      have edge : T z=x := by simpa only [z,iterate_succ_apply'] using hit
      by_cases even : Even z
      · rw [shortcutStep,ite_eq_left even] at edge
        rw [Nat.even_iff] at even
        exact ih ok.1 (by omega) (show T^[j] y=2*x from by change z=2*x;omega)
      · rw [shortcutStep,ite_eq_right even] at edge
        rw [Nat.even_iff] at even
        have phase : x%3=2 := by omega
        rw [ite_eq_left phase] at ok
        exact ih ok.2 (by omega) (show T^[j] y=(2*x-1)/3 from by change z=(2*x-1)/3;omega)

abbrev parent : ℕ := 911917138595277410220800129770
abbrev unit : ℕ := 3468656795

private theorem clock : parent.log2+1=100 := by decide +kernel
private theorem power : 8192*parent+25=3^51*unit := by decide +kernel

theorem physical : Physical parent where
  large := by decide
  binary := by decide +kernel
  profile := by decide +kernel
  live := by decide +kernel
  lower_stays := by
    have tab : ∀ i : Fin 101,T^[i.val] parent ≤ parent := by decide +kernel
    intro i hi;rw [clock] at hi;exact tab ⟨i,by omega⟩

private theorem audit : excludes (parent/196609) 100 (upper parent)=true := by decide +kernel

theorem no_upper : NoUpper parent (parent.log2+1) := by
  intro y j _ price scope
  rw [clock] at scope
  exact excludes_sound audit ((Nat.le_div_iff_mul_le (by decide : 0<196609)).mpr
    (by simpa only [Nat.mul_comm] using price)) scope

theorem residual : Residual4 parent :=
  full_miss physical.large physical.profile physical.live (by decide +kernel) no_upper

/-- Both named partners fit the original price at a literal survivor.
Their lower and upper clocks are 63 and 67. -/
theorem paid : Contacts parent 51 unit ∧ 196609*lowerStart 51 unit ≤ parent ∧
    196609*upperStart 51 unit ≤ parent :=
  ⟨OriginalFourthSharedTowerReduction.paired physical.binary (by decide) power,
    OriginalFourthSharedTowerReduction.prices physical.binary (by decide) power⟩

theorem callback {A : ℕ→Prop} (inv : Invariant A) (below : TriplingAgreementBelowWith V A parent) :
    (A parent ↔ A 1) ∧ (A (upper parent) ↔ A 1) ∧ Q A parent :=
  OriginalFourthSharedTowerReduction.callback physical.binary (by decide) power physical.sparse inv below

#print axioms physical
#print axioms no_upper
#print axioms residual
#print axioms paid
#print axioms callback
end CollatzConjecture.OriginalSharedTowerPaidWitness
