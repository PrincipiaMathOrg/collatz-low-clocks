import Collatz.Community.Ledger.OriginalRepeatingMeetingChart
import Collatz.Community.Ledger.OriginalMeetingClockDichotomy

/-! # Exact clocks on the repeatable original-pair cylinder

The lower and upper ordinary values have opposite parity at clock 300.
The physical clock dichotomy therefore makes (301,301) the unique
minimum-sum pair on sufficiently large parents. The signed fixed
center has least period 312, with its upper and raw centers first
entering that cycle at clocks 301 and 303.
-/
namespace CollatzConjecture.OriginalRepeatingMeetingExact

open Function
open OriginalRepeatingMeetingChart (clock period odds seed intercept Phase meeting)
open OriginalSinglePairReduction (upper)
open private line from Collatz.Community.Ledger.OriginalRepeatingMeetingChart
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600

private theorem bit (i x t : ℕ) :
    T^[i] (x+2^(i+1)*t) ≡ T^[i] x [MOD 2] := by
  rw [pow_succ,Nat.mul_assoc,shortcutIterate_add_pow,
    show shortcutSlope i x*(2*t)=2*(shortcutSlope i x*t) by ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

theorem apart {P : ℕ} (phase : Phase P) : T^[300] P≠T^[300] (upper P) := by
  let t:=P/2^clock
  have form : P=seed+2^clock*t := line (by decide +kernel) phase
  have high : upper P=upper seed+2^clock*(9*t) := by
    unfold upper;rw [form,Nat.mul_add,show 9*(2^clock*t)=2^clock*(9*t) by ring]
    have positive : 0<9*seed := by decide +kernel
    omega
  intro eqn
  rw [high,form] at eqn
  have clash := (bit 300 seed t).symm.trans
    ((congrArg (·%2) eqn).trans (show (T^[300] (upper seed+2^clock*(9*t)))%2=(T^[300] (upper seed))%2
      from bit 300 (upper seed) (9*t)))
  exact (by decide +kernel : ¬(T^[300] seed ≡ T^[300] (upper seed) [MOD 2])) clash

/-- The stated sum bounds both independent clocks. It allows either
clock to exceed 301 before invoking physical synchronization. -/
theorem optimal {P i j : ℕ} (phase : Phase P) (large : 2*3^(2*clock)<P)
    (total : i+j ≤ 2*clock) : T^[i] P=T^[j] (upper P) ↔ i=clock ∧ j=clock := by
  refine ⟨?_,?_⟩
  · intro hit
    have limit : max i j ≤ 2*clock := by omega
    have big : 2*3^(max i j)<P := (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide : 0<3) limit)).trans_lt large
    obtain ⟨rfl,_,_⟩:=OriginalMeetingClockDichotomy.short_meeting big hit
    have later : 300 < i := by
      by_contra! short
      have follow:=congrArg (T^[300-i]) hit
      rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel short] at follow
      exact apart phase follow
    exact ⟨by dsimp only [clock] at *;omega,by dsimp only [clock] at *;omega⟩
  · rintro ⟨rfl,rfl⟩
    exact meeting phase

abbrev den : ℕ := 3^odds-2^period
abbrev raw : ℕ := 4*intercept+den
abbrev high : ℕ := 9*intercept+den

/-- Numerator magnitude of the ordinary image of −x/den. -/
def mag (x : ℕ) := if x%2=0 then x/2 else (3*x-den)/2

private def all (p : ℕ→Bool) : ℕ→ℕ→Bool
  | 0,_ => true
  | k+1,x => p x && all p k (mag x)

private theorem all_sound {p k x} (h : all p k x=true) {j : ℕ} (sm : j<k) : p (mag^[j] x)=true := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp h
    cases j with
    | zero => exact head
    | succ j => rw [iterate_succ_apply];exact ih tail (by omega)

def oddCount : ℕ→ℕ→ℕ
  | 0,_ => 0
  | k+1,x => x%2+oddCount k (mag x)

/-- The signed center is in lowest terms. All subtraction gates in
the transient and the full cycle use genuine signed shortcut steps. -/
private theorem audit : den.Coprime intercept ∧ Odd den ∧ oddCount period intercept=odds ∧
    IsPeriodicPt mag period intercept ∧ mag^[clock] high=mag^[clock] intercept ∧
    mag^[clock+2] raw=mag^[clock] intercept ∧
    all (fun n=>decide (den ≤ n)) period intercept=true ∧
    all (fun n=>decide (den ≤ n)) (clock+period+3) raw=true := by
  decide +kernel

theorem cycle : den.Coprime intercept ∧ Odd den ∧ oddCount period intercept=odds ∧
    IsPeriodicPt mag period intercept ∧ mag^[clock] high=mag^[clock] intercept ∧
    mag^[clock+2] raw=mag^[clock] intercept :=
  ⟨audit.1,audit.2.1,audit.2.2.1,audit.2.2.2.1,audit.2.2.2.2.1,audit.2.2.2.2.2.1⟩

theorem lower_valid (i : ℕ) : den ≤ mag^[i] intercept := by
  rw [←cycle.2.2.2.1.iterate_mod_apply i]
  exact of_decide_eq_true (all_sound audit.2.2.2.2.2.2.1 (Nat.mod_lt i (by decide : 0<period)))

theorem raw_valid (i : ℕ) : den ≤ mag^[i] raw := by
  by_cases early : i<clock+2
  · exact of_decide_eq_true (all_sound audit.2.2.2.2.2.2.2 (by omega : i<clock+period+3))
  · have split : i=(i-(clock+2))+(clock+2) := (Nat.sub_add_cancel (by omega)).symm
    rw [split,iterate_add_apply,cycle.2.2.2.2.2,←iterate_add_apply]
    exact lower_valid _

theorem least_period {i : ℕ} (pos : 0 < i) (short : i<period) : mag^[i] intercept≠intercept := by
  have table : all (fun n=>decide (n≠intercept)) (period-1) (mag intercept)=true := by decide +kernel
  cases i with
  | zero => omega
  | succ i =>
    rw [iterate_succ_apply]
    exact of_decide_eq_true (all_sound table (by omega : i<period-1))

private theorem early {x k : ℕ}
    (table : all (fun n=>decide (n≠mag^[k] x)) period intercept=true)
    (i j : ℕ) (before : i ≤ k) : mag^[i] x≠mag^[j] intercept := by
  intro hit
  have landed:=congrArg (mag^[k-i]) hit
  rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel before] at landed
  have modulus:=audit.2.2.2.1.iterate_mod_apply (k-i+j)
  exact (of_decide_eq_true (all_sound table (Nat.mod_lt (k-i+j) (by decide : 0<period)))) (modulus.trans landed.symm)

theorem first_upper {i : ℕ} (before : i<clock) (j : ℕ) : mag^[i] high≠mag^[j] intercept :=
  early (k:=300) (by decide +kernel) i j (by dsimp only [clock] at before;omega)

theorem first_raw {i : ℕ} (before : i<clock+2) (j : ℕ) : mag^[i] raw≠mag^[j] intercept :=
  early (k:=302) (by decide +kernel) i j (by dsimp only [clock] at before;omega)

#print axioms optimal
#print axioms least_period
#print axioms first_upper
#print axioms first_raw
end CollatzConjecture.OriginalRepeatingMeetingExact
