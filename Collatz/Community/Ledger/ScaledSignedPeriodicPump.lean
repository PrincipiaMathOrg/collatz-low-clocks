import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.ScaledSignedPeriodicPump
open Function

/-- Signed shortcut on numerators over a fixed odd denominator. -/
def step (denominator x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3*x+denominator)/2

def slope (denominator : ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n+1, x => (if x%2=0 then 1 else 3)*slope denominator n (step denominator x)

private theorem stepShift (d x z : ℤ) :
    step d (x+2*z) = step d x + (if x%2=0 then 1 else 3)*z := by
  have same : (x+2*z)%2=x%2 := by omega
  by_cases even : x%2=0 <;> simp [step,same,even] <;> omega

theorem shift (d : ℤ) (n : ℕ) (x z : ℤ) :
    (step d)^[n] (x+2^n*z) = (step d)^[n] x + slope d n x*z := by
  induction n generalizing x z with
  | zero => simp [slope]
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ,
      show x+2^n*2*z=x+2*(2^n*z) by ring, stepShift,
      show (if x%2=0 then (1:ℤ) else 3)*(2^n*z) =
        2^n*((if x%2=0 then (1:ℤ) else 3)*z) by ring,
      ih, slope, iterate_succ_apply]
    ring

/-- A signed cycle can repeat on a whole dyadic affine ray. -/
theorem pump (d x z : ℤ) (clock r : ℕ) (cycle : (step d)^[clock] x=x) :
    (step d)^[clock*r] (x+(2^clock)^r*z) = x+(slope d clock x)^r*z := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, iterate_add_apply,
      show (2^clock)^(r+1)*z=2^clock*((2^clock)^r*z) by rw [pow_succ]; ring,
      shift, cycle,
      show slope d clock x*((2^clock)^r*z)=(2^clock)^r*(slope d clock x*z) by ring,
      ih, pow_succ, mul_assoc]

/-- Insert copies of a signed cycle after a prefix by trading its two
power factors in the affine displacement. The suffix is arbitrary. -/
theorem pumpAfterPrefix (d x z : ℤ) (preClock clock suffix r : ℕ)
    (cycle : (step d)^[clock] ((step d)^[preClock] x) = (step d)^[preClock] x) :
    (step d)^[suffix+clock*r+preClock] (x+2^preClock*(2^clock)^r*z) =
      (step d)^[suffix+preClock]
        (x+2^preClock*(slope d clock ((step d)^[preClock] x))^r*z) := by
  conv_lhs =>
    rw [show suffix+clock*r+preClock=suffix+(clock*r+preClock) by omega, iterate_add_apply]
  conv_rhs => rw [iterate_add_apply]
  apply congrArg ((step d)^[suffix])
  rw [iterate_add_apply,
    show 2^preClock*(2^clock)^r*z=2^preClock*((2^clock)^r*z) by ring,
    shift, show slope d preClock x*((2^clock)^r*z)=(2^clock)^r*(slope d preClock x*z) by ring,
    pump d ((step d)^[preClock] x) (slope d preClock x*z) clock r cycle,
    show 2^preClock*(slope d clock ((step d)^[preClock] x))^r*z =
      2^preClock*((slope d clock ((step d)^[preClock] x))^r*z) by ring, shift] <;> ring

private theorem stepEven (d z : ℤ) : step d (2*z)=z := by
  have phase : (2*z)%2=0 := by omega
  rw [step, if_pos phase]
  omega

private theorem stepOdd (d z : ℤ) : step (2*d+1) (2*z+1)=3*z+d+2 := by
  have phase : ¬ (2*z+1)%2=0 := by omega
  rw [step, if_neg phase]
  omega

theorem physicalStep (d x : ℕ) :
    step (2*(d:ℤ)+1) ((2*(d:ℤ)+1)*(x:ℤ)) =
      (2*(d:ℤ)+1)*(shortcutStep x : ℤ) := by
  let q := x/2
  rcases Nat.mod_two_eq_zero_or_one x with even | odd
  · have repr : x=2*q := by dsimp [q]; omega
    have parity : Even (2*q) := ⟨q, by omega⟩
    rw [repr, shortcutStep, if_pos parity, show 2*q/2=q by omega]
    push_cast
    rw [show (2*(d:ℤ)+1)*(2*(q:ℤ))=2*((2*(d:ℤ)+1)*(q:ℤ)) by ring, stepEven]
  · have repr : x=2*q+1 := by dsimp [q]; omega
    have parity : ¬ Even (2*q+1) := by rw [Nat.even_iff]; omega
    rw [repr, shortcutStep, if_neg parity, show (3*(2*q+1)+1)/2=3*q+2 by omega]
    push_cast
    rw [show (2*(d:ℤ)+1)*(2*(q:ℤ)+1) =
        2*((2*(d:ℤ)+1)*(q:ℤ)+(d:ℤ))+1 by ring, stepOdd]
    ring

theorem physicalIterate (d n x : ℕ) :
    (step (2*(d:ℤ)+1))^[n] ((2*(d:ℤ)+1)*(x:ℤ)) =
      (2*(d:ℤ)+1)*((shortcutStep^[n] x : ℕ):ℤ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, physicalStep, ih, iterate_succ_apply]

/-- Transfer a repeated signed cycle, including its prefix and suffix, to a
natural shortcut contact once the affine input and output are identified. -/
theorem contact (d preClock clock suffix r start target : ℕ) (x z : ℤ)
    (cycle : (step (2*(d:ℤ)+1))^[clock] x = x)
    (input : (2*(d:ℤ)+1)*((shortcutStep^[preClock] start : ℕ):ℤ) =
      x + (2^clock)^r*z)
    (output : (step (2*(d:ℤ)+1))^[suffix]
      (x+(slope (2*(d:ℤ)+1) clock x)^r*z) = (2*(d:ℤ)+1)*(target:ℤ)) :
    shortcutStep^[suffix+clock*r+preClock] start = target := by
  let den : ℤ := 2*(d:ℤ)+1
  have scaled : den*((shortcutStep^[suffix+clock*r+preClock] start : ℕ):ℤ) =
      den*(target:ℤ) := by
    calc
      _ = (step den)^[suffix+clock*r]
          (den*((shortcutStep^[preClock] start : ℕ):ℤ)) := by
        dsimp [den]
        rw [physicalIterate, iterate_add_apply]
      _ = (step den)^[suffix]
          (x+(slope den clock x)^r*z) := by
        rw [show den*((shortcutStep^[preClock] start : ℕ):ℤ) =
          x+(2^clock)^r*z from input, iterate_add_apply, pump den x z clock r cycle]
      _ = _ := output
  have nz : den ≠ 0 := by dsimp [den]; positivity
  exact_mod_cast (mul_left_cancel₀ nz scaled)

/-- A contact certificate can be checked at the unpumped signed seeds.
The remaining inputs identify the two physical dyadic displacements. -/
theorem seedContact (d preClock clock suffix referenceClock r start target : ℕ)
    (x z seed reference u v : ℤ)
    (cycle : (step (2*(d:ℤ)+1))^[clock] ((step (2*(d:ℤ)+1))^[preClock] x) =
      (step (2*(d:ℤ)+1))^[preClock] x)
    (input : (2*(d:ℤ)+1)*(start:ℤ) = x+2^preClock*(2^clock)^r*z)
    (unpumped : x+2^preClock*(slope (2*(d:ℤ)+1) clock ((step (2*(d:ℤ)+1))^[preClock] x))^r*z =
      seed+2^(suffix+preClock)*u)
    (referenceInput : (2*(d:ℤ)+1)*(target:ℤ) = reference+2^referenceClock*v)
    (base : (step (2*(d:ℤ)+1))^[suffix+preClock] seed =
      (step (2*(d:ℤ)+1))^[referenceClock] reference)
    (gain : slope (2*(d:ℤ)+1) (suffix+preClock) seed*u =
      slope (2*(d:ℤ)+1) referenceClock reference*v) :
    shortcutStep^[suffix+clock*r+preClock] start = shortcutStep^[referenceClock] target := by
  let den : ℤ := 2*(d:ℤ)+1
  have scaled : (step den)^[suffix+clock*r+preClock] (den*(start:ℤ)) =
      (step den)^[referenceClock] (den*(target:ℤ)) := by
    change (step den)^[suffix+clock*r+preClock] (den*(start:ℤ)) =
      (step den)^[referenceClock] (den*(target:ℤ))
    rw [show den*(start:ℤ)=x+2^preClock*(2^clock)^r*z from input,
      pumpAfterPrefix den x z preClock clock suffix r cycle, unpumped, referenceInput,
      shift, shift, base, gain]
  dsimp [den] at scaled
  rw [physicalIterate, physicalIterate] at scaled
  have nz : (2*(d:ℤ)+1) ≠ 0 := by positivity
  exact_mod_cast (mul_left_cancel₀ nz scaled)

/-- The two nontrivial integer phases of the three-step negative cycle. -/
theorem cycleThree :
    (step 1)^[3] (-10) = -10 ∧ slope 1 3 (-10) = 9 ∧
    (step 1)^[3] (-7) = -7 ∧ slope 1 3 (-7) = 9 := by
  decide +kernel

/-- The rational center used by coarse grade 229, in scaled numerators. -/
theorem cycleEleven :
    (step 24623433)^[11] (-1268195373) = -1268195373 ∧
      slope 24623433 11 (-1268195373) = 2187 ∧
    (step 24623433)^[11] (-1746492273) = -1746492273 ∧
      slope 24623433 11 (-1746492273) = 2187 := by
  decide +kernel

#print axioms shift
#print axioms pump
#print axioms pumpAfterPrefix
#print axioms physicalIterate
#print axioms contact
#print axioms seedContact
#print axioms cycleThree
#print axioms cycleEleven
end CollatzConjecture.ScaledSignedPeriodicPump
