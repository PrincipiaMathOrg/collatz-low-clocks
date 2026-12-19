import Collatz.Community.Ledger.PureLaterRankTransfer

namespace CollatzConjecture.PureSuccessorExactClock
open Function MixedLateSquare SuccessorExactEvenGate ExactPureFirstHit

set_option exponentiation.threshold 430000
set_option maxRecDepth 190000
set_option maxHeartbeats 24000000

/-- Evaluate full packets and then at most seven remaining shortcut steps. -/
private def packets (clock x : ℕ) : ℕ :=
  shortcutStep^[clock % 8] (PurePackedSteps.steps (clock / 8) x)

private theorem packets_eq (clock x : ℕ) : packets clock x = shortcutStep^[clock] x := by
  simp only [packets, PurePackedSteps.steps_eq]
  rw [← iterate_add_apply, Nat.mod_add_div]

/-- Two probes of the short dyadic residue, followed by an exact affine lift. -/
def endpoint (clock x : ℕ) : ℕ :=
  let d := 2^clock
  let y := x % d
  let base := packets clock y
  base + (packets clock (y+d)-base)*(x/d)

theorem endpoint_eq (clock x : ℕ) : endpoint clock x = shortcutStep^[clock] x := by
  let d := (2:ℕ)^clock
  let y := x % d
  have split : y+d*(x/d)=x := Nat.mod_add_div x d
  have shift (q : ℕ) :
      packets clock (y+d*q)=packets clock y+shortcutSlope clock y*q := by
    simpa only [packets_eq] using (shortcutIterate_add_pow clock y q)
  have one : packets clock (y+d)=packets clock y+shortcutSlope clock y := by
    simpa only [Nat.mul_one] using shift 1
  change packets clock y+(packets clock (y+d)-packets clock y)*(x/d)=_
  rw [one, Nat.add_sub_cancel_left, ← shift, split, packets_eq]

def Receipt (t deadline : ℕ) : Prop :=
  ∃ i ≤ deadline, rate * ExactEvenGatePrice.last
    (shortcutStep^[i] (PureExitSandwich.U (grade t))) < ThreeHeightSixRank.W (source t)

def checkWithin (t deadline clock : ℕ) : Bool :=
  let x := endpoint clock (PureExitSandwich.U (grade t))
  decide (clock ≤ deadline ∧ 0 < x ∧ x ≤ limit rate (4617 * source t))

theorem certifyWithin (t deadline clock : ℕ) (checked : checkWithin t deadline clock = true) :
    Receipt t deadline := by
  unfold checkWithin at checked
  obtain ⟨onTime, pos, fee⟩ := of_decide_eq_true checked
  rw [endpoint_eq] at pos fee
  exact ⟨clock, onTime, (successor_iff (t := t) pos).mpr fee⟩

def check (t clock : ℕ) : Bool := checkWithin t (exponent t / 18) clock

theorem of_check (t clock : ℕ) (checked : check t clock = true) :
    PureSuccessorUpper4096.Paid t :=
  certifyWithin t (exponent t / 18) clock checked

theorem grade3662 : PureSuccessorUpper4096.Paid 3662 :=
  of_check 3662 13175 (by decide +kernel)

theorem grade4095 : PureSuccessorUpper4096.Paid 4095 :=
  of_check 4095 13464 (by decide +kernel)

theorem grade6144_twentieth : Receipt 6144 (exponent 6144 / 20) :=
  certifyWithin 6144 (exponent 6144 / 20) 19196 (by decide +kernel)

#print axioms endpoint_eq
#print axioms certifyWithin
#print axioms of_check
#print axioms grade3662
#print axioms grade4095
#print axioms grade6144_twentieth
end CollatzConjecture.PureSuccessorExactClock
