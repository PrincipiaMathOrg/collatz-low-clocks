import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CollatzConjecture.PhaseSixDirectReplay

def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def oddFactor (x : ℕ) : ℕ :=
  if x % 2 = 0 then 1 else 3

def run : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => run k (step x)

/-- The base state and the normalized affine slope after a fixed number of steps. -/
def replay : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, slope => (x, slope)
  | k + 1, x, slope => replay k (step x) (oddFactor x * slope)

private theorem step_add_twice (x z : ℕ) :
    step (x + 2 * z) = step x + oddFactor x * z := by
  by_cases parity : x % 2 = 0
  · have lift : (x + 2 * z) % 2 = 0 := by omega
    simp [step, oddFactor, parity, lift]
    omega
  · have lift : (x + 2 * z) % 2 ≠ 0 := by omega
    simp [step, oddFactor, parity]
    omega

theorem replay_lift (k x slope t : ℕ) :
    run k (x + 2^k * (slope * t)) =
      (replay k x slope).1 + (replay k x slope).2 * t := by
  induction k generalizing x slope with
  | zero => simp [run, replay]
  | succ k ih =>
    rw [show x + 2^(k+1) * (slope*t) = x + 2 * (2^k * (slope*t)) by ring,
      run, step_add_twice, replay]
    rw [show oddFactor x * (2^k * (slope * t)) =
      2^k * ((oddFactor x * slope) * t) by ring]
    exact ih _ _

theorem contact_from_replay {k j x y leftSlope rightSlope : ℕ}
    (matchPair : replay k x leftSlope = replay j y rightSlope) (t : ℕ) :
    run k (x + 2^k * (leftSlope * t)) = run j (y + 2^j * (rightSlope * t)) := by
  rw [replay_lift, replay_lift, matchPair]

def mersenneTest (k w : ℕ) : Prop :=
  replay k (243*w-1) 243 = replay k (w-1) 1

def terminalTest (r z : ℕ) : Prop :=
  let v := 2^r * (2^17 + z)
  replay (r+21) (16*v-17) 1 = replay (r+17) (27*v-17) 27

theorem phase_zero_clock17 :
    mersenneTest 17 22071 ∧ terminalTest 5 67263 := by
  unfold mersenneTest terminalTest
  decide +kernel

theorem phase_zero_odd_residue_clock19 :
    mersenneTest 19 156157 ∧ terminalTest 5 74453 := by
  unfold mersenneTest terminalTest
  decide +kernel

theorem phase_390_clock23 :
    mersenneTest 23 1382615 ∧ terminalTest 0 15997 := by
  unfold mersenneTest terminalTest
  decide +kernel

theorem phase_zero_clock17_addresses :
    ((3:ℕ)^797 * 40781) % 2^17 = 22071 ∧
      ((3:ℕ)^507 * 40781) % 2^17 = 67263 := by decide +kernel

theorem phase_zero_clock19_addresses :
    ((3:ℕ)^797 * 423983) % 2^19 = 156157 ∧
      ((3:ℕ)^507 * 423983) % 2^17 = 74453 := by decide +kernel

#print axioms replay_lift
#print axioms contact_from_replay
#print axioms phase_zero_clock17
#print axioms phase_zero_odd_residue_clock19
#print axioms phase_390_clock23
#print axioms phase_zero_clock17_addresses
#print axioms phase_zero_clock19_addresses

end CollatzConjecture.PhaseSixDirectReplay
