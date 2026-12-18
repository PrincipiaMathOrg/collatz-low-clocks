import Collatz.Community.Ledger.PureDyadicRelayVerifier

namespace CollatzConjecture.PureDyadicRelayPacked
open Function TriplingNineStackedThree PurePackedSteps

set_option maxRecDepth 160000
set_option maxHeartbeats 12000000

private theorem slopeShift (r x q : ℕ) :
    shortcutSlope r (x+2^r*q)=shortcutSlope r x := by
  have step := shortcutIterate_add_pow r (x+2^r*q) 1
  rw [show x+2^r*q+2^r*1=x+2^r*(q+1) by ring,
    shortcutIterate_add_pow r x (q+1),shortcutIterate_add_pow r x q,
    Nat.mul_add, Nat.mul_one, Nat.mul_one, ←Nat.add_assoc] at step
  exact (Nat.add_left_cancel step).symm

private theorem slopeAdd (m n x : ℕ) :
    shortcutSlope (m+n) x=shortcutSlope m (shortcutStep^[n] x)*shortcutSlope n x := by
  have main := shortcutIterate_add_pow (m+n) x 1
  rw [Nat.mul_one,Nat.mul_one] at main
  have lift : shortcutStep^[m+n] (x+2^(m+n)) =
      shortcutStep^[m+n] x + shortcutSlope m (shortcutStep^[n] x)*shortcutSlope n x := by
    calc
      _ = shortcutStep^[m] (shortcutStep^[n] (x+2^n*2^m)) := by
        rw [pow_add,Nat.mul_comm (2^m) (2^n),iterate_add_apply]
      _ = shortcutStep^[m] (shortcutStep^[n] x+2^m*shortcutSlope n x) := by
        rw [shortcutIterate_add_pow,Nat.mul_comm (shortcutSlope n x) (2^m)]
      _ = _ := by rw [shortcutIterate_add_pow,iterate_add_apply]
  exact Nat.add_left_cancel (main.symm.trans lift)

private def smallRun (r x : ℕ) : ℕ := shortcutStep^[r%8] (steps (r/8) x)

private theorem smallRun_eq (r x : ℕ) : smallRun r x=shortcutStep^[r] x := by
  unfold smallRun
  rw [steps_eq,←iterate_add_apply,Nat.mod_add_div]

/-- Recover the step value and its affine slope from the same bounded residue. -/
private def block (r x : ℕ) : ℕ×ℕ :=
  let d := 2^r
  let y := x%d
  let value := smallRun r y
  let slope := smallRun r (y+d)-value
  (value+slope*(x/d),slope)

private theorem block_eq (r x : ℕ) :
    block r x=(shortcutStep^[r] x,shortcutSlope r x) := by
  let d : ℕ := 2^r
  let y := x%d
  let q := x/d
  have split : y+d*q=x := Nat.mod_add_div x d
  have jump : shortcutStep^[r] (y+d)-shortcutStep^[r] y=shortcutSlope r y := by
    have step := shortcutIterate_add_pow r y 1
    rw [Nat.mul_one,Nat.mul_one] at step
    change shortcutStep^[r] (y+d)=_ at step
    rw [step]
    omega
  change (smallRun r y+(smallRun r (y+d)-smallRun r y)*q,
    smallRun r (y+d)-smallRun r y)=_
  simp only [smallRun_eq,jump]
  rw [←split, shortcutIterate_add_pow, slopeShift]

private def many : ℕ → ℕ → ℕ×ℕ
  | 0, x => (x,1)
  | n+1, x =>
      let w := block 128 x
      let tail := many n w.1
      (tail.1,tail.2*w.2)

private theorem many_eq (n x : ℕ) :
    many n x=(shortcutStep^[128*n] x,shortcutSlope (128*n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [many,block_eq]
    dsimp only
    rw [ih]
    dsimp only
    have clock : 128*(n+1)=128*n+128 := by omega
    simp only [Nat.succ_eq_add_one,clock,iterate_add_apply,slopeAdd]

def evaluate (r x : ℕ) : ℕ×ℕ :=
  let w := many (r/128) x
  let tail := block (r%128) w.1
  (tail.1,tail.2*w.2)

theorem evaluate_eq (r x : ℕ) :
    evaluate r x=(shortcutStep^[r] x,shortcutSlope r x) := by
  unfold evaluate
  rw [many_eq]
  dsimp only
  rw [block_eq]
  dsimp only
  rw [←iterate_add_apply,←slopeAdd,Nat.mod_add_div]

theorem evidenceOfCheck {s t l u : ℕ}
    (lo : let a := evaluate l (PureDyadicRelayVerifier.low s)
          let b := evaluate l (PureDyadicRelayVerifier.low t)
          a.1=b.1 ∧ a.2*3^(808+66*s)=b.2*3^(808+66*t))
    (hi : let a := evaluate u (PureDyadicRelayVerifier.high s)
          let b := evaluate u (PureDyadicRelayVerifier.high t)
          a.1=b.1 ∧ a.2*3^(517+42*s)=b.2*3^(517+42*t)) :
    PureDyadicRelayVerifier.Evidence s t l u := by
  dsimp only at lo hi
  simp only [evaluate_eq] at lo hi
  exact ⟨lo,hi⟩

#print axioms evaluate_eq
#print axioms evidenceOfCheck
end CollatzConjecture.PureDyadicRelayPacked
