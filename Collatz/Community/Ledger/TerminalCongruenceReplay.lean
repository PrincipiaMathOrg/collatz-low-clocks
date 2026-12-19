import Mathlib

namespace TerminalCongruenceReplay

variable {m : ℕ}

/-- Affine replay map over `ZMod m`. -/
def affine (a b c : ZMod m) : ZMod m := a * c + b

/-- Affine replay preserves congruence (equality in `ZMod m`). -/
theorem affine_congr {a b c c' : ZMod m} (h : c = c') :
    affine a b c = affine a b c' := by
  rw [h]

/-- Terminal congruence iff: with unit slope, affine replay outputs
agree iff the inputs agree. This is the tie characterization: a replay
tie at the terminal congruence means the same input class. -/
theorem affine_eq_iff {a b c c' : ZMod m} (ha : IsUnit a) :
    affine a b c = affine a b c' ↔ c = c' := by
  unfold affine
  constructor
  · intro h
    have h2 : a * c = a * c' := by
      have := congrArg (· - b) h
      simpa using this
    exact ha.mul_left_cancel h2
  · intro h
    rw [h]

/-- Iterate formula for affine replay. -/
theorem affine_iterate (a b c : ZMod m) (n : ℕ) :
    (affine a b)^[n] c
      = a ^ n * c + b * ∑ i ∈ Finset.range n, a ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold affine
    have hsum : ∑ i ∈ Finset.range (n + 1), a ^ i
        = 1 + a * ∑ i ∈ Finset.range n, a ^ i := by
      rw [Finset.sum_range_succ']
      have hshift : (∑ i ∈ Finset.range n, a ^ (i + 1))
          = a * ∑ i ∈ Finset.range n, a ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      rw [hshift]
      simp
      ring
    rw [hsum, pow_succ']
    ring

/-- Replay tie characterization: with unit slope, `n`-fold affine
replay ties iff the inputs are the same class, for every `n`. -/
theorem replay_tie_iff {a b c c' : ZMod m} (ha : IsUnit a) (n : ℕ) :
    (affine a b)^[n] c = (affine a b)^[n] c' ↔ c = c' := by
  rw [affine_iterate, affine_iterate]
  constructor
  · intro h
    have h2 : a ^ n * c = a ^ n * c' := by
      have := congrArg (· - b * ∑ i ∈ Finset.range n, a ^ i) h
      simpa using this
    exact (ha.pow n).mul_left_cancel h2
  · intro h
    rw [h]

end TerminalCongruenceReplay
