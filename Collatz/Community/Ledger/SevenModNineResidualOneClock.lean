import Collatz.Community.Ledger.SevenModNineVariableClock
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.ShortcutForkFirstContact
import Mathlib.Tactic

namespace CollatzConjecture

/-! ### Phase-1 residual clock on the residue-one half of the shell

The landed `SevenModNineVariableClock.smaller_visitor_at_variable_clock` treats the
shell `9^L*u = 1+2^r*w` under `3^(r-2)*w % 4 = 3`.  This file treats the other odd
residue, `3^(r-2)*w % 4 = 1`, where the exit is the pair `(s, 9*s+2)` with
`4*s+1 = 3^(r-2)*w`, and adds the `-7` ride that matches the `-5` ride lap for lap. -/

namespace SevenModNineResidualOneClock

open Function

/-- One even shortcut step, in iterate form, from the public `shortcutFork_halvings`.
    No definition is unfolded. -/
private theorem stepE (x y : ℕ) (h : x = 2*y) : shortcutStep^[1] x = y := by
  have h1 := shortcutFork_halvings 1 y
  rw [pow_one] at h1
  rw [h]; exact h1

/-- One odd shortcut step, in iterate form, from the public `adaptive_odd_shift`. -/
private theorem stepO (x y : ℕ) (h : 3*x+1 = 2*y) : shortcutStep^[1] x = y := by
  have h1 := adaptive_odd_shift 1 ((x+1)/2) (by omega)
  rw [pow_one, pow_one] at h1
  rw [show 2*((x+1)/2)-1 = x by omega, show 3*((x+1)/2)-1 = y by omega] at h1
  exact h1

/-- Concatenate two shortcut segments. -/
private theorem comp {h k x y z : ℕ} (a : shortcutStep^[h] x = y)
    (b : shortcutStep^[k] y = z) : shortcutStep^[h+k] x = z := by
  rw [Nat.add_comm, Function.iterate_add_apply, a, b]

/-! #### The minus seven ride -/

/-- One lap of the `-7` ride: `8*c-7 -> 12*c-10 -> 6*c-5 -> 9*c-7`, with the three
    parities forced by `0 < c` alone. -/
private theorem rideSeven (c : ℕ) (hc : 0 < c) :
    shortcutStep^[3] (8*c-7) = 9*c-7 := by
  have s1 : shortcutStep^[1] (8*c-7) = 12*c-10 := stepO _ _ (by omega)
  have s2 : shortcutStep^[1] (12*c-10) = 6*c-5 := stepE _ _ (by omega)
  have s3 : shortcutStep^[1] (6*c-5) = 9*c-7 := stepO _ _ (by omega)
  rw [Function.iterate_one] at s1 s2 s3
  show shortcutStep (shortcutStep (shortcutStep (8*c-7))) = 9*c-7
  rw [s1, s2, s3]

private theorem rideSevenPow :
    ∀ (j c : ℕ), 0 < c → shortcutStep^[3*j] (8^j*c-7) = 9^j*c-7 := by
  intro j
  induction j with
  | zero => intro c _; simp
  | succ j ih =>
    intro c hc
    have hp : 0 < 8^j*c := by positivity
    have h1 := rideSeven (8^j*c) hp
    rw [show 9*(8^j*c) = 8^j*(9*c) by ring] at h1
    have h2 := ih (9*c) (by omega)
    have both := comp h1 h2
    rw [show 3*(j+1) = 3+3*j by omega,
      show (8:ℕ)^(j+1)*c = 8*(8^j*c) by rw [pow_succ]; ring,
      show (9:ℕ)^(j+1)*c = 9^j*(9*c) by rw [pow_succ]; ring]
    exact both

/-- The `-7` ride: three shortcut steps per lap carry `8^j*c-7` to `9^j*c-7`.
    The hypothesis `7 < 8^j*c` is stated because the prose states it; the proof
    does not consume it, since for `j = 0` both sides are the same truncated
    difference and for `j ≥ 1` it already follows from `0 < c`. -/
theorem minus_seven_ride (j c : ℕ) (hc : 0 < c) (hlt : 7 < 8^j*c) :
    shortcutStep^[3*j] (8^j*c-7) = 9^j*c-7 :=
  rideSevenPow j c hc

/-! #### The minus five ride -/

/-- One lap of the `-5` ride: `8*v-5 -> 12*v-7 -> 18*v-10 -> 9*v-5`. -/
private theorem lapFive (v : ℕ) (hv : 0 < v) :
    shortcutStep^[3] (8*v-5) = 9*v-5 := by
  have s1 : shortcutStep^[1] (8*v-5) = 12*v-7 := stepO _ _ (by omega)
  have s2 : shortcutStep^[1] (12*v-7) = 18*v-10 := stepO _ _ (by omega)
  have s3 : shortcutStep^[1] (18*v-10) = 9*v-5 := stepE _ _ (by omega)
  rw [Function.iterate_one] at s1 s2 s3
  show shortcutStep (shortcutStep (shortcutStep (8*v-5))) = 9*v-5
  rw [s1, s2, s3]

private theorem lapsFive :
    ∀ (L v : ℕ), 0 < v → shortcutStep^[3*L] (8^L*v-5) = 9^L*v-5 := by
  intro L
  induction L with
  | zero => intro v _; simp
  | succ L ih =>
    intro v hv
    have hp : 0 < 8^L*v := by positivity
    have h1 := lapFive (8^L*v) hp
    rw [show 9*(8^L*v) = 8^L*(9*v) by ring] at h1
    have h2 := ih (9*v) (by omega)
    have both := comp h1 h2
    rw [show 3*(L+1) = 3+3*L by omega,
      show (8:ℕ)^(L+1)*v = 8*(8^L*v) by rw [pow_succ]; ring,
      show (9:ℕ)^(L+1)*v = 9^L*(9*v) by rw [pow_succ]; ring]
    exact both

/-! #### The residual clock -/

/-- Phase one of the `7 mod 9` smaller-source route on the residue-one half of the
    shell.  With `k = r-2`, `z = 2^k*w` and `A = 3^k*w = 4*s+1`, the native start
    `n = 2*8^L*u-5` runs `3*L` lap steps to `8*z-3`, then `O,E,E` to `3*z-1`, then
    the `k`-step odd tower to `3*A-1 = 12*s+2`, then `E,O` to `9*s+2`; the smaller
    source `b = 8^L*u-5` runs `3*L` lap steps to `4*z-4`, then `E,E` to `z-1`, the
    same tower to `A-1 = 4*s`, then `E,E` to `s`.

    `hL` and `phase` are stated because the prose states them.  `phase` is implied
    by `hs`, and the proof does not consume `hL`. -/
theorem phase_one_residual (L r u w s : ℕ) (hL : 1 ≤ L) (hr : 2 ≤ r)
    (hu : 0 < u) (hw : 0 < w) (shell : 9^L*u = 1+2^r*w)
    (phase : 3^(r-2)*w % 4 = 1) (hs : 4*s+1 = 3^(r-2)*w) :
    shortcutStep^[3*L+r+3] (2*8^L*u-5) = 9*s+2 ∧
      shortcutStep^[3*L+r+2] (8^L*u-5) = s := by
  obtain ⟨k, hk⟩ : ∃ k, r = k+2 := ⟨r-2, by omega⟩
  subst hk
  simp only [Nat.add_sub_cancel] at phase hs
  have hz : 0 < 2^k*w := by positivity
  have hshape : 9^L*u = 1+4*(2^k*w) := by rw [shell, pow_add]; ring
  constructor
  · -- the native start n = 2*8^L*u-5
    have ln : shortcutStep^[3*L] (2*8^L*u-5) = 8*(2^k*w)-3 := by
      have h := lapsFive L (2*u) (by omega)
      rw [show (8:ℕ)^L*(2*u) = 2*8^L*u by ring,
        show (9:ℕ)^L*(2*u) = 2*(9^L*u) by ring, hshape] at h
      rw [h]; omega
    have n1 : shortcutStep^[1] (8*(2^k*w)-3) = 12*(2^k*w)-4 := stepO _ _ (by omega)
    have n2 : shortcutStep^[1] (12*(2^k*w)-4) = 6*(2^k*w)-2 := stepE _ _ (by omega)
    have n3 : shortcutStep^[1] (6*(2^k*w)-2) = 3*(2^k*w)-1 := stepE _ _ (by omega)
    have n4 : shortcutStep^[k] (3*(2^k*w)-1) = 3*(3^k*w)-1 := by
      have h := adaptive_odd_shift k (3*w) (by omega)
      rw [show (2:ℕ)^k*(3*w) = 3*(2^k*w) by ring,
        show (3:ℕ)^k*(3*w) = 3*(3^k*w) by ring] at h
      exact h
    have n5 : shortcutStep^[1] (3*(3^k*w)-1) = 6*s+1 := stepE _ _ (by omega)
    have n6 : shortcutStep^[1] (6*s+1) = 9*s+2 := stepO _ _ (by omega)
    have both := comp ln (comp (comp (comp (comp (comp n1 n2) n3) n4) n5) n6)
    rw [show 3*L+(k+2)+3 = 3*L+(1+1+1+k+1+1) by omega]
    exact both
  · -- the smaller source b = 8^L*u-5
    have lb : shortcutStep^[3*L] (8^L*u-5) = 4*(2^k*w)-4 := by
      have h := lapsFive L u hu
      rw [hshape] at h
      rw [h]; omega
    have b1 : shortcutStep^[1] (4*(2^k*w)-4) = 2*(2^k*w)-2 := stepE _ _ (by omega)
    have b2 : shortcutStep^[1] (2*(2^k*w)-2) = 2^k*w-1 := stepE _ _ (by omega)
    have b3 : shortcutStep^[k] (2^k*w-1) = 3^k*w-1 := adaptive_odd_shift k w hw
    have b4 : shortcutStep^[1] (3^k*w-1) = 2*s := stepE _ _ (by omega)
    have b5 : shortcutStep^[1] (2*s) = s := stepE _ _ (by omega)
    have both := comp lb (comp (comp (comp (comp b1 b2) b3) b4) b5)
    rw [show 3*L+(k+2)+2 = 3*L+(1+1+k+1+1) by omega]
    exact both

end SevenModNineResidualOneClock

#print axioms SevenModNineResidualOneClock.minus_seven_ride
#print axioms SevenModNineResidualOneClock.phase_one_residual

end CollatzConjecture
