import Mathlib
import Collatz.Community.Ledger.B17ArmVisited
import Collatz.Community.Ledger.B17StrataAffineT

/-! B17 arm matching step 6 (delegate lean-514db225444d, lean-h).
Identification of the C `arm_category` forward pair: the first
coordinate is the `j`-fold accelerated Collatz iterate, and for
the certificate slope `M = 2^(11+S) * 3^7`
(`4478976 * 2^S`, since `4478976 = 2^11 * 3^7`) the second
coordinate is `2^(11+S-j) * 3^(7 + oddCount)` for `j <= 11+S`.
This is the root `(a_j, m_j)` of the backward tree at forward
index `j`, matching `forward_affine`'s slope form.

Guards: connecting `a_j(t)` affinity in `t` and the backward
word endpoint to `candidateAffine` is NOT done here; c1 <= 3
is not established until the full path instantiation lands. -/

namespace B17ArmMatching

theorem tStepC_eq : tStepC = B17StrataForward.tStep := rfl

theorem fwdPair_fst (A M : Nat) :
    ∀ j : Nat, (fwdPair A M j).1 = tStepC^[j] A := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      show tStepC (fwdPair A M j).1 = tStepC^[j + 1] A
      rw [ih, Function.iterate_succ_apply']

theorem fwdPair_succ (A M j : Nat) :
    fwdPair A M (j + 1)
      = (tStepC (fwdPair A M j).1,
          tStepC ((fwdPair A M j).1 + (fwdPair A M j).2)
            - tStepC (fwdPair A M j).1) := rfl

/-- One slope step: `T(a + 2^(k+1)*s) - T(a)` in closed form. -/
theorem slope_step (a s k : Nat) :
    tStepC (a + 2 ^ (k + 1) * s) - tStepC a
      = 2 ^ k * (if a % 2 = 1 then 3 * s else s) := by
  have h := B17StrataForward.tStep_affine (x0 := a) (s := s)
    (t := 1) (k := k)
  simp only [mul_one] at h
  rw [← tStepC_eq] at h
  omega

/-- Slope coordinate formula at the certificate root. -/
theorem fwdPair_snd {A S : Nat} :
    ∀ j ≤ 11 + S,
      (fwdPair A (2 ^ (11 + S) * 3 ^ 7) j).2
        = 2 ^ (11 + S - j)
            * 3 ^ (7 + B17StrataForward.oddCount
                (fun i => tStepC^[i] A) j) := by
  intro j
  induction j with
  | zero =>
      intro _
      show (2 ^ (11 + S) * 3 ^ 7)
          = 2 ^ (11 + S - 0)
            * 3 ^ (7 + B17StrataForward.oddCount
                (fun i => tStepC^[i] A) 0)
      simp [B17StrataForward.oddCount]
  | succ j ih =>
      intro hj
      have hj' : j ≤ 11 + S := by omega
      have ih' := ih hj'
      have hfst := fwdPair_fst A (2 ^ (11 + S) * 3 ^ 7) j
      have hk : 11 + S - j = (11 + S - (j + 1)) + 1 := by omega
      have h2 : (fwdPair A (2 ^ (11 + S) * 3 ^ 7) (j + 1)).2
          = tStepC ((fwdPair A (2 ^ (11 + S) * 3 ^ 7) j).1
              + (fwdPair A (2 ^ (11 + S) * 3 ^ 7) j).2)
            - tStepC (fwdPair A (2 ^ (11 + S) * 3 ^ 7) j).1 := rfl
      rw [h2, ih', hk, slope_step, hfst]
      by_cases hx : (tStepC^[j] A) % 2 = 1
      · rw [if_pos hx]
        have hoc : B17StrataForward.oddCount
              (fun i => tStepC^[i] A) (j + 1)
            = B17StrataForward.oddCount
                (fun i => tStepC^[i] A) j + 1 := by
          simp [B17StrataForward.oddCount, hx]
        rw [hoc, show 7 + (B17StrataForward.oddCount
              (fun i => tStepC^[i] A) j + 1)
            = (7 + B17StrataForward.oddCount
              (fun i => tStepC^[i] A) j) + 1 by ring, pow_succ]
        ring
      · rw [if_neg hx]
        have hoc : B17StrataForward.oddCount
              (fun i => tStepC^[i] A) (j + 1)
            = B17StrataForward.oddCount
                (fun i => tStepC^[i] A) j := by
          simp [B17StrataForward.oddCount, hx]
        rw [hoc]

end B17ArmMatching
