import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.BasinDensityBridge

/-!
# Cycle completion lower bound and a checked q43 LOW1 arithmetic leaf

The general inequality uses actual canonical shortcut iterates. It was used
in a completed computer-assisted exclusion of the q43,d6,169-minimum LOW1
branch. The public table/census validity, arc/floor chain and exhaustive
prefix search are NOT formalized in this module. The numerical start below
is the sole minimum8 candidate; its descent and convergence are checked here.
The full written proof and external-input boundary are in the research notes.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace CollatzConjecture.CycleFutureTail

open Function

/-- At a fixed odd count the all-odd opening minimizes the affine correction. -/
theorem remaining_odd_lower (s n : ℕ) :
    3 ^ shortcutOddCount s n * (n+1) ≤
      2^s * shortcutStep^[s] n + 2 ^ shortcutOddCount s n := by
  induction s generalizing n with
  | zero => simp [shortcutOddCount]
  | succ s ih =>
    have hi := ih (shortcutStep n)
    by_cases he : Even n
    · have hs : 2*shortcutStep n = n := by
        simp only [shortcutStep,ite_eq_left he]
        have hd := he.two_dvd
        omega
      simp only [shortcutOddCount,ite_eq_left he,add_zero,iterate_succ_apply,pow_succ]
      have hp : 2 ^ shortcutOddCount s (shortcutStep n) ≤
          3 ^ shortcutOddCount s (shortcutStep n) := Nat.pow_le_pow_left (by decide) _
      nlinarith [Nat.mul_le_mul_left 2 hi,
        congrArg (fun z : ℕ => z * 3^shortcutOddCount s (shortcutStep n)) hs]
    · have hs : 2*shortcutStep n = 3*n+1 := by
        simp only [shortcutStep,ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      simp only [shortcutOddCount,ite_eq_right he,iterate_succ_apply,pow_succ]
      nlinarith [Nat.mul_le_mul_left 2 hi,
        congrArg (fun z : ℕ => z * 3^shortcutOddCount s (shortcutStep n)) hs]

def carry (t n : ℕ) : ℕ :=
  2^t * shortcutStep^[t] n - 3^shortcutOddCount t n * n

theorem carry_identity (t n : ℕ) :
    3^shortcutOddCount t n*n + carry t n = 2^t*shortcutStep^[t] n := by
  have h := shortcutSlope_mul_le_shortcutIterate t n
  rw [shortcutSlope_eq_three_pow] at h
  exact Nat.add_sub_of_le h

/-- Exact integer version of beta + w(1-(2/3)^R) <= q*n.
All prefix and suffix states are the actual canonical shortcut iterates. -/
theorem cycle_prefix_completion {t s n : ℕ}
    (hc : shortcutStep^[t+s] n = n)
    (hd : 3^(shortcutOddCount t n + shortcutOddCount s (shortcutStep^[t] n)) ≤ 2^(t+s)) :
    (carry t n+2^t) * 3^shortcutOddCount s (shortcutStep^[t] n) ≤
      (2^(t+s)-3^(shortcutOddCount t n+shortcutOddCount s (shortcutStep^[t] n)))*n +
        2^(t+shortcutOddCount s (shortcutStep^[t] n)) := by
  let a := shortcutOddCount t n
  let r := shortcutOddCount s (shortcutStep^[t] n)
  have hclose : shortcutStep^[s] (shortcutStep^[t] n) = n := by
    rw [← iterate_add_apply,Nat.add_comm s t]
    exact hc
  have htail := remaining_odd_lower s (shortcutStep^[t] n)
  rw [hclose] at htail
  have hpre := carry_identity t n
  have hscaled : 3^r*(2^t*shortcutStep^[t] n+2^t) ≤
      2^(t+s)*n + 2^(t+r) := calc
    _ = 2^t * (3^r*(shortcutStep^[t] n+1)) := by ring
    _ ≤ 2^t * (2^s*n+2^r) := Nat.mul_le_mul_left _ htail
    _ = _ := by simp only [pow_add]; ring
  have hden : (2^(t+s)-3^(a+r))+3^(a+r) = 2^(t+s) := Nat.sub_add_cancel hd
  change (carry t n+2^t)*3^r ≤ (2^(t+s)-3^(a+r))*n+2^(t+r)
  change 3^a*n+carry t n=2^t*shortcutStep^[t] n at hpre
  rw [← hpre] at hscaled
  simp only [pow_add (3:ℕ) a r] at hden ⊢
  nlinarith [congrArg (fun z : ℕ => z*n) hden]

/-- The only root reaching minimum 8 in the LOW1 q43,d6 search.
The exhaustive census and published floor/arc inputs are outside this file. -/
def low1ExceptionalStart : ℕ := 2613353667420979915231

/-- A literal iterate; no convergence-range hypothesis is used. -/
theorem low1_exceptional_descent_iterate :
    shortcutStep^[262] low1ExceptionalStart = 1872174613405488451705 := by
  decide +kernel

theorem low1_exceptional_descends :
    shortcutStep^[262] low1ExceptionalStart < low1ExceptionalStart := by
  rw [low1_exceptional_descent_iterate]
  decide +kernel

/-- This root cannot be the least element of any shortcut cycle. -/
theorem low1_exceptional_not_least :
    ¬ (∀ t : ℕ, low1ExceptionalStart ≤ shortcutStep^[t] low1ExceptionalStart) := by
  intro h
  exact (Nat.not_le_of_lt low1_exceptional_descends) (h 262)

/-- Full literal shortcut convergence, independent of verified ranges. -/
theorem low1_exceptional_iterate_one :
    shortcutStep^[737] low1ExceptionalStart = 1 := by
  decide +kernel

theorem low1_exceptional_reachesOne : ReachesOne low1ExceptionalStart :=
  (reachesOne_iff_shortcut _).mpr ⟨737, low1_exceptional_iterate_one⟩

#print axioms low1_exceptional_reachesOne
#print axioms remaining_odd_lower
#print axioms cycle_prefix_completion
#print axioms low1_exceptional_descends
#print axioms low1_exceptional_not_least
#print axioms low1_exceptional_iterate_one

end CollatzConjecture.CycleFutureTail
