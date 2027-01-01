import Mathlib
import Collatz.Community.Ledger.SmallPeriod15

/-!
# A linear-time cycle certificate

`run p r = (T^p r, oddCount p r)` in one pass (`run_eq`), and by `CycleEquation.carry_eq`
`carry p r = 2^p T^p r - 3^K r`. `check2` is `SmallPeriod.check` with the quadratic carry recursion
replaced by this single pass (`check2_eq : check2 p = check p`), so certificates for larger `p`
fit the build server's limits. `small_of_check2` is the resulting cycle exclusion.
-/

namespace CollatzConjecture.FastPeriod


open CollatzConjecture.SignedPrefixGate CollatzConjecture.CycleEquation CollatzConjecture.SmallPeriod

def run : ℕ → ℕ → ℕ × ℕ
  | 0, y => (y, 0)
  | n + 1, y => ((run n (shortcutStep y)).1, (run n (shortcutStep y)).2 + y % 2)

theorem run_eq : ∀ n y : ℕ, run n y = (shortcutStep^[n] y, oddCount n y)
  | 0, y => by simp [run, oddCount]
  | n + 1, y => by
    rw [run, run_eq n (shortcutStep y), Function.iterate_succ_apply, oddCount]
    have : (if Even y then 0 else 1) = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [if_pos (Nat.even_iff.mpr h), h]
      · rw [if_neg (by rw [Nat.even_iff]; omega), h]
    rw [this, add_comm]

def check2 (p : ℕ) : Bool :=
  (List.range (2 ^ p)).all fun r =>
    let q := run p r
    let K := q.2
    let c := 2 ^ p * q.1 - 3 ^ K * r
    let D := 2 ^ p - 3 ^ K
    if 3 ^ K < 2 ^ p ∧ c % D = 0 ∧ (c / D) % 2 ^ p = r then
      decide (c / D ≤ 2) else true

theorem check2_eq (p : ℕ) : check2 p = check p := by
  unfold check2 check
  congr 1
  funext r
  rw [run_eq]
  have h : 2 ^ p * shortcutStep^[p] r - 3 ^ oddCount p r * r = carry p r := by
    have := carry_eq p r; omega
  simp only [h]

theorem small_of_check2 {p x : ℕ} (hp : 1 ≤ p) (hc : check2 p = true) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 :=
  small_of_check hp (by rw [← check2_eq]; exact hc) hx0 hx

theorem check2_16 : check2 16 = true := by decide +kernel

theorem no_cycle_le_16 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 16) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 16 with h | h
  · exact SmallPeriod15.no_cycle_le_15 hp1 (by omega) hx0 hx
  · have : p = 16 := by omega
    subst this
    exact small_of_check2 hp1 check2_16 hx0 hx

end CollatzConjecture.FastPeriod
