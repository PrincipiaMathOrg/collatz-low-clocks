import Collatz.Ledger.ShortcutEndpointStabilization
import Collatz.Ledger.ShortcutEndpointHarmonic

/-!
# Integer rows for the squared survival mass at one shortcut time
The recurrence has one unconditional term and one term on the class 2 modulo three.
All indices in the tests are positive.
-/

namespace CollatzConjecture.SquareTrit

open Finset Function

/-- The row uses the square of the odd slope numerator as branch weight. -/
def row : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, y => row t (2*y) + if y%3 = 2 then 9 * row t ((2*y-1)/3) else 0

theorem periodic (t : ℕ) : Function.Periodic (row t) (3^t) := by
  induction t with
  | zero => intro y; simp [row]
  | succ t ih =>
    intro y
    have hper (z k : ℕ) : row t (z+k*3^t) = row t z := by
      induction k with
      | zero => simp
      | succ k h => rw [Nat.succ_mul, ← Nat.add_assoc, ih _, h]
    rw [row, row, pow_succ]
    rw [show 2*(y+3^t*3) = 2*y+6*3^t by omega, hper]
    by_cases hr : y%3 = 2
    · rw [ite_eq_left (show (y+3^t*3)%3 = 2 by omega), ite_eq_left hr,
          show (2*y+6*3^t-1)/3 = (2*y-1)/3+2*3^t by omega, hper]
    · rw [ite_eq_right (show (y+3^t*3)%3 ≠ 2 by omega), ite_eq_right hr]

/-- An individual integer summand on a fixed fibre. -/
def term (t y n : ℕ) : ℕ :=
  if shortcutStep^[t] n = y then 9^shortcutOddCount t n else 0

theorem term_succ (t n : ℕ) {y : ℕ} (hy : 0 < y) :
    term (t+1) y n = term t (2*y) n +
      if y%3 = 2 then 9*term t ((2*y-1)/3) n else 0 := by
  have hc : shortcutOddCount (t+1) n = shortcutOddCount t n +
      if Even (shortcutStep^[t] n) then 0 else 1 := by
    rw [shortcutOddCount_add]
    simp [shortcutOddCount]
  unfold term
  rw [hc, iterate_succ_apply']
  generalize shortcutStep^[t] n = v
  by_cases he : Even v
  · rw [ite_eq_left he, shortcutStep, ite_eq_left he, add_zero]
    have hev := Nat.even_iff.mp he
    split_ifs <;> omega
  · rw [ite_eq_right he, shortcutStep, ite_eq_right he, pow_succ]
    have hv := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    split_ifs <;> omega

/-- A cut containing the whole fibre suffices. No bound on intermediate states
or number of preimages is assumed. -/
theorem fibre (t : ℕ) {y N : ℕ} (hy : 0 < y) (hN : 2^t*y ≤ N) :
    row t y = ∑ n ∈ Icc 1 N, term t y n := by
  induction t generalizing y with
  | zero =>
    have hyN : y ≤ N := by simpa using hN
    simp [row, term, shortcutOddCount, hyN, show 1 ≤ y from hy]
  | succ t ih =>
    have he : 2^t*(2*y) ≤ N := by simpa only [pow_succ, mul_assoc] using hN
    rw [row, ih (show 0 < 2*y by omega) he]
    by_cases hr : y%3 = 2
    · have ho : 2^t*((2*y-1)/3) ≤ N :=
        (Nat.mul_le_mul_left _ (show (2*y-1)/3 ≤ 2*y by omega)).trans he
      rw [ite_eq_left hr, ih (show 0 < (2*y-1)/3 by omega) ho, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro n _
      simp only [term_succ t n hy, ite_eq_left hr]
    · rw [ite_eq_right hr, add_zero]
      apply sum_congr rfl
      intro n _
      simp only [term_succ t n hy, ite_eq_right hr, add_zero]

theorem path_le (t : ℕ) {n : ℕ} (hn : 0 < n) :
    9^shortcutOddCount t n ≤ row t (shortcutStep^[t] n) := by
  let y := shortcutStep^[t] n
  have hy : 0 < y := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    change 0 < shortcutStep^[t] n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  rw [fibre t hy (N := 2^t*y + n) (Nat.le_add_right _ _)]
  have h := single_le_sum (f := term t y) (fun i _ => Nat.zero_le _) (show n ∈ Icc 1 (2^t*y+n)
    from mem_Icc.mpr ⟨hn,Nat.le_add_left _ _⟩)
  simpa [term,y] using h

theorem cone (t n : ℕ) : 2^t * (shortcutStep^[t] n + 1) ≤ 3^t*(n+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h (u : ℕ) : 2*(shortcutStep u+1) ≤ 3*(u+1) := by
      rw [shortcutStep]
      split <;> omega
    rw [iterate_succ_apply', pow_succ, pow_succ]
    calc
      _ = 2^t*(2*(shortcutStep (shortcutStep^[t] n)+1)) := by ring
      _ ≤ 2^t*(3*(shortcutStep^[t] n+1)) := Nat.mul_le_mul_left _ (h _)
      _ = 3*(2^t*(shortcutStep^[t] n+1)) := by ring
      _ ≤ 3*(3^t*(n+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

#print axioms periodic
#print axioms term_succ
#print axioms fibre
#print axioms path_le
#print axioms cone
end CollatzConjecture.SquareTrit
