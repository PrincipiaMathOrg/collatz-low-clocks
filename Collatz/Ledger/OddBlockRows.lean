import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.OddBlockCarry

/-! # A carry for the actual shortcut iterates -/

namespace CollatzConjecture.OddBlock
open Function Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Columns are starting values, rows are times. -/
structure Rows (q N : ℕ) where
  x : ℕ → ℕ
  separate : ∀ t < N,
    (∀ i < q, shortcutOddCount t (x i) = shortcutOddCount t (x 0)) ∨
    (∀ i < q, shortcutOddCount (t+1) (x i) = shortcutOddCount (t+1) (x 0))

namespace Rows

variable {q N : ℕ} (r : Rows q N)

def J (t i : ℕ) := shortcutOddCount t (r.x i)
def Y (t i : ℕ) := shortcutStep^[t] (r.x i)
def flat (t : ℕ) := ∀ i < q, r.J t i = r.J t 0
def low (t : ℕ) := if r.flat t then r.J t 0 else r.J (t-1) 0
def bit (t i : ℕ) : ℤ := (r.J t i : ℤ) - r.low t
def cash (t i : ℕ) : ℤ :=
  if r.J t i = r.low t then 3 * (r.Y t i : ℤ) else (r.Y t i : ℤ) - 1

theorem next (t i : ℕ) :
    (r.J (t+1) i = r.J t i ∧ 2*r.Y (t+1) i = r.Y t i) ∨
    (r.J (t+1) i = r.J t i+1 ∧ 2*r.Y (t+1) i = 3*r.Y t i+1) := by
  simp only [J, Y, shortcutOddCount_add t 1, iterate_succ_apply']
  let v := shortcutStep^[t] (r.x i)
  change (r.J t i + shortcutOddCount 1 v = r.J t i ∧ 2*shortcutStep v = v) ∨
    (r.J t i + shortcutOddCount 1 v = r.J t i+1 ∧ 2*shortcutStep v = 3*v+1)
  by_cases e : Even v
  · left
    simp only [shortcutOddCount, shortcutStep, ite_eq_left e]
    rw [Nat.even_iff] at e
    omega
  · right
    constructor
    · simp [shortcutOddCount,e]
    · rw [shortcutStep, ite_eq_right e]
      have hv : v % 2 ≠ 0 := fun h => e (Nat.even_iff.mpr h)
      omega

theorem init : r.flat 0 := by simp [flat,J,shortcutOddCount]

theorem alt {t : ℕ} (ht : t < N) : r.flat t ∨ r.flat (t+1) :=
  r.separate t ht

theorem same_low {t : ℕ} (h : r.flat t) : r.low t = r.J t 0 := by
  simp only [low, ite_eq_left h]

theorem window {t i : ℕ} (ht : t ≤ N) (hi : i < q) :
    r.J t i = r.low t ∨ r.J t i = r.low t+1 := by
  by_cases f : r.flat t
  · exact Or.inl ((f i hi).trans (r.same_low f).symm)
  cases t with
  | zero => exact False.elim (f r.init)
  | succ t =>
    have g := (r.alt (t:=t) (by omega)).resolve_right f
    simp only [low, ite_eq_right f, Nat.add_sub_cancel]
    rw [← g i hi]
    exact (r.next t i).imp And.left And.left

theorem start_var {t : ℕ} (ht : t < N) (h : ¬r.flat (t+1)) :
    r.low (t+1) = r.low t := by
  have g := (r.alt ht).resolve_right h
  simp only [low, ite_eq_right h, ite_eq_left g, Nat.add_sub_cancel]

theorem end_var {t : ℕ} (ht : t < N) (h : ¬r.flat t) :
    r.low (t+1) = r.low t+1 := by
  have g := (r.alt ht).resolve_left h
  rw [r.same_low g]
  have e : ∃ i < q, r.J t i ≠ r.J t 0 := by
    unfold flat at h
    push Not at h
    exact h
  obtain ⟨i,hi,ne⟩ := e
  have a := r.window ht.le hi
  have b := r.window ht.le (show 0 < q by omega)
  have c := r.next t i
  have d := r.next t 0
  have := g i hi
  omega

theorem change_low {t : ℕ} (ht : t < N) :
    r.low (t+1) = r.low t ∨ r.low (t+1) = r.low t+1 := by
  by_cases f : r.flat t
  · by_cases g : r.flat (t+1)
    · rw [r.same_low g, r.same_low f]
      exact (r.next t 0).imp And.left And.left
    · exact Or.inl (r.start_var ht g)
  · exact Or.inr (r.end_var ht f)

/-- The extra constant 3 when the low count increases cancels on equal-size subsets. -/
theorem stationary {t i : ℕ} (ht : t < N) (hi : i < q)
    (h : r.low (t+1) = r.low t) :
    2*r.cash (t+1) i = r.cash t i - r.bit (t+1) i := by
  have p := r.window ht.le hi
  have q' := r.window (show t+1 ≤ N by omega) hi
  have n := r.next t i
  unfold cash bit
  split_ifs <;> omega

theorem rise {t i : ℕ} (ht : t < N) (hi : i < q)
    (h : r.low (t+1) = r.low t+1) :
    2*r.cash (t+1) i = 3*r.cash t i + 3 - r.bit (t+1) i := by
  have p := r.window ht.le hi
  have q' := r.window (show t+1 ≤ N by omega) hi
  have n := r.next t i
  unfold cash bit
  split_ifs <;> omega

end Rows
end

#print axioms Rows.window
#print axioms Rows.stationary
#print axioms Rows.rise

end CollatzConjecture.OddBlock
