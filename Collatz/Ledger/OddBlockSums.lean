import Collatz.Ledger.OddBlockRows

/-! # Integer carries for sums over four-element subsets -/

namespace CollatzConjecture.OddBlock
open Finset
noncomputable section
set_option maxHeartbeats 3000000

variable {q N : ℕ} {A B : Finset ℕ}

/-- An admissible four-subset. -/
def Four (q : ℕ) (A : Finset ℕ) : Prop := A.card = 4 ∧ ∀ i ∈ A, i < q

def gap (A B : Finset ℕ) (f : ℕ → ℕ → ℤ) (t : ℕ) :=
  (∑ i ∈ A, f t i) - ∑ i ∈ B, f t i

namespace Rows

variable (r : Rows q N)

theorem bit_sum (ha : Four q A) {t : ℕ} (ht : t ≤ N) :
    0 ≤ ∑ i ∈ A, r.bit t i ∧ (∑ i ∈ A, r.bit t i) ≤ 4 := by
  constructor
  · apply sum_nonneg
    intro i hi
    have := r.window ht (ha.2 i hi)
    unfold bit
    omega
  · calc
      _ ≤ ∑ _i ∈ A, (1:ℤ) := by
        apply sum_le_sum
        intro i hi
        have := r.window ht (ha.2 i hi)
        unfold bit
        omega
      _ = 4 := by simp [ha.1]

theorem bit_flat (ha : Four q A) {t : ℕ} (f : r.flat t) :
    (∑ i ∈ A, r.bit t i) = 0 := by
  apply sum_eq_zero
  intro i hi
  simp [bit,r.same_low f,f i (ha.2 i hi)]

theorem start_cash (A : Finset ℕ) :
    (∑ i ∈ A, r.cash 0 i) = 3 * ((∑ i ∈ A, r.x i : ℕ) : ℤ) := by
  simp [cash,r.same_low r.init,J,shortcutOddCount,Y,mul_sum]

theorem step_sum (ha : Four q A) {t : ℕ} (ht : t < N)
    (l : r.low (t+1) = r.low t) :
    2*(∑ i ∈ A, r.cash (t+1) i) = (∑ i ∈ A, r.cash t i) - ∑ i ∈ A, r.bit (t+1) i := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i hi => r.stationary ht (ha.2 i hi) l

theorem rise_sum (ha : Four q A) {t : ℕ} (ht : t < N)
    (l : r.low (t+1) = r.low t+1) :
    2*(∑ i ∈ A, r.cash (t+1) i) =
      3*(∑ i ∈ A, r.cash t i) + 12 - ∑ i ∈ A, r.bit (t+1) i := by
  have k : (∑ _i ∈ A, (3:ℤ)) = 12 := by norm_num [ha.1]
  rw [mul_sum, mul_sum, ← k, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i hi => r.rise ht (ha.2 i hi) l

def carry (ha : Four q A) (hb : Four q B)
    (eq : (∑ i ∈ A, r.x i) = ∑ i ∈ B, r.x i) : Carry N where
  flat := r.flat
  w := gap A B r.cash
  a := gap A B r.bit
  start := r.init
  equal := by simp only [gap, r.start_cash, eq, sub_self]
  stop := by
    intro t _ f
    simp only [gap, r.bit_flat ha f, r.bit_flat hb f, sub_self]
  bound := by
    intro t ht
    have a := r.bit_sum ha ht
    have b := r.bit_sum hb ht
    unfold gap
    omega
  split := fun t ht => r.alt ht
  same := by
    intro t ht _ f
    have a := r.bit_flat ha f
    have b := r.bit_flat hb f
    unfold gap
    rcases r.change_low ht with l|l
    · have e := r.step_sum ha ht l
      have d := r.step_sum hb ht l
      omega
    · have e := r.rise_sum ha ht l
      have d := r.rise_sum hb ht l
      omega
  enter := by
    intro t ht f
    have l := r.start_var ht f
    have e := r.step_sum ha ht l
    have d := r.step_sum hb ht l
    unfold gap
    omega
  leave := by
    intro t ht f
    have l := r.end_var ht f
    have g := (r.alt ht).resolve_left f
    have a := r.bit_flat ha g
    have b := r.bit_flat hb g
    have e := r.rise_sum ha ht l
    have d := r.rise_sum hb ht l
    unfold gap
    omega

end Rows
end

#print axioms Rows.carry

end CollatzConjecture.OddBlock
