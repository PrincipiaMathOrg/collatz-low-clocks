import Collatz.Ledger.ATGExcursionAt23

/-!
# The finite excursion numerator as a sum on a tree of prefixes

The bit being exposed is the same bit for both arms. The second arm
is always the successor of the lower start, including at a carry.
-/

namespace CollatzConjecture.ATGExcursionSum
noncomputable section

open Finset ATGExcursionEdges ATGExcursionPrice ATGExcursionTail ATGExcursionRows
open scoped Classical

def toll (t z : ℕ) : ℕ :=
  if Cross 23 t z ∧ ¬ Met t z then charge t z else 0

def cost (r t z : ℕ) : ℕ :=
  ∑ i ∈ range (r+1), 2^(r-i) * ∑ v ∈ range (2^i), toll (t+i) (z+2^t*v)

theorem odd_next (t n : ℕ) :
    shortcutOddCount (t+1) n = shortcutOddCount t n + (shortcutStep^[t] n)%2 := by
  induction t generalizing n with
  | zero =>
    simp only [shortcutOddCount, Function.iterate_zero_apply]
    split_ifs with h
    · rw [Nat.even_iff] at h
      omega
    · rw [Nat.even_iff] at h
      omega
  | succ t ih =>
    rw [shortcutOddCount, ih, shortcutOddCount, Function.iterate_succ_apply]
    omega

theorem expose (t n v : ℕ) :
    let p := shortcutOddCount t n
    let x := shortcutStep^[t] n + 3^p*v
    shortcutOddCount (t+1) (n+2^t*v) = p + x%2 ∧
    shortcutStep^[t+1] (n+2^t*v) = shortcutStep x := by
  rw [odd_next, shortcutOddCount_add_pow, Function.iterate_succ_apply',
      shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  exact ⟨rfl,rfl⟩

theorem persist {t z : ℕ} (h : Met t z) (i : ℕ) : Met (t+i) z := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨hx,hp⟩ := ih
    rw [← Nat.add_assoc, Met, odd_next, odd_next, Function.iterate_succ_apply',
      Function.iterate_succ_apply', hp, hx]
    exact ⟨rfl,rfl⟩

theorem cost_met {t z : ℕ} (h : Met t z) (r : ℕ) : cost r t z = 0 := by
  apply sum_eq_zero
  intro i _
  rw [show (∑ v ∈ range (2^i), toll (t+i) (z+2^t*v)) = 0 from ?_, mul_zero]
  apply sum_eq_zero
  intro v _
  exact ite_eq_right fun g => g.2 (persist ((met_period _ _ _).2 h) i)

theorem cost_large {t z : ℕ} (h : Large 23 t z) (r : ℕ) :
    cost r t z ≤ 2^r * charge t z := by
  unfold cost
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp only [Nat.sub_zero, pow_zero, sum_range_one, mul_zero, add_zero]
    exact Nat.mul_le_mul_left _ (by unfold toll; split <;> omega)
  · intro i _ hi
    rw [show (∑ v ∈ range (2^i), toll (t+i) (z+2^t*v)) = 0 from ?_, mul_zero]
    apply sum_eq_zero
    intro v _
    exact ite_eq_right fun g => g.1.2 t (by omega) ((large_period _ _ _ le_rfl).2 h)

theorem twice (n : ℕ) (f : ℕ → ℕ) :
    ∑ v ∈ range (2*n), f v = (∑ v ∈ range n, f (2*v)) +
      ∑ v ∈ range n, f (2*v+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    omega

theorem cost_zero (t z : ℕ) : cost 0 t z = toll t z := by simp [cost]

theorem cost_step (r t z : ℕ) (h : ¬ Large 23 t z) :
    cost (r+1) t z = cost r (t+1) z + cost r (t+1) (z+2^t) := by
  have ht : toll t z = 0 := ite_eq_right fun g => h g.1.1
  unfold cost
  rw [sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, sum_range_one, mul_zero, add_zero, ht]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.succ_sub_succ_eq_sub, pow_succ' 2 i, twice, mul_add]
  have hh : t+(i+1) = t+1+i := by omega
  rw [hh]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro v _
    congr 1
    ring
  · congr 1
    apply sum_congr rfl
    intro v _
    congr 1
    ring

theorem multiples {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ((range (d*m)).filter fun z => d ∣ z) = (range m).image (d * ·) := by
  ext z
  rw [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hlt,i,rfl⟩
    exact ⟨i,mem_range.mpr ((Nat.mul_lt_mul_left hd).mp hlt),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hd).mpr (mem_range.mp hi), dvd_mul_right _ _⟩

theorem row_sum (k : Kind) (t : ℕ) :
    (∑ z ∈ liveSet k 23 t, charge t z) =
    ∑ z ∈ (range (2^t)).filter (fun z => 2^k.bits ∣ z), toll t z := by
  rw [liveSet, lastSet, sum_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro z _
  unfold toll
  split_ifs <;> simp_all

theorem after (k : Kind) (i : ℕ) :
    (∑ z ∈ liveSet k 23 (k.bits+i), charge (k.bits+i) z) =
    ∑ v ∈ range (2^i), toll (k.bits+i) (0+2^k.bits*v) := by
  rw [row_sum, pow_add, multiples (by positivity), sum_image]
  · simp
  · intro u _ v _ h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h

theorem early (k : Kind) {t : ℕ} (ht : t < k.bits) :
    (∑ z ∈ liveSet k 23 t, charge t z) = 0 := by
  have he : t ≤ 2 := by cases k <;> simp [Kind.bits] at ht <;> omega
  have h : ∀ x : ℕ, shortcutSlope t x ≤ 23*2^t := by
    intro x
    have hp := (shortcutSlope_le_three_pow t x).trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) he)
    have h2 : 0 < (2:ℕ)^t := by positivity
    omega
  apply sum_eq_zero
  intro z hz
  rcases (large_of_mem (mem_filter.mp hz).1).2 with g|g
  · exact absurd g (not_lt_of_ge (h z))
  · exact absurd g (not_lt_of_ge (h (z+1)))

theorem cost_root (k : Kind) (r : ℕ) :
    numerator k (k.bits+r) = 2^k.bits * cost r k.bits 0 := by
  unfold numerator cost
  rw [Nat.add_assoc, sum_range_add, sum_eq_zero (s := range k.bits) (fun i hi => by
    rw [early k (mem_range.mp hi), mul_zero]), zero_add, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_sub_add_left, after, mul_assoc]

end
end CollatzConjecture.ATGExcursionSum

#print axioms CollatzConjecture.ATGExcursionSum.odd_next
#print axioms CollatzConjecture.ATGExcursionSum.expose
#print axioms CollatzConjecture.ATGExcursionSum.persist
#print axioms CollatzConjecture.ATGExcursionSum.cost_met
#print axioms CollatzConjecture.ATGExcursionSum.cost_large
#print axioms CollatzConjecture.ATGExcursionSum.twice
#print axioms CollatzConjecture.ATGExcursionSum.cost_zero
#print axioms CollatzConjecture.ATGExcursionSum.cost_step
#print axioms CollatzConjecture.ATGExcursionSum.multiples
#print axioms CollatzConjecture.ATGExcursionSum.row_sum
#print axioms CollatzConjecture.ATGExcursionSum.after
#print axioms CollatzConjecture.ATGExcursionSum.early
#print axioms CollatzConjecture.ATGExcursionSum.cost_root
