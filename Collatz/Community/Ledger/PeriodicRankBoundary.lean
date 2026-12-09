import Collatz.Ledger.RankIntervals

namespace CollatzConjecture.PeriodicRank

open RankLift RankSign

def shiftDifference (k u : ℕ) : (Fin (k + 1) → ℤ) →ₗ[ℤ] (Fin (k + 1) → ℤ) :=
  transport k u - LinearMap.id

@[simp] theorem shiftDifference_apply (k u : ℕ) (V : Fin (k + 1) → ℤ) (r : Fin (k + 1)) :
    shiftDifference k u V r =
      (2 : ℤ) ^ wrap k u r * V (predecessor k u r) - V r := rfl

theorem wrap_le_one {k u : ℕ} (hu : u < k + 1) (r : Fin (k + 1)) :
    wrap k u r ≤ 1 := by
  have hp := (predecessor k u r).isLt
  have hsum : u + (predecessor k u r).val < 2 * (k + 1) := by omega
  have hh : wrap k u r < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mpr hsum
  omega

theorem wrap_eq_zero_of_le {k u : ℕ} (hu : u < k + 1) {r : Fin (k + 1)}
    (hr : u ≤ r.val) : wrap k u r = 0 := by
  have hw := wrap_le_one hu r
  have hid := wrap_identity k u r
  have hp := (predecessor k u r).isLt
  by_contra hn
  have he : wrap k u r = 1 := by omega
  rw [he, Nat.mul_one] at hid
  omega

theorem wrap_eq_one_of_lt {k u : ℕ} (hu : u < k + 1) {r : Fin (k + 1)}
    (hr : r.val < u) : wrap k u r = 1 := by
  have hw := wrap_le_one hu r
  have hid := wrap_identity k u r
  by_contra hn
  have he : wrap k u r = 0 := by omega
  rw [he, Nat.mul_zero, Nat.add_zero] at hid
  omega

theorem predecessor_val_add_of_le {k u : ℕ} (hu : u < k + 1) {r : Fin (k + 1)}
    (hr : u ≤ r.val) : (predecessor k u r).val + u = r.val := by
  have hid := wrap_identity k u r
  rw [wrap_eq_zero_of_le hu hr, Nat.mul_zero, Nat.add_zero] at hid
  omega

theorem predecessor_val_of_lt {k u : ℕ} (hu : u < k + 1) {r : Fin (k + 1)}
    (hr : r.val < u) : (predecessor k u r).val = k + 1 + r.val - u := by
  have hid := wrap_identity k u r
  rw [wrap_eq_one_of_lt hu hr, Nat.mul_one] at hid
  omega

/-- Initial wrap strip, and the entrance and exit strips of each periodic interval. -/
def BoundaryStrips {q : ℕ} (lo hi : Fin q → ℕ) (d : ℕ) {k : ℕ} (r : Fin (k + 1)) : Prop :=
  r.val < d ∨ ∃ j, (lo j ≤ r.val ∧ r.val < lo j + d) ∨
    (hi j < r.val ∧ r.val ≤ hi j + d)

/-- Under the note's nonwrap assumption the first periodic difference is in {-1,0,1}.
Pairwise disjointness of the input intervals is not needed for this conclusion. -/
theorem first_difference_abs_le_one {k d q : ℕ} (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hbinary : ∀ r, R r = 0 ∨ R r = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (r : Fin (k + 1)) :
    |shiftDifference k d (fun z => 1 + R z) r| ≤ 1 := by
  by_cases hr : r.val < d
  · have hw := wrap_eq_one_of_lt hd hr
    have hz : R (predecessor k d r) = 0 := by
      by_contra hn
      obtain ⟨j, hjlo, hjhi⟩ := hsupport _ hn
      have hv := predecessor_val_of_lt hd hr
      have hu := hupper j
      omega
    rcases hbinary r with h | h <;>
      norm_num [shiftDifference_apply, hw, hz, h]
  · have hw := wrap_eq_zero_of_le hd (by omega : d ≤ r.val)
    rcases hbinary r with h | h <;>
      rcases hbinary (predecessor k d r) with hp | hp <;>
      norm_num [shiftDifference_apply, hw, h, hp]

/-- Periodicity cancels every interior coordinate of the first shifted difference. -/
theorem first_difference_boundary_support {k d q : ℕ} (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b)
    (r : Fin (k + 1))
    (hnonzero : shiftDifference k d (fun z => 1 + R z) r ≠ 0) :
    BoundaryStrips lo hi d r := by
  by_cases hr : r.val < d
  · exact Or.inl hr
  · right
    have hdle : d ≤ r.val := by omega
    have hw := wrap_eq_zero_of_le hd hdle
    have hv := predecessor_val_add_of_le hd hdle
    have hne : R (predecessor k d r) ≠ R r := by
      intro he
      apply hnonzero
      simp [shiftDifference_apply, hw, he]
    by_cases hz : R r = 0
    · have hp : R (predecessor k d r) ≠ 0 := by
        intro hp
        exact hne (by rw [hp, hz])
      obtain ⟨j, hjlo, hjhi⟩ := hsupport _ hp
      have hjlt : hi j < r.val := by
        by_contra hnot
        exact hne (hperiod j _ _ hjlo (by omega) hv)
      exact ⟨j, Or.inr ⟨hjlt, by omega⟩⟩
    · obtain ⟨j, hjlo, hjhi⟩ := hsupport r hz
      have hjlt : r.val < lo j + d := by
        by_contra hnot
        exact hne (hperiod j _ _ (by omega) hjhi hv)
      exact ⟨j, Or.inl ⟨hjlo, hjlt⟩⟩

#print axioms first_difference_abs_le_one
#print axioms first_difference_boundary_support

end CollatzConjecture.PeriodicRank
