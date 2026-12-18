import Collatz.Basic

/-! # Four-summand carries on rows separated by a constant row

On a constant row the discrepancy of the normalized sums belongs to
{0, -3, 3}. On a variable row it belongs to {0, -2, 2}. A difference
of exactly one in the high counts locates three variable rows.
-/

namespace CollatzConjecture.OddBlock

set_option maxHeartbeats 2000000

/-- A finite signed carry with four positive and four negative summands.
Here `flat` says the counts on the row are all the same. -/
structure Carry (N : ℕ) where
  flat : ℕ → Prop
  w : ℕ → ℤ
  a : ℕ → ℤ
  start : flat 0
  equal : w 0 = 0
  stop : ∀ t ≤ N, flat t → a t = 0
  bound : ∀ t ≤ N, -4 ≤ a t ∧ a t ≤ 4
  split : ∀ t < N, flat t ∨ flat (t+1)
  same : ∀ t < N, flat t → flat (t+1) →
    2 * w (t+1) = w t ∨ 2 * w (t+1) = 3 * w t
  enter : ∀ t < N, ¬flat (t+1) → 2 * w (t+1) = w t - a (t+1)
  leave : ∀ t < N, ¬flat t → 2 * w (t+1) = 3 * w t

namespace Carry

variable {N : ℕ} (c : Carry N)

theorem inv (t : ℕ) (ht : t < N) :
    (c.flat t → (c.w t = 0 ∨ c.w t = 3 ∨ c.w t = -3)) ∧
    (¬c.flat t → (c.w t = 0 ∨ c.w t = 2 ∨ c.w t = -2)) := by
  induction t with
  | zero =>
    exact ⟨fun _ => Or.inl c.equal, fun _ => Or.inl c.equal⟩
  | succ t ih =>
    have h : t < N := by omega
    obtain ⟨x,y⟩ := ih h
    constructor
    · intro f
      by_cases g : c.flat t
      · have := x g
        have := c.same t h g f
        omega
      · have := y g
        have := c.leave t h g
        omega
    · intro f
      have g := (c.split t h).resolve_right f
      have := x g
      have := c.enter t h f
      have := c.bound (t+1) ht.le
      have := c.leave (t+1) ht f
      omega

theorem flat_zero {t : ℕ} (ht : t < N) (f : c.flat t) (g : c.flat (t+1)) :
    c.w t = 0 ∧ c.w (t+1) = 0 := by
  have := (c.inv t ht).1 f
  have := c.same t ht f g
  omega

/-- The two neighboring variable rows are forced even with other triples present. -/
theorem unit {t : ℕ} (ht : t+2 ≤ N) (ha : c.a t = 1 ∨ c.a t = -1) :
    2 ≤ t ∧ ¬c.flat (t-2) ∧ ¬c.flat t ∧ ¬c.flat (t+2) := by
  have f : ¬c.flat t := by
    intro g
    have := c.stop t (by omega) g
    omega
  cases t with
  | zero => exact False.elim (f c.start)
  | succ j =>
    have hj : j < N := by omega
    have gj := (c.split j hj).resolve_right f
    have gn := (c.split (j+1) (by omega)).resolve_left f
    have h := c.enter j hj f
    have a := (c.inv j hj).1 gj
    have v := (c.inv (j+1) (by omega)).2 f
    have b : c.w j ≠ 0 := by omega
    have d : c.w (j+1) ≠ 0 := by omega
    have e : 0 < j := by
      by_contra hj0
      have eq : j = 0 := by omega
      exact b (eq.symm ▸ c.equal)
    refine ⟨by omega, ?_, f, ?_⟩
    · intro g
      cases j with
      | zero => omega
      | succ i =>
        exact b (c.flat_zero (t:=i) (by omega) g gj).2
    · intro g
      have z : c.w (j+1+1) = 0 := (c.flat_zero (t:=j+2) (by omega) gn g).1
      have e' := c.leave (j+1) (by omega) f
      rw [z] at e'
      apply d
      omega

end Carry

#print axioms Carry.inv
#print axioms Carry.unit

end CollatzConjecture.OddBlock
