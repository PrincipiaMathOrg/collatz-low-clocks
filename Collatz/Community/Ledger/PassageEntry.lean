import Mathlib

/-!
# First passage below `x` enters through `2q`

For the shortcut map `T n = n/2` (n even), `(3n+1)/2` (n odd), the only step
that can go from above `x` to at most `x` is a halving.  Hence a start `n > x`
whose first iterate `≤ x` is `q` visits `2q` (one step earlier).  So the
first-passage class `F_x(q)` is contained in the visit set `V(2q)`, and
`sup_q d̄(F_x q) ≤ sup_{y ∈ (x, 2x]} d̄(V y)`.
-/

namespace CollatzConjecture.PassageEntry

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_drop {x v : ℕ} (hv : x < v) (hT : T v ≤ x) : v = 2 * T v := by
  unfold T at *
  split_ifs at * with h <;> omega

/-- First-passage class, as in `VisitFirstPassage.FirstPassAt` with `f = T`. -/
def FirstPassAt (x q n : ℕ) : Prop :=
  ∃ k, T^[k] n = q ∧ q ≤ x ∧ ∀ j < k, x < T^[j] n

theorem enters_through_double {x q n : ℕ} (hn : x < n) (h : FirstPassAt x q n) :
    ∃ k, T^[k] n = 2 * q ∧ x < 2 * q := by
  obtain ⟨k, hk, hq, hab⟩ := h
  cases k with
  | zero => simp at hk; omega
  | succ m =>
    have hm : x < T^[m] n := hab m (Nat.lt_succ_self m)
    have hstep : T (T^[m] n) = q := by
      rw [← hk, Function.iterate_succ_apply']
    have := T_drop hm (hstep ▸ hq)
    refine ⟨m, ?_, ?_⟩ <;> rw [hstep] at this <;> omega

/-- `F_x(q) ⊆ V(2q)` for starts above `x`. -/
theorem firstPass_subset_visit (x q : ℕ) :
    {n | x < n ∧ FirstPassAt x q n} ⊆ {n | ∃ k, T^[k] n = 2 * q} := by
  intro n ⟨hn, h⟩
  obtain ⟨k, hk, -⟩ := enters_through_double hn h
  exact ⟨k, hk⟩

/-- Non-vacuity: `F_1(1)` contains 3 (3 → 5 → 8 → 4 → 2 → 1), entering via 2. -/
example : FirstPassAt 1 1 3 := ⟨5, by decide, le_refl _, by
  intro j hj; interval_cases j <;> decide⟩

end CollatzConjecture.PassageEntry
