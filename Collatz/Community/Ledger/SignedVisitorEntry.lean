import Collatz.Ledger.OddMergerObstruction
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Integer pullback of a shortcut visitor into a signed cycle

Algebraic part of n-18c776fb24. Every departure before arrival
has the matching parity. Arrival itself has no parity constraint.
The first-entry conclusion supplies distinct inputs and successors
in the paper's occupancy argument. No estimate on occupancy is assumed.
-/
namespace CollatzConjecture.SignedVisitorEntry
open Function
set_option maxHeartbeats 1500000

/-- The sign is encoded by a positive magnitude. Natural subtraction
    is exact on each odd departure constructed below. -/
def S (D v : ℕ) := if Even v then v / 2 else (3*v-D) / 2

def Trace (D z n M N : ℕ) : Prop :=
  (S D)^[n] N = M ∧ (∀ i, i ≤ n → 0 < (S D)^[i] N) ∧
  (∀ i, i < n → (S D)^[i] N % 2 = shortcutStep^[i] z % 2)

variable {D z n M N : ℕ}

/-- Lift a single step without subtracting a larger magnitude. -/
private theorem previous (odd : D%2=1) (z : ℕ) {u w : ℕ} (p : 0 < u)
    (e : D*shortcutStep z + u = (if Even z then 1 else 3)*w) :
    ∃ v, 0 < v ∧ D*z+v=2*w ∧ S D v = u ∧ v%2=z%2 := by
  by_cases h : Even z
  · rw [ite_eq_left h,one_mul] at e
    have dz : D*z = 2*(D*shortcutStep z) := by
      rw [mul_left_comm 2 D, show 2*shortcutStep z=z by
        rw [shortcutStep, ite_eq_left h]
        rw [Nat.even_iff] at h
        omega]
    rw [Nat.even_iff] at h
    refine ⟨2*u, by omega, by omega, ?_, by omega⟩
    rw [S, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  · rw [ite_eq_right h] at e
    have dz : 2*(D*shortcutStep z) = 3*(D*z)+D := by
      rw [mul_left_comm 2 D, show 2*shortcutStep z=3*z+1 by
        rw [shortcutStep, ite_eq_right h]
        rw [Nat.even_iff] at h
        omega]
      ring
    rw [Nat.even_iff] at h
    have eq : 3*((2*u+D)/3)=2*u+D := by omega
    refine ⟨(2*u+D)/3, by omega, by omega, ?_, by omega⟩
    rw [S, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega

private theorem extend (h : Trace D (shortcutStep z) n M N) {v : ℕ}
    (p : 0 < v) (back : S D v=N) (same : v%2=z%2) : Trace D z (n+1) M v := by
  refine ⟨?_,?_,?_⟩
  · rw [iterate_succ_apply,back,h.1]
  · rintro (_|i) hi
    · exact p
    rw [iterate_succ_apply,back]
    exact h.2.1 i (by omega)
  · rintro (_|i) hi
    · exact same
    rw [iterate_succ_apply,iterate_succ_apply,back]
    exact h.2.2 i (by omega)

/-- The terminal sum is the input to the backward recursion.
    Keep its quotient separate to make every odd division exact. -/
private theorem by_quotient (odd : D%2=1) (p : 0 < M) {w : ℕ}
    (target : D*shortcutStep^[n] z+M = 3^shortcutOddCount n z*w) :
    ∃ N, D*z+N=2^n*w ∧ Trace D z n M N := by
  induction n generalizing z w with
  | zero =>
    simp only [iterate_zero_apply,shortcutOddCount,pow_zero,one_mul] at target
    exact ⟨M,by simpa using target, rfl, fun i h => by
      have : i=0 := by omega
      subst i
      exact p, fun i h => by omega⟩
  | succ n ih =>
    rw [iterate_succ_apply,shortcutOddCount,pow_add,mul_assoc] at target
    obtain ⟨u,eq,t⟩ := ih target
    have scaled : D*shortcutStep z + u = (if Even z then 1 else 3)*(2^n*w) := by
      rw [eq]
      split <;> simp
      ring
    obtain ⟨v,pv,start,step,bit⟩ := previous odd z (t.2.1 0 (Nat.zero_le n)) scaled
    exact ⟨v, by rw [start,pow_succ]; ring, extend t pv step bit⟩

theorem pullback (odd : D%2=1) (p : 0 < M)
    (div : 3^shortcutOddCount n z ∣ D*shortcutStep^[n] z+M) :
    ∃ N, 0 < N ∧ 3^shortcutOddCount n z*(D*z+N) =
      2^n*(D*shortcutStep^[n] z+M) ∧ Trace D z n M N := by
  obtain ⟨w,hw⟩ := div
  obtain ⟨v,eq,t⟩ := by_quotient odd p hw
  exact ⟨v,t.2.1 0 (Nat.zero_le n),by rw [eq,hw]; ring,t⟩

section Entry
variable {α : Type*} {f : α → α} {a m : α} {k : ℕ}

/-- If one arrives from a different predecessor, then no earlier
    point was periodic, even if the exhibited period is not minimal. -/
theorem first_entry (hn : 0 < n) (hit : f^[n] a = m)
    (cycle : IsPeriodicPt f (k+1) m)
    (different : f^[n-1] a ≠ f^[k] m) :
    ∀ i, i < n → f^[i] a ∉ periodicPts f := by
  intro i hi early
  obtain ⟨p,hp,per⟩ := mem_periodicPts.mp early
  have later := per.apply_iterate (n-1-i)
  rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ n-1)] at later
  have edge : f (f^[n-1] a) = m := by
    rw [← iterate_succ_apply' f (n-1) a, show (n-1).succ=n by omega, hit]
  have last : IsPeriodicPt f (k+1) (f^[n-1] a) := by
    apply isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate
      (n:=1) (mk_mem_periodicPts hp later)
    rw [iterate_one,edge]
    exact cycle
  change f^[k+1] (f^[n-1] a) = f^[n-1] a at last
  rw [iterate_succ_apply,edge] at last
  exact different last.symm

theorem distinct (early : ∀ i, i < n → f^[i] a ∉ periodicPts f)
    {i j : ℕ} (lt : i < j) (endj : j ≤ n) : f^[i] a ≠ f^[j] a := by
  intro same
  apply early i (lt.trans_le endj)
  apply mk_mem_periodicPts (show 0 < j-i by omega)
  change f^[j-i] (f^[i] a) = f^[i] a
  rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, same]

theorem until_entry (early : ∀ i, i < n → f^[i] a ∉ periodicPts f) :
    Set.InjOn (fun i => f^[i] a) (Set.Iic n) := by
  intro i hi j hj e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (distinct early lt hj e).elim
  · exact eq
  · exact (distinct early gt hi e.symm).elim

/-- Any fixed delay preserves distinctness up to the arrival date.
    This is the image-counting input for a dyadic shell. -/
theorem delayed (before : ∀ i, i < n → f^[i] a ∉ periodicPts f)
    {i j r : ℕ} (lt : i < j) (endj : j+r ≤ n) :
    f^[r] (f^[i] a) ≠ f^[r] (f^[j] a) := by
  rw [← iterate_add_apply, ← iterate_add_apply]
  exact distinct before (by omega) (by omega)

/-- For fixed start and map the date of first entry is unique. -/
theorem entry_unique (before : ∀ i, i < n → f^[i] a ∉ periodicPts f)
    (arrive : f^[n] a ∈ periodicPts f)
    (before' : ∀ i, i < k → f^[i] a ∉ periodicPts f)
    (arrive' : f^[k] a ∈ periodicPts f) : n = k := by
  exact le_antisymm (le_of_not_gt (fun h => before k h arrive'))
    (le_of_not_gt (fun h => before' n h arrive))

end Entry

theorem Trace.first {k : ℕ} (t : Trace D z n M N) (hn : 0 < n)
    (cycle : IsPeriodicPt (S D) (k+1) M)
    (off : shortcutStep^[n-1] z % 2 ≠ (S D)^[k] M % 2) :
    ∀ i, i < n → (S D)^[i] N ∉ periodicPts (S D) := by
  apply first_entry hn t.1 cycle
  intro e
  apply off
  rw [← t.2.2 (n-1) (by omega), e]

/-- Signed first entry with the original odd count and no clock bound. -/
theorem off_cycle {k : ℕ} (odd : D%2=1) (p : 0 < M) (hn : 0 < n)
    (div : 3^shortcutOddCount n z ∣ D*shortcutStep^[n] z+M)
    (cycle : IsPeriodicPt (S D) (k+1) M)
    (off : shortcutStep^[n-1] z % 2 ≠ (S D)^[k] M % 2) :
    ∃ N, 0 < N ∧ 3^shortcutOddCount n z*(D*z+N) =
      2^n*(D*shortcutStep^[n] z+M) ∧ Trace D z n M N ∧
      (∀ i, i < n → (S D)^[i] N ∉ periodicPts (S D)) ∧
      Set.InjOn (fun i => (S D)^[i] N) (Set.Iic n) := by
  obtain ⟨v,pv,eq,t⟩ := pullback odd p div
  have h := t.first hn cycle off
  exact ⟨v,pv,eq,t,h,until_entry h⟩

#print axioms pullback
#print axioms first_entry
#print axioms delayed
#print axioms entry_unique
#print axioms off_cycle
end CollatzConjecture.SignedVisitorEntry
