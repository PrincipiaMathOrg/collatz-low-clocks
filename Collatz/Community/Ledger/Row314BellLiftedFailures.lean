import Collatz.Community.Ledger.Row314MeetingKernelSupport

namespace CollatzConjecture.Row314BellLiftedFailures

open CoefficientForms (Joined shortcut upper)
open Row314MeetingKernelSupport (Connected allowed ThreeSupport SparseSupport)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Guard parent)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem doublePath (admit : Nat → Prop) (x : Nat) : Joined admit (2*x) x := by
  have eq : shortcut (2*x) = x := by
    unfold shortcut
    split <;> omega
  simpa only [eq] using (Joined.step (allow := admit) (2*x))

private theorem copyPath (admit : Nat → Prop) (j x : Nat) : Joined admit (4^j*x) x := by
  induction j with
  | zero =>
    simpa only [Nat.pow_zero, Nat.one_mul] using (show CoefficientForms.Joined admit x x from .refl x)
  | succ j ih =>
    have e : 4^(j+1)*x = 2*(2*(4^j*x)) := by
      rw [Nat.pow_succ]
      rw [Nat.mul_right_comm (4^j) 4 x]
      omega
    rw [e]
    exact ((doublePath admit _).trans (doublePath admit _)).trans ih

/-- Both lifted endpoints take ordinary even steps to the original endpoints. -/
theorem copied_iff (admit : Nat → Prop) (j x y : Nat) :
    Joined admit (4^j*x) (4^j*y) ↔ Joined admit x y := by
  have l := copyPath admit j x
  have r := copyPath admit j y
  exact ⟨fun h => (l.symm.trans h).trans r, fun h => (l.trans h).trans r.symm⟩

/-- The price reference is always the physical buyer b. The upper endpoint
is the scaled original upper endpoint, including its constant term. -/
def Lifted (request : Nat → Prop) (W : Nat → Nat) (m : Nat) : Prop :=
  ∃ b j : Nat, 0 < b ∧ request b ∧ m = 4^j*b ∧
    ¬Joined (allowed W b) m (4^j*upper b)

private theorem larger (n : Nat) : n < 4^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ 4 (n+1)]
    omega

/-- Even one original disconnection produces unbounded lifted degrees. -/
theorem bounded_iff (request : Nat → Prop) (W : Nat → Nat) :
    (∃ N : Nat, ∀ m, N < m → ¬Lifted request W m) ↔
    ∀ b, 0 < b → request b → Connected W b := by
  constructor
  · rintro ⟨N, bound⟩ b hb needed
    apply Classical.byContradiction
    intro bad
    have large : N < 4^(N+1)*b :=
      Nat.lt_of_lt_of_le (larger N) (Nat.le_mul_of_pos_right _ hb)
    exact bound _ large ⟨b, N+1, hb, needed, rfl,
      fun hit => bad ((copied_iff _ _ _ _).mp hit)⟩
  · intro all
    refine ⟨0, ?_⟩
    rintro _ _ ⟨b, j, hb, needed, rfl, bad⟩
    exact bad ((copied_iff _ _ _ _).mpr (all b hb needed))

/-- Physical bases of valuation one cannot share a lifted degree. -/
theorem unique_base {b c : Nat} (hb : b%4=2) (hc : c%4=2) (i j : Nat)
    (same : 4^i*b = 4^j*c) : i = j ∧ b = c := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using same
    | succ j =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm (4^j) 4 c] at same
      omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_right_comm (4^i) 4 b] at same
      omega
    | succ j =>
      rw [Nat.pow_succ 4 i, Nat.pow_succ 4 j, Nat.mul_right_comm (4^i) 4 b,
        Nat.mul_right_comm (4^j) 4 c] at same
      obtain ⟨ij, bc⟩ := ih j (by omega)
      exact ⟨congrArg Nat.succ ij, bc⟩

def threeRequest (b : Nat) : Prop :=
  ∃ h : Nat, b = parent h ∧ Guard h ∧ Callback h ∧
    ¬Row314PaidCrossed.PaidCrossed weight h ∧ ¬Row314BatchSeedCriterion.Covered h

def sparseRequest (b : Nat) : Prop :=
  TriplingMersenneSupport.S b ∧ TriplingFullHorizonResidual.Residual4 b

theorem three : (∃ N : Nat, ∀ m, N < m → ¬Lifted threeRequest weight m) ↔
    ThreeSupport := by
  rw [bounded_iff]
  constructor
  · intro all h guard cb unpaid uncov
    exact all (parent h) (by unfold parent; omega) ⟨h, rfl, guard, cb, unpaid, uncov⟩
  · rintro all _ _ ⟨h, rfl, guard, cb, unpaid, uncov⟩
    exact all h guard cb unpaid uncov

theorem sparse : (∃ N : Nat, ∀ m, N < m → ¬Lifted sparseRequest OneFamilyChainEndToEnd.V m) ↔
    ∀ n, 0 < n → ReachesOne n := by
  rw [bounded_iff, ← Row314MeetingKernelSupport.sparse_iff_collatz]
  constructor
  · intro all b hb src residual
    exact all b hb ⟨src, residual⟩
  · intro all b hb needed
    exact all b hb needed.1 needed.2

#print axioms copied_iff
#print axioms bounded_iff
#print axioms unique_base
#print axioms three
#print axioms sparse

end CollatzConjecture.Row314BellLiftedFailures
