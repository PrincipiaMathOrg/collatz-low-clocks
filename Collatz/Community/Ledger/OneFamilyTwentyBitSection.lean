import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.TriplingOneFamilyEvenMergers

namespace CollatzConjecture.OneFamilyTwentyBitSection
open Function
open OneFamilyChainEndToEnd (V label_iterate S_mod_nine)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open TriplingMersenneSupport (S)
open TriplingOneFamilyEvenMergers (iter derivative factor affine_iter)
open TriplingProfile214 (stepN stepN_eq)

/-- Number of odd inputs in the first d shortcut steps starting at x. -/
def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => if x%2=0 then oddSteps d (stepN x) else oddSteps d (stepN x)+1

theorem derivative_eq_pow (d x : ℕ) : derivative d x = 3^(oddSteps d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    by_cases p : x%2=0 <;> simp [derivative, factor, oddSteps, ih, p, pow_succ]

private theorem iter_eq (d x : ℕ) : iter d x = shortcutStep^[d] x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [iter, ih, stepN_eq, iterate_succ_apply]

/-- Exact physical terminal value on a d-bit cylinder. -/
theorem affine_terminal (d r y : ℕ) :
    shortcutStep^[d] (2^d*y+r) = 3^(oddSteps d r)*y + shortcutStep^[d] r := by
  calc
    _ = iter d (r+2^d*1*y) := by rw [iter_eq, Nat.mul_one, Nat.add_comm]
    _ = iter d r+derivative d r*1*y := affine_iter d r 1 y
    _ = _ := by rw [iter_eq, derivative_eq_pow, Nat.mul_one, Nat.add_comm]

/-- The quotient is positive and fits the original Sparse interval tariff. -/
theorem quotient_price {m b : ℕ} (hm : 1048576 ≤ m) (cap : m ≤ 4*b-1) :
    0 < m/1048576 ∧ 196609*(m/1048576) < b := by
  omega

/-- Every genuinely Sparse earlier c has its original rank, even when b is outside S. -/
theorem paid_quotient {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m b : ℕ} (hm : 1048576 ≤ m) (cap : m ≤ 4*b-1)
    (below : TriplingAgreementBelowWith V P b) : P (m/1048576) ↔ P 1 := by
  obtain ⟨pos, paid⟩ := quotient_price hm cap
  have floor : b ≤ V b := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have earlier (c : ℕ) (pc : 0 < c) (hc : S c) (lt : c < b) : Q P c := by
    apply below c pc (S_mod_nine hc)
    rw [show V c = c from rank_at_sparse hc]
    exact lt.trans_le floor
  exact OriginalSparseFirstFailure.paid_of_earlier inv earlier pos paid.le

/-- A comparison between the physical terminal and its quotient grounds the original m. -/
theorem paid_of_meeting_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m b : ℕ} (hm : 1048576 ≤ m) (cap : m ≤ 4*b-1)
    (below : TriplingAgreementBelowWith V P b)
    (connection : P (shortcutStep^[20] m) ↔ P (m/1048576)) : P m ↔ P 1 :=
  (label_iterate inv 20 m).trans (connection.trans (paid_quotient inv hm cap below))

private def stateAt (d r : ℕ) : ℕ × ℕ := (oddSteps d r, shortcutStep^[d] r)

def state (r : ℕ) : ℕ × ℕ := stateAt 20 r

/-- The actual image of all binary residues, including residue 2^20-1. -/
def states : Set (ℕ × ℕ) := Set.range (fun r : Fin 1048576 => state r.val)

private theorem terminal_at_depth (d m : ℕ) :
    shortcutStep^[d] m = 3^(stateAt d (m%(2^d))).1*(m/(2^d))+(stateAt d (m%(2^d))).2 := by
  have eq : 2^d*(m/(2^d))+m%(2^d)=m :=
    (Nat.add_comm _ _).trans (Nat.mod_add_div m (2^d))
  have physical := affine_terminal d (m%(2^d)) (m/(2^d))
  exact (congrArg (fun x => shortcutStep^[d] x) eq).symm.trans physical

/-- Every original m uses the state of its own low twenty bits. -/
theorem terminal_state (m : ℕ) :
    shortcutStep^[20] m =
      3^(state (m%1048576)).1*(m/1048576)+(state (m%1048576)).2 := by
  simpa only [state, show (2 : ℕ)^20=1048576 by decide] using terminal_at_depth 20 m

/-- Coverage is conditional on the normalized label pairs at the original buyer. -/
theorem coverage {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m b : ℕ} (hm : 1048576 ≤ m) (cap : m ≤ 4*b-1)
    (below : TriplingAgreementBelowWith V P b)
    (connections : ∀ s ∈ states, P (3^s.1*(m/1048576)+s.2) ↔ P (m/1048576)) :
    P m ↔ P 1 := by
  apply paid_of_meeting_labels inv hm cap below
  rw [terminal_state]
  apply connections
  exact ⟨⟨m%1048576, Nat.mod_lt _ (by decide)⟩, rfl⟩

#print axioms derivative_eq_pow
#print axioms affine_terminal
#print axioms quotient_price
#print axioms paid_quotient
#print axioms paid_of_meeting_labels
#print axioms terminal_state
#print axioms coverage
end CollatzConjecture.OneFamilyTwentyBitSection
