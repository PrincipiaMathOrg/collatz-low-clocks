import Collatz.Community.Ledger.SharedBitKernelCore

/- Least-a gate stock inequality (lean-8cf5e0562693), staged core.
   NOT established: owner/donor unmarked old=Kstock instantiation,
   terminal ticket interval verification, or budget composition.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.LeastGateStockCore

/-- A marked gate c below 0.351 a is strictly below a (for a > 0). -/
theorem gate_lt {a c : ℚ} (ha : 0 < a) (h : c < 351 / 1000 * a) : c < a := by
  linarith

/-- The residual a - c exceeds 0.649 a. -/
theorem residual_gt {a c : ℚ} (h : c < 351 / 1000 * a) :
    649 / 1000 * a < a - c := by linarith

/-- Integer form: 1000 c < 351 a implies c < a for a > 0. -/
theorem gate_lt_nat {a c : ℕ} (_ha : 0 < a) (h : 1000 * c < 351 * a) : c < a := by
  by_contra hc
  push Not at hc
  have : 1000 * a ≤ 1000 * c := by exact Nat.mul_le_mul_left 1000 hc
  omega

/-- Stock/contact interval: a move is possible iff the terminal ticket
    lies in the stock interval [lo, hi]; abstract interface. -/
def movePossible (lo hi ticket : ℚ) : Prop := lo ≤ ticket ∧ ticket ≤ hi

theorem movePossible_mono {lo hi ticket hi' : ℚ} (h : movePossible lo hi ticket)
    (hhi : hi ≤ hi') : movePossible lo hi' ticket :=
  ⟨h.1, le_trans h.2 hhi⟩

theorem not_movePossible_of_lt {lo hi ticket : ℚ} (h : ticket < lo) :
    ¬ movePossible lo hi ticket := fun hm => absurd hm.1 (not_le.mpr h)

theorem not_movePossible_of_gt {lo hi ticket : ℚ} (h : hi < ticket) :
    ¬ movePossible lo hi ticket := fun hm => absurd hm.2 (not_le.mpr h)

/-- Least nonreaching element: if a is the least element of a nonempty
    set S of naturals, every smaller natural is outside S. -/
theorem least_minimal {S : Set ℕ} {a : ℕ} (_ha : a ∈ S)
    (hmin : ∀ b ∈ S, a ≤ b) : ∀ b < a, b ∉ S := by
  intro b hb hbS
  exact absurd (hmin b hbS) (not_le.mpr hb)

/-- Existence of a least element in a nonempty set of naturals. -/
theorem exists_least {S : Set ℕ} (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, a ≤ b := by
  classical
  obtain ⟨a, ha⟩ := hne
  exact ⟨Nat.find ⟨a, ha⟩, Nat.find_spec ⟨a, ha⟩,
    fun b hb => Nat.find_min' ⟨a, ha⟩ hb⟩

/-- Combined staged statement: a least nonreaching a with a marked gate
    c < 0.351 a has c < a, so c is outside the nonreaching set; i.e. the
    gate reaches. The hypotheses are explicit and unproved here. -/
theorem gate_reaches {S : Set ℕ} {a c : ℕ} (ha : 0 < a) (haS : a ∈ S)
    (hmin : ∀ b ∈ S, a ≤ b) (hgate : 1000 * c < 351 * a) : c ∉ S :=
  least_minimal haS hmin c (gate_lt_nat ha hgate)

end CollatzConjecture.LeastGateStockCore
