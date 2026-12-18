import Mathlib

/-
Variable-word safe high-prefix cash refinement (abstract
integration core) for lean-bb844643bcc6.

Goal: for fixed safe high two-crest prefix and admissible first
crossing r, e, a0, choose s with j = r + s >= 36 + 2H for
H = a0 + e + 1 and a cofinal qualifying d; integrate
8K * 2^(j+H) < 3^j and X = -2^(-b) mod 3^j with the least-o binary
refinement, obtaining legal variable receiver y > 0 with
K * y < B and Q(B) for sufficiently large actual-S buyers.

Honest scope: notes n-e2b08a4df4, n-2fb76d3093, n-634aa2d732 and
OneFamilyStepBridge.labels_of_sparse_below are not reproduced in
the goal, so refinement/Q/StepOnS/congruence facts are explicit
hypotheses.  Arbitrary fixed-buyer and other height regimes stay
explicit parameters.  No StepOnS instance is proved here.
-/

namespace CollatzConjecture.VariableWordCashRefinement

/-- Height parameter `H = a0 + e + 1`. -/
def H (a0 e : ℕ) : ℕ := a0 + e + 1

theorem H_pos (a0 e : ℕ) : 0 < H a0 e := by unfold H; omega

/-- Choose `s` with `j = r + s >= 36 + 2H`. -/
theorem exists_s (r a0 e : ℕ) :
    ∃ s j : ℕ, j = r + s ∧ 36 + 2 * H a0 e ≤ j :=
  ⟨36 + 2 * H a0 e, r + (36 + 2 * H a0 e), rfl, by omega⟩

/-- Cofinal qualifying `d`: from a cofinality hypothesis, some
qualifying `d` above any bound. -/
theorem exists_cofinal {Qual : ℕ → Prop}
    (hcof : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ Qual d) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ Qual d := hcof N

/-- Cash inequality shape `8K * 2^(j+H) < 3^j` implies the weaker
`K * 2^(j+H) < 3^j` (for the receiver bound integration). -/
theorem cash_weaken {K j h : ℕ}
    (h8 : 8 * K * 2 ^ (j + h) < 3 ^ j) :
    K * 2 ^ (j + h) < 3 ^ j := by
  have hle : K * 2 ^ (j + h) ≤ 8 * K * 2 ^ (j + h) := by
    have : K * 2 ^ (j + h) ≤ 8 * (K * 2 ^ (j + h)) := by
      exact Nat.le_mul_of_pos_left _ (by norm_num)
    calc K * 2 ^ (j + h) ≤ 8 * (K * 2 ^ (j + h)) := this
      _ = 8 * K * 2 ^ (j + h) := by ring
  exact lt_of_le_of_lt hle h8

/-- Receiver bound: if `y <= 2^(j+H)`-scale bound gives
`K * y <= K * 2^(j+H)` and `3^j <= B`, cash gives `K * y < B`. -/
theorem receiver_bound {K y B j h : ℕ}
    (hy : K * y ≤ K * 2 ^ (j + h))
    (h8 : 8 * K * 2 ^ (j + h) < 3 ^ j)
    (hB : 3 ^ j ≤ B) : K * y < B :=
  lt_of_le_of_lt hy (lt_of_lt_of_le (cash_weaken h8) hB)

/-- Legal receiver package: `y > 0`, `K * y < B`, and `Q B`
(Q explicit). -/
def LegalReceiver (Q : ℕ → Prop) (K B y : ℕ) : Prop :=
  0 < y ∧ K * y < B ∧ Q B

/-- Integration shape: refinement hypothesis (least-o binary
refinement + congruence, explicit) supplying a positive receiver
with the scale bound, plus cash, yields a legal receiver. -/
theorem integrate {Q : ℕ → Prop} {K B j h : ℕ}
    (href : ∃ y : ℕ, 0 < y ∧ K * y ≤ K * 2 ^ (j + h) ∧ Q B)
    (h8 : 8 * K * 2 ^ (j + h) < 3 ^ j)
    (hB : 3 ^ j ≤ B) :
    ∃ y : ℕ, LegalReceiver Q K B y := by
  obtain ⟨y, hy0, hyb, hQ⟩ := href
  exact ⟨y, hy0, receiver_bound hyb h8 hB, hQ⟩

/-- Sufficiently-large buyer form: if integration holds for every
buyer `B >= B0` (explicit hypothesis), then every such buyer gets
a legal receiver.  Fixed-buyer coverage below `B0` is not claimed. -/
theorem integrate_large {Q : ℕ → Prop} {K B0 j h : ℕ}
    (href : ∀ B : ℕ, B0 ≤ B →
      ∃ y : ℕ, 0 < y ∧ K * y ≤ K * 2 ^ (j + h) ∧ Q B)
    (h8 : 8 * K * 2 ^ (j + h) < 3 ^ j)
    (hB : ∀ B : ℕ, B0 ≤ B → 3 ^ j ≤ B) :
    ∀ B : ℕ, B0 ≤ B → ∃ y : ℕ, LegalReceiver Q K B y :=
  fun B hBl => integrate (href B hBl) h8 (hB B hBl)

end CollatzConjecture.VariableWordCashRefinement
