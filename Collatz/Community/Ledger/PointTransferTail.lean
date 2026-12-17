-- PointTransferTail.lean
-- Lemmas C and D of lean-5767e2115f2d (per-h certificates, n-c99fc1b133;
-- worker analysis n-383440b68b, invariant definitions n-f26d9c7af2 §1).
--
-- Lemma C (transfer): if c meets B on both arms under the shortcut map
-- (T^p c = T^q B and T^r (9c-1) = T^u (9B-1)), Q P c holds (supplied by
-- Below at any rank W with W c < W B), and P is T-invariant, then Q P B.
-- Specializations: at W = Row314ResidualBuyerRank.rank with B = parent h,
-- and as a Row314ResidualBuyerRank.Purchased certificate for parent h.
--
-- Lemma D (tail invariant, formalizable core): a meet propagates to all
-- larger clocks (meet_iterate); the odd-count difference between the two
-- arms is frozen past a meet, independent of the large level
-- (oddDiff_frozen); in a period-2 tail each arm gains exactly one odd
-- step per two steps, so the single-arm count satisfies
-- oddCount x (k+2) = oddCount x k + 1 (oddCount_tail_two), and the doubled
-- invariant alpha2 x t = 2*oddCount x t - t (n-f26d9c7af2: 2*alpha(x)) is
-- unchanged by tail advances of two (alpha2_tail) and has the parity of t
-- (alpha2_parity).
--
-- Lemma E (ratio cap C/B <= 434; s <= 217 => delta in [-6,7], eps in
-- [-4,4]) is NOT formalized here: the equations defining the family-tracked
-- parameters (k, s, a, z, delta, eps) and C, B from them occur only in
-- worker computation (n-383440b68b), not in landed Lean or the cited notes.
-- Formalizing E needs that parametrization stated as an explicit Lean
-- definition first; no definition was invented here.
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.ThreeLowPairRank

namespace CollatzConjecture.PointTransferTail

open ThreeLowPairRank (Q)
open Row314CommonRank (parent Below)

private theorem iterate_succ_apply_self (f : ℕ → ℕ) (k x : ℕ) :
    f^[k + 1] x = f (f^[k] x) := by
  rw [show k + 1 = 1 + k by omega, Function.iterate_add_apply, Function.iterate_one]

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply_self]
    exact ih.trans (inv _)

private theorem meet_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b p q : ℕ} (meet : shortcutStep^[p] a = shortcutStep^[q] b) : P a ↔ P b :=
  (label_iterate inv p a).trans ((meet ▸ label_iterate inv q b).symm)

/-- Lemma C, general rank W: both-arm point meets transfer Q from c to B. -/
theorem transfer_C {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {c B p q r u : ℕ}
    (cp : 0 < c) (cr : c % 9 = 1) (lt : W c < W B)
    (hlow : shortcutStep^[p] c = shortcutStep^[q] B)
    (hup : shortcutStep^[r] (9 * c - 1) = shortcutStep^[u] (9 * B - 1))
    (below : Below W P B) : Q P B :=
  (meet_labels inv hlow.symm).trans
    ((below c cp cr lt).trans (meet_labels inv hup))

/-- Lemma C at the residual-buyer rank, buyer B = parent h. -/
theorem transfer_C_at_rank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c h p q r u : ℕ}
    (cp : 0 < c) (cr : c % 9 = 1)
    (lt : Row314ResidualBuyerRank.rank c < Row314ResidualBuyerRank.rank (parent h))
    (hlow : shortcutStep^[p] c = shortcutStep^[q] (parent h))
    (hup : shortcutStep^[r] (9 * c - 1) = shortcutStep^[u] (9 * parent h - 1))
    (below : Below Row314ResidualBuyerRank.rank P (parent h)) : Q P (parent h) :=
  transfer_C inv cp cr lt hlow hup below

/-- Lemma C as a Purchased certificate for parent h at the residual rank:
    both-arm meets plus rank c < rank (parent h) give, for every
    T-invariant P, Q P c -> Q P (parent h). -/
theorem purchased_of_meets {c h p q r u : ℕ}
    (cp : 0 < c) (cr : c % 9 = 1)
    (ext : ¬ Row314ExternalBudget.rank c < Row314ExternalBudget.rank (parent h))
    (lt : Row314ResidualBuyerRank.rank c < Row314ResidualBuyerRank.rank (parent h))
    (hlow : shortcutStep^[p] c = shortcutStep^[q] (parent h))
    (hup : shortcutStep^[r] (9 * c - 1) = shortcutStep^[u] (9 * parent h - 1)) :
    Row314ResidualBuyerRank.Purchased (parent h) := by
  refine ⟨c, cp, cr, ext, lt, ?_⟩
  intro P inv hQc
  exact (meet_labels inv hlow.symm).trans (hQc.trans (meet_labels inv hup))

/-- Lemma D, propagation: a meet at clocks (p, q) persists at (p+L, q+L). -/
theorem meet_iterate {C B p q : ℕ} (meet : shortcutStep^[p] C = shortcutStep^[q] B)
    (L : ℕ) : shortcutStep^[p + L] C = shortcutStep^[q + L] B := by
  rw [Nat.add_comm p L, Nat.add_comm q L, Function.iterate_add_apply,
    Function.iterate_add_apply, meet]

/-- Odd-step indicator. -/
def oddInd (n : ℕ) : ℕ := if Odd n then 1 else 0

/-- Number of odd iterates among T^0 x, ..., T^(k-1) x. -/
def oddCount (x k : ℕ) : ℕ :=
  Finset.sum (Finset.range k) (fun i => oddInd (shortcutStep^[i] x))

theorem oddCount_succ (x k : ℕ) :
    oddCount x (k + 1) = oddCount x k + oddInd (shortcutStep^[k] x) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

theorem oddInd_of_odd {n : ℕ} (h : Odd n) : oddInd n = 1 := if_pos h

theorem oddInd_of_not_odd {n : ℕ} (h : ¬ Odd n) : oddInd n = 0 := if_neg h

/-- Lemma D, frozen difference: past a meet, the odd-count difference
    between the C-arm and the B-arm is independent of the large level L. -/
theorem oddDiff_frozen {C B p q : ℕ} (meet : shortcutStep^[p] C = shortcutStep^[q] B)
    (L : ℕ) :
    (oddCount C (p + L) : ℤ) - (oddCount B (q + L) : ℤ) =
      (oddCount C p : ℤ) - (oddCount B q : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hC : p + (L + 1) = (p + L) + 1 := by omega
    have hB : q + (L + 1) = (q + L) + 1 := by omega
    rw [hC, hB, oddCount_succ, oddCount_succ]
    have hmeet : shortcutStep^[p + L] C = shortcutStep^[q + L] B := meet_iterate meet L
    rw [hmeet]
    have ih' : (oddCount C (p + L) : ℤ) - (oddCount B (q + L) : ℤ) =
        (oddCount C p : ℤ) - (oddCount B q : ℤ) := ih
    push_cast
    linarith

/-- Lemma D, tail step: in a period-2 tail (odd, even, back to start) the
    odd count gains exactly one over two steps: D(delta+2) = D(delta)+1
    for the single-arm count at a tail clock. -/
theorem oddCount_tail_two {x k z : ℕ} (hz : shortcutStep^[k] x = z)
    (hodd : Odd z) (heven : ¬ Odd (shortcutStep z)) :
    oddCount x (k + 2) = oddCount x k + 1 := by
  rw [show k + 2 = (k + 1) + 1 by omega, oddCount_succ, oddCount_succ, hz,
    iterate_succ_apply_self, hz, oddInd_of_odd hodd, oddInd_of_not_odd heven]

/-- Doubled orbit invariant A(x) = 2*o(x) - t(x) at clock t
    (n-f26d9c7af2 §1: A(x) = 2*alpha(x), of parity t(x) mod 2). -/
def alpha2 (x t : ℕ) : ℤ := 2 * (oddCount x t : ℤ) - (t : ℤ)

theorem alpha2_parity (x t : ℕ) :
    alpha2 x t = (t : ℤ) + 2 * ((oddCount x t : ℤ) - (t : ℤ)) := by
  unfold alpha2
  ring

/-- Lemma D, tail invariance of alpha2: advancing the clock by two inside
    a period-2 tail leaves the doubled invariant unchanged. -/
theorem alpha2_tail {x k z : ℕ} (hz : shortcutStep^[k] x = z)
    (hodd : Odd z) (heven : ¬ Odd (shortcutStep z)) :
    alpha2 x (k + 2) = alpha2 x k := by
  unfold alpha2
  rw [oddCount_tail_two hz hodd heven]
  push_cast
  ring

theorem shortcutStep_one : shortcutStep 1 = 2 := by decide

theorem shortcutStep_two : shortcutStep 2 = 1 := by decide

/-- Concrete period-2 tail at z = 1. -/
theorem oddCount_tail_two_at_one {x k : ℕ} (hz : shortcutStep^[k] x = 1) :
    oddCount x (k + 2) = oddCount x k + 1 :=
  oddCount_tail_two hz (by decide) (by rw [shortcutStep_one]; decide)

theorem alpha2_tail_at_one {x k : ℕ} (hz : shortcutStep^[k] x = 1) :
    alpha2 x (k + 2) = alpha2 x k :=
  alpha2_tail hz (by decide) (by rw [shortcutStep_one]; decide)

#print axioms transfer_C
#print axioms purchased_of_meets
#print axioms oddDiff_frozen
#print axioms alpha2_tail_at_one

end CollatzConjecture.PointTransferTail
