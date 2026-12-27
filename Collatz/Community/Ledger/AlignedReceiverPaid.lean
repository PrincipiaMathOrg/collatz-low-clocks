import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Paid purchase through a 317-to-4 meeting (generic label argument of n-da3d922ac8)

`paid`: if `B` and a smaller helper `D` are both in the paper's sparse set `S`, both
lower arms are cheap (`196609 * T^[i] B ≤ B`, `196609 * T^[j] D ≤ B`) and the upper arms
meet (`T^[m] (9B-1) = T^[n] (9D-1)`), then the original strict Below at `B` gives `Q P B`.
`paid_of_row_zero` replaces `S D` by the row-zero survival test via
`TriplingMersenneSupport.sparse_of_row_zero`. The family-specific numerical premises
are separate parts (lean-ec4b114e18b7, lean-638f9be87da8).
-/

namespace CollatzConjecture.AlignedReceiverPaid
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyChainEndToEnd

theorem iter_pos {x : ℕ} (hx : 0 < x) : ∀ k, 0 < shortcutStep^[k] x
  | 0 => hx
  | k+1 => by
    rw [Function.iterate_succ_apply']
    exact shortcutStep_pos (iter_pos hx k)

theorem paid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B D i j m n : ℕ} (hB : S B) (hD : S D) (pD : 0 < D) (lt : D < B)
    (below : TriplingAgreementBelowWith V P B)
    (bLow : 196609 * shortcutStep^[i] B ≤ B)
    (dLow : 196609 * shortcutStep^[j] D ≤ B)
    (meet : shortcutStep^[m] (9*B-1) = shortcutStep^[n] (9*D-1)) :
    Q P B := by
  have vb : V B = B := rank_at_sparse hB
  have vd : V D = D := rank_at_sparse hD
  have buy : Q P D := by
    apply below D pD (S_mod_nine hD)
    rw [vd, vb]
    exact lt
  have low (x k : ℕ) (px : 0 < x) (cost : 196609 * shortcutStep^[k] x ≤ B) :
      P x ↔ P 1 := by
    apply (label_iterate hp k x).trans
    exact interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below
      (iter_pos px k) (cost.trans vb.symm.le)
  have upper : P (9*D-1) ↔ P (9*B-1) := by
    rw [label_iterate hp n (9*D-1), label_iterate hp m (9*B-1), meet]
  exact (low B i (pD.trans lt) bLow).trans
    ((low D j pD dLow).symm.trans (buy.trans upper))

/-- Same, with the helper's membership in `S` from its row-zero source surviving. -/
theorem paid_of_row_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B D i j m n : ℕ} (hB : S B) (lower : 154 ≤ D) (profile : D % 144 = 10)
    (live : drops (4*D-1) (Nat.size (4*D-1)) (4*D-1) = false) (lt : D < B)
    (below : TriplingAgreementBelowWith V P B)
    (bLow : 196609 * shortcutStep^[i] B ≤ B)
    (dLow : 196609 * shortcutStep^[j] D ≤ B)
    (meet : shortcutStep^[m] (9*B-1) = shortcutStep^[n] (9*D-1)) :
    Q P B :=
  paid hp hB (sparse_of_row_zero D profile lower live) (by omega) lt below bLow dLow meet

/-- `Q` is not trivially true: it fails for the label `(· = 1)` at `1`. -/
theorem Q_not_trivial : ¬ Q (fun x => x = 1) 1 := by
  simp [Q]

end CollatzConjecture.AlignedReceiverPaid

#print axioms CollatzConjecture.AlignedReceiverPaid.paid
#print axioms CollatzConjecture.AlignedReceiverPaid.paid_of_row_zero
