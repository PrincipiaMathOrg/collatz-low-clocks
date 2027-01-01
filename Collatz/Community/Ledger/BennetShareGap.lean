import Mathlib

/-!
Bennet two-window share/gap decomposition (lean-2260cf4927c1,
source n-6f1ed6fc13).  Abstract finite-sum identity: the change
in the share-weighted gap total splits exactly into a share
term evaluated at the average gap and a gap term evaluated at
the average share.  No hypotheses beyond real-valued shares
and gaps on a finite index set.
-/

namespace Collatz.Community.Ledger.BennetShareGap

open Finset

/-- Pointwise Bennet identity for one channel. -/
theorem bennet_pointwise (s s' g g' : Real) :
    s' * g' - s * g
      = (s' - s) * (g + g') / 2 + (g' - g) * (s + s') / 2 := by
  ring

/-- Finite-sum Bennet two-window share/gap decomposition. -/
theorem bennet_share_gap {ι : Type*} (t : Finset ι)
    (S S' G G' : ι → Real) :
    (∑ i ∈ t, S' i * G' i) - (∑ i ∈ t, S i * G i)
      = (∑ i ∈ t, (S' i - S i) * (G i + G' i) / 2)
        + (∑ i ∈ t, (G' i - G i) * (S i + S' i) / 2) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Share term alone, when gaps are unchanged. -/
theorem bennet_share_only {ι : Type*} (t : Finset ι)
    (S S' G : ι → Real) :
    (∑ i ∈ t, S' i * G i) - (∑ i ∈ t, S i * G i)
      = ∑ i ∈ t, (S' i - S i) * G i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Gap term alone, when shares are unchanged. -/
theorem bennet_gap_only {ι : Type*} (t : Finset ι)
    (S G G' : ι → Real) :
    (∑ i ∈ t, S i * G' i) - (∑ i ∈ t, S i * G i)
      = ∑ i ∈ t, (G' i - G i) * S i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Collatz.Community.Ledger.BennetShareGap
