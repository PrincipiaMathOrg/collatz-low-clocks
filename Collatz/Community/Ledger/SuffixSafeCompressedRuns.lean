import Collatz.Community.Ledger.SuffixSafeBandReturn
import Collatz.Community.Ledger.SuffixSafeFiniteCore

namespace CollatzConjecture.SuffixSafeWallet.CompressedRuns
open BandGate FiniteCore

/-- The smallest vertex visited, including both endpoints of the segment. -/
def minimum {x y : ℕ} : Walk x y → ℕ
  | .nil x => x
  | .cons (x:=x) _ tail => min x (minimum tail)

private theorem peak_join_zero {x y z : ℕ} (p : Walk x y) (q : Walk y z)
    (free : p.allBelow 1) : peak (join p q)=peak q := by
  induction p with
  | nil => rfl
  | cons d tail ih =>
    have zero : d.col.price=0 := Nat.lt_one_iff.mp free.1
    change max d.col.price (peak (join tail q))=peak q
    rw [zero,ih q free.2,Nat.zero_max]

private theorem cutoff_min {x y b : ℕ} :
    b<cutoff (min x y) ↔ b<cutoff x ∧ b<cutoff y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact ⟨fun q => ⟨q,q.trans_le (Nat.mul_le_mul_left _ h)⟩,And.left⟩
  · rw [min_eq_right h]
    exact ⟨fun q => ⟨q.trans_le (Nat.mul_le_mul_left _ h),q⟩,And.right⟩

/-- An ordinary segment of arbitrary length has a single exact affordability test. -/
theorem free_run {x y z : ℕ} (p : Walk x y) (q : Walk y z) (endPos : 0 < y)
    (free : p.allBelow 1) :
    (join p q).safe ↔ q.safe ∧ peak q < cutoff (minimum p) := by
  induction p with
  | nil =>
    change q.safe ↔ q.safe ∧ peak q < cutoff _
    exact ⟨fun h => ⟨h,(allBelow_iff_peak q (Nat.mul_pos (by decide) endPos)).mp
      (q.allBelow_of_safe h)⟩,And.left⟩
  | cons d tail ih =>
    change (Walk.cons d (join tail q)).safe ↔ q.safe ∧ peak q < cutoff (min _ (minimum tail))
    rw [safe_prepend_iff,ih q endPos free.2,peak_join_zero tail q free.2,cutoff_min]
    have zero : d.col.price=0 := Nat.lt_one_iff.mp free.1
    rw [zero,Nat.zero_max]
    tauto

private theorem bucket_lt (p v : ℕ) : p/196609 < v ↔ p < cutoff v := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 196609)]
  simp [cutoff,Nat.mul_comm]

/-- All cutoffs are integer multiples of 196609. The quotient of the suffix peak
is enough for every ordinary segment and for the next gate. -/
theorem free_run_bucket {x y z : ℕ} (p : Walk x y) (q : Walk y z) (endPos : 0 < y)
    (free : p.allBelow 1) :
    (join p q).safe ↔ q.safe ∧ peak q / 196609 < minimum p := by
  rw [free_run p q endPos free,bucket_lt]

theorem prepend_bucket {x y z : ℕ} (d : Dart x y) (q : Walk y z) :
    (Walk.cons d q).safe ↔ q.safe ∧ max (d.col.price/196609) (peak q/196609) < x := by
  rw [safe_prepend_iff,max_lt_iff,max_lt_iff,bucket_lt,bucket_lt]

end CollatzConjecture.SuffixSafeWallet.CompressedRuns
