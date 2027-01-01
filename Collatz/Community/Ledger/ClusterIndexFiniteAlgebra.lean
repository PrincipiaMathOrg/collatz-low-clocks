import Mathlib

/- Cluster-index finite algebra (lean-f prep for
   lean-802a352515d5, do-not-submit until
   FiniteCoreSlackComplement resolves). Consumer:
   thinking-f exit0/H-rate and gamma survival audits
   n-e563514669, n-bdafba4c7c, n-0202136547,
   n-c719eca474, n-16ab0d5d39. Scope: exact numeric
   instances stated in the delegate goal only; the
   index definitions themselves are NOT formalized
   here, and persistence is NOT established. -/

namespace Collatz.Community.Ledger.ClusterIndexFiniteAlgebra

/-- Silhouette mean with a zero singleton included. -/
theorem silhouette_mean_with_singleton :
    ((2 / 3 : ℚ) + 2 / 3 + 0) / 3 = 4 / 9 := by
  norm_num

/-- Silhouette mean with the singleton excluded. -/
theorem silhouette_mean_excluding_singleton :
    ((2 / 3 : ℚ) + 2 / 3) / 2 = 2 / 3 := by
  norm_num

/-- Including the zero singleton strictly lowers the
    silhouette mean in this instance. -/
theorem silhouette_singleton_lowers_mean :
    (4 / 9 : ℚ) < 2 / 3 := by
  norm_num

/-- Davies-Bouldin pair ratios for scatters
    s = (1, 2, 10) and separations d12 = 3,
    d13 = d23 = 11. -/
theorem db_pair_ratios :
    ((1 : ℚ) + 2) / 3 = 1 ∧ ((1 : ℚ) + 10) / 11 = 1
      ∧ ((2 : ℚ) + 10) / 11 = 12 / 11 := by
  norm_num

/-- Davies-Bouldin R12 at separation 6 instead of 3
    halves the ratio. -/
theorem db_r12_sep6 :
    ((1 : ℚ) + 2) / 6 = 1 / 2 := by
  norm_num

/-- Davies-Bouldin max-average in the stated instance:
    per-cluster maxima 1, 12/11, 12/11. -/
theorem db_max_average :
    ((1 : ℚ) + 12 / 11 + 12 / 11) / 3 = 35 / 33 := by
  norm_num

/-- Davies-Bouldin pair-mean in the stated instance. -/
theorem db_pair_mean :
    ((1 : ℚ) + 1 + 12 / 11) / 3 = 34 / 33 := by
  norm_num

/-- Davies-Bouldin max-average exceeds the pair-mean
    in the stated instance. -/
theorem db_max_average_gt_pair_mean :
    (34 / 33 : ℚ) < 35 / 33 := by
  norm_num

/-- Davies-Bouldin max-average minus pair-mean gap in
    the stated instance. -/
theorem db_gap :
    (35 / 33 : ℚ) - 34 / 33 = 1 / 33 := by
  norm_num

/-- Calinski-Harabasz instance: n = 11, k = 2,
    B = 90, W = 10. -/
theorem ch_k2 :
    ((90 : ℚ) / (2 - 1)) / (10 / (11 - 2)) = 81 := by
  norm_num

/-- Calinski-Harabasz instance: n = 11, k = 3,
    B = 95, W = 5. -/
theorem ch_k3 :
    ((95 : ℚ) / (3 - 1)) / (5 / (11 - 3)) = 76 := by
  norm_num

/-- Calinski-Harabasz scale invariance in the k = 2
    instance: doubling B and W leaves the value. -/
theorem ch_scale_two_invariant :
    ((180 : ℚ) / (2 - 1)) / (20 / (11 - 2)) = 81 := by
  norm_num

/-- Dunn instance: separation 2 over diameter 4. -/
theorem dunn_diam4 :
    (2 / 4 : ℚ) = 1 / 2 := by
  norm_num

/-- Dunn instance: separation 2 over diameter 8. -/
theorem dunn_diam8 :
    (2 / 8 : ℚ) = 1 / 4 := by
  norm_num

/-- Dunn centroid variant in the stated instance is
    distinct from the diameter form. -/
theorem dunn_centroid_variant_distinct :
    (6 / 4 : ℚ) = 3 / 2 ∧ (3 / 2 : ℚ) ≠ 1 / 2 := by
  norm_num

/-- Inertia gains for W = 100, 60, 45, 40. -/
theorem inertia_gains :
    (100 : ℚ) - 60 = 40 ∧ (60 : ℚ) - 45 = 15
      ∧ (45 : ℚ) - 40 = 5 := by
  norm_num

/-- Balanced gain 40 and singleton gain 10 are
    distinct in the stated instance. -/
theorem inertia_balanced_ne_singleton :
    (40 : ℚ) ≠ 10 := by
  norm_num

end Collatz.Community.Ledger.ClusterIndexFiniteAlgebra
