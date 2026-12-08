import Erdos1135.Tao.Probability.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.PNat.Defs
import Mathlib.Probability.Distributions.Geometric

namespace Erdos1135

namespace Tao

private noncomputable def geom2Parameter : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def geom4Parameter : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 4, by constructor <;> norm_num⟩

private theorem geom2Parameter_ne_zero : geom2Parameter ≠ 0 := by
  intro h
  have hReal := congrArg (fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ)) h
  norm_num [geom2Parameter] at hReal

private theorem geom4Parameter_ne_zero : geom4Parameter ≠ 0 := by
  intro h
  have hReal := congrArg (fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ)) h
  norm_num [geom4Parameter] at hReal

private theorem map_succPNat_apply (p : PMF ℕ) (a : ℕ+) :
    (p.map Nat.succPNat) a = p ((a : ℕ) - 1) := by
  classical
  change (p.map Nat.succPNat) a = p a.natPred
  rw [PMF.map_apply, tsum_eq_single a.natPred]
  · simp
  · intro n hn
    by_cases h : a = Nat.succPNat n
    · have hPred : n = a.natPred := by
        simpa using congrArg PNat.natPred h.symm
      exact (hn hPred).elim
    · simp [h]

noncomputable def geom2Nat : PMF ℕ :=
  (ProbabilityTheory.geometricMeasure geom2Parameter).toPMF

noncomputable def geom2PNat : PMF ℕ+ :=
  geom2Nat.map Nat.succPNat

theorem geom2Nat_apply_toReal (n : ℕ) :
    (geom2Nat n).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [geom2Nat, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.geometricMeasure_singleton geom2Parameter_ne_zero,
    ENNReal.toReal_ofReal (ProbabilityTheory.geometricMeasure_nonneg geom2Parameter n)]
  change (1 - (1 / 2 : ℝ)) ^ n * (1 / 2) = (1 / 2 : ℝ) ^ (n + 1)
  norm_num [pow_succ]

theorem geom2PNat_apply_eq_geom2Nat_pred (a : ℕ+) :
    geom2PNat a = geom2Nat ((a : ℕ) - 1) :=
  map_succPNat_apply geom2Nat a

theorem geom2PNat_apply_toReal (a : ℕ+) :
    (geom2PNat a).toReal = (1 / 2 : ℝ) ^ (a : ℕ) := by
  rw [geom2PNat_apply_eq_geom2Nat_pred]
  rw [geom2Nat_apply_toReal]
  have h : (a : ℕ) - 1 + 1 = (a : ℕ) := Nat.succ_pred_eq_of_pos a.2
  rw [h]

noncomputable def geom4Nat : PMF ℕ :=
  (ProbabilityTheory.geometricMeasure geom4Parameter).toPMF

noncomputable def geom4PNat : PMF ℕ+ :=
  geom4Nat.map Nat.succPNat

theorem geom4Nat_apply_toReal (n : ℕ) :
    (geom4Nat n).toReal = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
  rw [geom4Nat, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.geometricMeasure_singleton geom4Parameter_ne_zero,
    ENNReal.toReal_ofReal (ProbabilityTheory.geometricMeasure_nonneg geom4Parameter n)]
  change (1 - (1 / 4 : ℝ)) ^ n * (1 / 4) = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n
  norm_num [mul_comm]

theorem geom4PNat_apply_eq_geom4Nat_pred (j : ℕ+) :
    geom4PNat j = geom4Nat ((j : ℕ) - 1) :=
  map_succPNat_apply geom4Nat j

theorem geom4PNat_apply_toReal (j : ℕ+) :
    (geom4PNat j).toReal =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ((j : ℕ) - 1) := by
  rw [geom4PNat_apply_eq_geom4Nat_pred]
  rw [geom4Nat_apply_toReal]

theorem geom4PNat_apply_nat_succ_toReal (n : ℕ) :
    (geom4PNat ⟨n + 1, Nat.succ_pos n⟩).toReal =
      (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
  change (geom4PNat (Nat.succPNat n)).toReal = _
  rw [geom4PNat_apply_toReal]
  simp

noncomputable def taoSection7Geom4FirstHitMass (j : ℕ+) : ℝ :=
  (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ((j : ℕ) - 1)

noncomputable def taoSection7Geom4MissMass (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n

theorem tsum_geom2_positive_even_real :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2)) = 1 / 3 := by
  calc
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2))
        = ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
          apply tsum_congr
          intro k
          ring_nf
          rw [show (1 / 2 : ℝ) ^ (k * 2) = (1 / 4 : ℝ) ^ k by
            rw [Nat.mul_comm k 2, pow_mul]
            norm_num]
    _ = (1 / 4 : ℝ) * (∑' k : ℕ, (1 / 4 : ℝ) ^ k) := by
          rw [tsum_mul_left]
    _ = 1 / 3 := by
          rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
            (by norm_num : (1 / 4 : ℝ) < 1)]
          norm_num

theorem tsum_geom2_positive_odd_real :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1)) = 2 / 3 := by
  calc
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1))
        = ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
          apply tsum_congr
          intro k
          ring_nf
          rw [show (1 / 2 : ℝ) ^ (k * 2) = (1 / 4 : ℝ) ^ k by
            rw [Nat.mul_comm k 2, pow_mul]
            norm_num]
    _ = (1 / 2 : ℝ) * (∑' k : ℕ, (1 / 4 : ℝ) ^ k) := by
          rw [tsum_mul_left]
    _ = 2 / 3 := by
          rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
            (by norm_num : (1 / 4 : ℝ) < 1)]
          norm_num

theorem tsum_geom2PNat_even_param_toReal :
    (∑' k : ℕ,
        (geom2PNat ⟨2 * k + 2, by omega⟩).toReal) = 1 / 3 := by
  calc
    _ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2) := by
      apply tsum_congr
      intro k
      let a : ℕ+ := ⟨2 * k + 2, by omega⟩
      exact geom2PNat_apply_toReal a
    _ = _ := tsum_geom2_positive_even_real

theorem tsum_geom2PNat_odd_param_toReal :
    (∑' k : ℕ,
        (geom2PNat ⟨2 * k + 1, by omega⟩).toReal) = 2 / 3 := by
  calc
    _ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1) := by
      apply tsum_congr
      intro k
      let a : ℕ+ := ⟨2 * k + 1, by omega⟩
      exact geom2PNat_apply_toReal a
    _ = _ := tsum_geom2_positive_odd_real

end Tao

end Erdos1135
