import Collatz.Community.Ledger.WalletChartHeightGap
import Mathlib.Analysis.SpecificLimits.Normed

namespace CollatzConjecture.WalletChartAlgebraicCut
open Filter WalletChartNaturalPrice WalletChartAllMembers WalletCriticalSampleCheck
open WalletFarClockPhysical WalletChartPrimitivePeriod WalletLadderWords
open scoped Topology

theorem exponential (c d : ℕ) : ∃ N : ℕ, ∀ j ≥ N, c*j^d < 2^j := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ)<2 by norm_num)
  have pos : (0:ℝ) < 1/((c:ℝ)+1) := by positivity
  obtain ⟨N, bound⟩ := Filter.eventually_atTop.1 (t (gt_mem_nhds pos))
  refine ⟨N, fun j hj => ?_⟩
  have bj : (j:ℝ)^d / 2^j < 1/((c:ℝ)+1) := bound j hj
  have hp : (0:ℝ)<(c:ℝ)+1:=by positivity
  have s := (div_lt_div_iff₀ (show (0:ℝ)<2^j by positivity) hp).mp bj
  have r : (c:ℝ)*(j:ℝ)^d < 2^j:=by nlinarith [show (0:ℝ)≤(j:ℝ)^d by positivity]
  exact_mod_cast r

theorem cutoff (z : Row) (F : ℕ → ℕ) (A e c d : ℕ)
    (growth : ∀ r, F r ≤ c*(r+1)^d) :
    ∃ N : ℕ, ∀ {b R j h k u g}, N≤j → Match z b R j h k (u:ℕ) →
      Funded z b j h k g → W*axis z R ≤ 2^g*C u →
      num z b j g ≤ (A*j^e)*(den z h-num z b j g) →
      period z b h ∣ F R → F R = 0 := by
  obtain ⟨N, lim⟩ := exponential (W*S z*c*(2*A)^d) (e*d)
  refine ⟨max N 54, ?_⟩
  intro b R j h k u g hj matchp fit debt gap divides
  by_contra nonzero
  have size := WalletChartHeightGap.polynomial matchp fit debt gap
  have dep := WalletChartHeightGap.depth fit (show 54≤j by omega)
  have width := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides
  have hR : R+1 ≤ (2*A)*j^e := by rw [Nat.mul_assoc]; omega
  have bound : W*S z*period z b h ≤ W*S z*c*(2*A)^d*j^(e*d) := by
    calc
      _ ≤ W*S z*(F R) := Nat.mul_le_mul_left _ width
      _ ≤ W*S z*(c*(R+1)^d) := Nat.mul_le_mul_left _ (growth R)
      _ ≤ W*S z*(c*((2*A)*j^e)^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR d))
      _ = _ := by rw [mul_pow,←pow_mul];ring
  exact (lim j (by omega)).not_ge (dep.trans_le bound).le

#print axioms exponential
#print axioms cutoff
end CollatzConjecture.WalletChartAlgebraicCut
