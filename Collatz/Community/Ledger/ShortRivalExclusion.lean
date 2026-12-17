import Collatz.Community.Ledger.EndpointNeighbor

/-! Prefix pruning at an arbitrary endpoint without the nonmerger premise.
Any strict short gain improvement, at any prefix, prevents every source
at least n from winning at the endpoint. -/
namespace CollatzConjecture.ShortRivalExclusion
open Function Finset CommonContinuation ExactArrival OptimalEndpoint
open ReciprocalGainTransfer EndpointNeighbor PairedWeightTest
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

theorem no_short {n h m j y i k : ℕ} (hn : 2^20 ≤ n) (hu : h ≤ 101) (hm : n ≤ m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (hy : 0 < y) (hi : i ≤ h) (hk : k ≤ i+1538)
    (hx : shortcutStep^[i] n = shortcutStep^[k] y) : gain k y ≤ gain i n := by
  by_contra! hg
  have hs : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
    linarith only [show (2:ℝ)^20 ≤ n by exact_mod_cast hn,
      show (h:ℝ) ≤ 101 by exact_mod_cast hu]
  have hc := OptimalEndpoint.close (by omega : 0 < n) hm he hw
    (by norm_num : (0:ℝ)<1/25000) hs
  rw [ratio,div_mul_eq_mul_div,lt_div_iff₀ (gain_pos _ _),one_mul] at hc
  have ht := short_gap n h (by omega) i hi y k hk hg
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hh : shortcutStep^[j] m = shortcutStep^[k+r] y := by
    rw [←he,add_comm i r,add_comm k r,iterate_add_apply,iterate_add_apply,hx]
  have hl := (hw j le_rfl y (k+r) hy hh).1
  have mul (s a : ℕ) :
      gain (a+r) s = gain a s * gain r (shortcutStep^[a] s) := by
    rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
  rw [mul n i,hx,mul_right_comm] at hc
  rw [mul y k] at hl
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_right ht
    (gain_pos r (shortcutStep^[k] y)).le) hl)) hc

/-- A hypothetical +12 endpoint winner must itself survive the full
1538-step descent test. This does not require survival of n past h. -/
theorem barrier {n h m j : ℕ} (hn : 2^20 ≤ n) (hl : 2 ≤ h) (hu : h ≤ 101)
    (hm : n < m) (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    Rival n h m j ∧ (∀ t ≤ 1538, m ≤ shortcutStep^[t] m) := by
  rcases classify hn hl hu he hw with a|a|a
  · omega
  · omega
  refine ⟨a,?_⟩
  intro t ht
  have hj := a.2.1
  by_contra! hdrop
  exact loses (by omega : 0 < m) (by omega : t ≤ j) hdrop hw

theorem smaller {n h i k y : ℕ} (hn : 2^20 ≤ n) (hu : h ≤ 101)
    (hy : 0 < y) (hi : i ≤ h) (hk : k ≤ i+1538)
    (hx : shortcutStep^[i] n = shortcutStep^[k] y) (hg : gain i n < gain k y) :
    ∃ m j, 0 < m ∧ m < n ∧ shortcutStep^[h] n = shortcutStep^[j] m ∧ Wins m j := by
  obtain ⟨m,j,hm,he,hw,_⟩ := exact_path (positive_iter (by omega : 0 < n) h)
  exact ⟨m,j,hm,lt_of_not_ge (fun hh =>
    (not_lt_of_ge (no_short hn hu hh he.symm hw hy hi hk hx)) hg),he.symm,hw⟩

#print axioms no_short
#print axioms barrier
#print axioms smaller
end
end CollatzConjecture.ShortRivalExclusion
