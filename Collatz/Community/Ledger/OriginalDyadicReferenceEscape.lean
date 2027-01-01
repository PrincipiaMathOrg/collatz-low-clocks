import Collatz.Community.Ledger.OriginalPositiveCycleSlopes
import Collatz.Community.Ledger.WideShortClockCount

/-! # The short-path weight of bounded positive reference visits vanishes

A fixed finite set of positive targets may contain cycles. At late visits
to one such target the ordinary slope divided by its dyadic denominator
tends to zero. After imposing the physical prefix growth bound, every
fixed pair of reference source and prefix length eventually disappears.
The usual summable word weights dominate all surviving pairs.
-/
namespace CollatzConjecture.OriginalDyadicReferenceEscape

open Function Filter Finset WideShortClockCount
local notation "T" => shortcutStep
set_option Elab.async false

theorem finite_targets (N Z K : ℕ) : ∃ J, ∀ w, 0<w → w≤N → ∀ z≤Z, ∀ l≥J,
    T^[l] z=w → K*shortcutSlope l z<2^l := by
  induction N with
  | zero => exact ⟨0,fun w pos lim=>False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨J,old⟩:=ih
    obtain ⟨V,last⟩:=OriginalPositiveCycleSlopes.finite_gain (N+1) Z K (by omega)
    refine ⟨max J V,?_⟩
    intro w pos cap z small l late hit
    rcases Nat.lt_or_eq_of_le cap with low |rfl
    · exact old w pos (by omega) z small l ((le_max_left ..).trans late) hit
    · exact last z small l ((le_max_right ..).trans late) hit

/-- A reference visit compatible with the fixed physical prefix clock. -/
def Possible (q N m z e : ℕ) : Prop := ∃ w l : ℕ, 0<w ∧ w≤N ∧ 10*m≤l+q ∧
  T^[l] z=w ∧ 2^l≤(2*3^q*2^e)*shortcutSlope l z

theorem eventually_absent (q N z e : ℕ) : ∀ᶠ m in atTop, ¬Possible q N m z e := by
  obtain ⟨J,late⟩:=finite_targets N z (2*3^q*2^e)
  filter_upwards [eventually_ge_atTop (J+q+1)] with m big
  rintro ⟨w,l,wp,cap,deep,hit,rate⟩
  exact (late w wp cap z le_rfl l (by omega) hit).not_ge rate

noncomputable def weight (key : ℕ×ℕ) : ℝ := w key.1*ρ^key.2

private theorem weight_nn (key : ℕ×ℕ) : 0≤weight key :=
  mul_nonneg (by unfold w;positivity) (pow_nonneg rho_nonneg _)

private theorem weight_sum : Summable weight := by
  have starts : Summable w := by
    apply summable_of_sum_le (c:=3) (fun z=>by unfold w;positivity)
    intro F
    have drop : ∑ z∈F.erase 0,w z=∑ z∈F,w z := by
      by_cases hz : 0∈F
      · simpa only [show w 0=0 by simp [w],add_zero] using F.sum_erase_add w hz
      · rw [erase_eq_of_notMem hz]
    rw [←drop]
    exact sum_w_le _ (fun z hz=>Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hz).1)
  have ends : Summable (fun e : ℕ=>ρ^e) := summable_geometric_of_lt_one rho_nonneg
    (rho_le.trans_lt (by norm_num))
  exact starts.mul_of_nonneg ends (fun z=>by unfold w;positivity) (fun e=>pow_nonneg rho_nonneg _)

noncomputable def charge (q N m : ℕ) (key : ℕ×ℕ) : ℝ := by
  classical exact if Possible q N m key.1 key.2 then weight key else 0

noncomputable def total (q N m : ℕ) : ℝ := ∑' key, charge q N m key

theorem charge_nn (q N m : ℕ) (key : ℕ×ℕ) : 0≤charge q N m key := by
  classical
  unfold charge;split_ifs
  · exact weight_nn _
  · exact le_rfl

private theorem charge_le (q N m : ℕ) (key : ℕ×ℕ) : charge q N m key≤weight key := by
  classical
  unfold charge;split_ifs
  · exact le_rfl
  · exact weight_nn _

theorem finite_sum_le (q N m : ℕ) (S : Finset (ℕ×ℕ)) :
    ∑ key∈S,charge q N m key≤total q N m := by
  classical
  exact (weight_sum.of_nonneg_of_le (charge_nn q N m) (charge_le q N m)).sum_le_tsum S
    (fun key _=>charge_nn q N m key)

theorem vanishes (q N : ℕ) : Tendsto (total q N) atTop (nhds 0) := by
  classical
  have point (key : ℕ×ℕ) : Tendsto (fun m=>charge q N m key) atTop (nhds 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_absent q N key.1 key.2] with m gone
    simp [charge,gone]
  have lim:=tendsto_tsum_of_dominated_convergence (f:=fun m key=>charge q N m key)
    (g:=fun _=> (0:ℝ)) weight_sum point (Filter.Eventually.of_forall fun m key=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (charge_nn q N m key)]
      exact charge_le q N m key)
  change Tendsto (fun m=>∑' key, charge q N m key) atTop (nhds 0)
  simpa only [tsum_zero] using lim

#print axioms finite_targets
#print axioms vanishes
end CollatzConjecture.OriginalDyadicReferenceEscape
