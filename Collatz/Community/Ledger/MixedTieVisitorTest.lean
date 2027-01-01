import Mathlib
import Collatz.Community.Ledger.MixedTieVisitorBridge

/-!
# Visitor test (3), refined telescope, exact `F` recursion, integer gap identity

Sections 1(A)–1(D) of n-25e7723694, for the objects of `MixedTieVisitorBridge`
(minimum-price row `r`, unit visitor launched by `hz : At a b n i₀ z s`, `Summable (vw n i₀)`):

* (A) `vF_succ`: `F_{k+1} = (3 F_k − 1) / 2^{d_{i₀+k}}` (the checker's `F = (3F−1)/2^d`);
* (B) `defect_le_refined`: `K(Z_k) − Z_k ≤ 2^{h_k} F_k − (2^{h_k} − 1)/3`;
* (C) `visitor_test`: with `A = U_k − X_k − 1`, `N = vN …`:
  `(1 − N)/2^h < A` and `A + (3N + 2^h − 1)/(3·2^h) ≤ F_k` (test (3) of n-1c99f3c9e2), for any
  integer chain `X`;
* (D) `gap_identity`: `2^{e_k} N_{k+1} = 3 N_k − 1 + 2^{h_k} b_k` in `ℤ`, with
  `e_k = syracuseExponent (syracuse^[k] z)` and `1 ≤ e_k ≤ h_k + d_{i₀+k}`.
-/

namespace CollatzConjecture.MixedTieVisitorTest

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- (A) The exact `F` recursion. -/
theorem vF_succ (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) (k : ℕ) :
    vF n i₀ (k+1) = (3 * vF n i₀ k - 1) / (2:ℝ)^(d (i₀+k)) := by
  have h := rec_identity r hs k
  rw [vw_succ r] at h
  have hw := vw_pos r i₀ k
  have h2 : (0:ℝ) < 2^(d (i₀+k)) := by positivity
  rw [eq_div_iff h2.ne']
  apply mul_right_cancel₀ hw.ne'
  linear_combination (-3) * h

/-- (B) The refined telescope: the `j = 0` term uses `K(Z_k) = 2^{h_k} U_k` exactly. -/
theorem defect_le_refined (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s)
    (hs : Summable (vw n i₀)) (k : ℕ) :
    K (syracuse^[k] z) - ((syracuse^[k] z : ℕ) : ℝ) ≤
      (2:ℝ)^(height d i₀ z s k) * vF n i₀ k - ((2:ℝ)^(height d i₀ z s k) - 1) / 3 := by
  have hv := visitor_at r hz k
  have hp := hv.1
  have hK : K (syracuse^[k] z) = (2:ℝ)^(height d i₀ z s k) * vU n i₀ k := hv.2
  have hU := vU_pos r i₀ k
  have hKpos : 0 < K (syracuse^[k] z) := by rw [hK]; positivity
  have hg : Summable (fun j => vw n i₀ (j+(k+1)) / 3) :=
    ((summable_nat_add_iff (k+1)).mpr hs).div_const 3
  have hW0 : 0 ≤ vW n i₀ (k+1) :=
    tsum_nonneg (fun j => by have := vw_pos r i₀ (j+(k+1)); positivity)
  have h3 : 0 < 1 / (3 * K (syracuse^[k] z)) := one_div_pos.mpr (by linarith)
  have hpart : ∀ m, ∑ j ∈ range m, 1 / (3 * K (syracuse^[j] (syracuse^[k] z))) ≤
      1 / (3 * K (syracuse^[k] z)) + vW n i₀ (k+1) := by
    intro m
    rcases m with _ | m
    · rw [sum_range_zero]; linarith
    · rw [sum_range_succ', Function.iterate_zero_apply]
      have hrest : ∑ j ∈ range m, 1 / (3 * K (syracuse^[j+1] (syracuse^[k] z))) ≤
          vW n i₀ (k+1) := by
        calc ∑ j ∈ range m, 1 / (3 * K (syracuse^[j+1] (syracuse^[k] z)))
            ≤ ∑ j ∈ range m, vw n i₀ (j+(k+1)) / 3 := by
              apply sum_le_sum
              intro j _
              rw [← iterate_add_apply, show j + 1 + k = j + (k+1) by omega]
              have hv' := visitor_at r hz (j+(k+1))
              have hU' := vU_pos r i₀ (j+(k+1))
              have hge : vU n i₀ (j+(k+1)) ≤ K (syracuse^[j+(k+1)] z) := by
                have e2 : K (syracuse^[j+(k+1)] z) =
                    (2:ℝ)^(height d i₀ z s (j+(k+1))) * vU n i₀ (j+(k+1)) := hv'.2
                rw [e2]
                exact le_mul_of_one_le_left hU'.le (one_le_pow₀ (by norm_num))
              calc 1 / (3 * K (syracuse^[j+(k+1)] z)) ≤ 1 / (3 * vU n i₀ (j+(k+1))) :=
                    one_div_le_one_div_of_le (by positivity) (by linarith)
                _ = vw n i₀ (j+(k+1)) / 3 := by unfold vw; ring
          _ ≤ ∑' j, vw n i₀ (j+(k+1)) / 3 :=
              hg.sum_le_tsum _ (fun j _ => by have := vw_pos r i₀ (j+(k+1)); positivity)
          _ = vW n i₀ (k+1) := rfl
      linarith
  have hdef := defect_le_of_partial hp.odd (hp.phase.hasUnboundedOrbit r.escape) hpart
  have hWs := vW_succ hs k
  have hFw := vF_mul_vw r i₀ k
  have e1 : K (syracuse^[k] z) - ((syracuse^[k] z : ℕ) : ℝ) =
      K (syracuse^[k] z) * (1 - ((syracuse^[k] z : ℕ) : ℝ) / K (syracuse^[k] z)) := by
    field_simp
  have hW1 : vW n i₀ (k+1) = vF n i₀ k * vw n i₀ k - vw n i₀ k / 3 := by linarith
  rw [e1]
  calc K (syracuse^[k] z) * (1 - ((syracuse^[k] z : ℕ) : ℝ) / K (syracuse^[k] z))
      ≤ K (syracuse^[k] z) * (1 / (3 * K (syracuse^[k] z)) + vW n i₀ (k+1)) :=
        mul_le_mul_of_nonneg_left hdef hKpos.le
    _ = (2:ℝ)^(height d i₀ z s k) * vF n i₀ k - ((2:ℝ)^(height d i₀ z s k) - 1) / 3 := by
        rw [hW1, hK]
        unfold vw
        field_simp
        ring

/-- (C) **Visitor test (3)** of n-1c99f3c9e2, normalized: with `A = U_k − X_k − 1`,
`(1 − N)/2^h < A` (from `Z + 1 < K Z`) and `A + (3N + 2^h − 1)/(3·2^h) ≤ F_k` (from (B)). -/
theorem visitor_test (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s)
    (hs : Summable (vw n i₀)) (X : Seq) (k : ℕ) :
    (1 - vN d i₀ z s (fun k => (X k : ℤ)) k) / (2:ℝ)^(height d i₀ z s k) <
        vU n i₀ k - (X k : ℝ) - 1 ∧
      vU n i₀ k - (X k : ℝ) - 1 +
        (3 * vN d i₀ z s (fun k => (X k : ℤ)) k + (2:ℝ)^(height d i₀ z s k) - 1) /
          (3 * (2:ℝ)^(height d i₀ z s k)) ≤ vF n i₀ k := by
  have hv := visitor_at r hz k
  have hK : K (syracuse^[k] z) = (2:ℝ)^(height d i₀ z s k) * vU n i₀ k := hv.2
  have hlow := add_one_lt hv.1.odd (hv.1.phase.hasUnboundedOrbit r.escape)
  have hup := defect_le_refined r hz hs k
  have hN : vN d i₀ z s (fun k => (X k : ℤ)) k =
      (2:ℝ)^(height d i₀ z s k) * ((X k : ℝ) + 1) - ((syracuse^[k] z : ℕ) : ℝ) := by
    unfold vN; push_cast; ring
  have h2 : (0:ℝ) < 2^(height d i₀ z s k) := by positivity
  rw [hN]
  rw [hK] at hlow hup
  constructor
  · rw [div_lt_iff₀ h2]
    linarith
  · have e : vU n i₀ k - (X k : ℝ) - 1 +
        (3 * ((2:ℝ)^(height d i₀ z s k) * ((X k : ℝ) + 1) - ((syracuse^[k] z : ℕ) : ℝ)) +
          (2:ℝ)^(height d i₀ z s k) - 1) / (3 * (2:ℝ)^(height d i₀ z s k)) =
        (((2:ℝ)^(height d i₀ z s k) * vU n i₀ k - ((syracuse^[k] z : ℕ) : ℝ)) +
          ((2:ℝ)^(height d i₀ z s k) - 1) / 3) / (2:ℝ)^(height d i₀ z s k) := by
      field_simp
      ring
    rw [e, div_le_iff₀ h2]
    linarith

/-- `N_k = 2^{h_k}(X_k + 1) − Z_k` as an integer. -/
def iN (d : Seq) (i₀ z s : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℤ :=
  2^(height d i₀ z s k) * (X k + 1) - ((syracuse^[k] z : ℕ) : ℤ)

/-- `b_k = 2^{d} − 2 − (3X_k + 1 − 2^{d} X_{k+1})` as an integer. -/
def ib (d : Seq) (i₀ : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℤ :=
  2^(d (i₀+k)) - 2 - (3 * X k + 1 - 2^(d (i₀+k)) * X (k+1))

theorem iN_cast (d : Seq) (i₀ z s : ℕ) (X : ℕ → ℤ) (k : ℕ) :
    (iN d i₀ z s X k : ℝ) = vN d i₀ z s X k := by
  unfold iN vN; push_cast; ring

theorem ib_cast (d : Seq) (i₀ : ℕ) (X : ℕ → ℤ) (k : ℕ) :
    (ib d i₀ X k : ℝ) = vb d i₀ X k := by
  unfold ib vb; push_cast; ring

/-- (D) **Integer gap identity** (2) of n-1c99f3c9e2:
`2^{e_k} N_{k+1} = 3 N_k − 1 + 2^{h_k} b_k` with `1 ≤ e_k ≤ h_k + d_{i₀+k}`. -/
theorem gap_identity (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s) (X : ℕ → ℤ)
    (k : ℕ) :
    2^(syracuseExponent (syracuse^[k] z)) * iN d i₀ z s X (k+1) =
        3 * iN d i₀ z s X k - 1 + 2^(height d i₀ z s k) * ib d i₀ X k ∧
      1 ≤ syracuseExponent (syracuse^[k] z) ∧
      syracuseExponent (syracuse^[k] z) ≤ height d i₀ z s k + d (i₀+k) := by
  have hgap := height_gap r hz k
  have hodd := (visitor_at r hz k).1.odd
  have hZ : (2:ℤ)^(syracuseExponent (syracuse^[k] z)) * ((syracuse^[k+1] z : ℕ) : ℤ) =
      3 * ((syracuse^[k] z : ℕ) : ℤ) + 1 := by
    rw [iterate_succ_apply']
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse _
  have h2 : (2:ℤ)^(height d i₀ z s (k+1)) * 2^(syracuseExponent (syracuse^[k] z)) =
      2^(height d i₀ z s k) * 2^(d (i₀+k)) := by
    rw [← pow_add, ← pow_add, hgap]
  refine ⟨?_, syracuseExponent_pos_of_odd hodd, by omega⟩
  unfold iN ib
  linear_combination (X (k+1) + 1) * h2 - hZ

/-- (D) in the real form used by `step_identity`. -/
theorem gap_identity_real (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s)
    (X : ℕ → ℤ) (k : ℕ) :
    (2:ℝ)^(syracuseExponent (syracuse^[k] z)) * vN d i₀ z s X (k+1) =
      3 * vN d i₀ z s X k - 1 + (2:ℝ)^(height d i₀ z s k) * vb d i₀ X k := by
  have h := congrArg (fun t : ℤ => (t : ℝ)) (gap_identity r hz X k).1
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    Int.cast_one] at h
  rw [iN_cast, iN_cast, ib_cast] at h
  exact h

end CollatzConjecture.MixedTieVisitorTest
