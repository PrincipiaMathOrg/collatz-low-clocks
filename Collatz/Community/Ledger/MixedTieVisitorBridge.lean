import Collatz.Ledger.HLPhaseBudget
import Collatz.Community.Ledger.MixedTieHighIntervalBudget

/-!
# Mixed-tie bound 92: the concrete row and visitor discharge the telescope hypotheses

`MixedTieHighInterval.high_interval_le_92_conditional` (@mali) proves `∑ (d_j − 1)/F_j ≤ 92` on a
high interval for abstract real sequences, assuming the identities of n-1c99f3c9e2 as hypotheses
`hrec`, `hEP`, `hP`, `hstep`, `hF1`. This file builds those sequences from the actual objects and
proves the identities:

* the minimum-price row `r : HLPhaseBudget.Row a b n d` (`U_k = K (n (i₀+k))`, `w_k = 1/U_k`,
  `2^{d} U_{k+1} = 3 U_k`);
* `F_k = U_k · ∑'_{j} w_{k+j}/3`, under the explicit hypothesis that `∑ w` converges (the note:
  "otherwise all `F_i` are finite");
* a unit visitor launched at phase `i₀` (`HLPhaseBudget.At a b n i₀ z s`), its odd orbit
  `Z_k = syracuse^[k] z` and its height `h_k`, with `K(Z_k) = 2^{h_k} U_k` (proved, `visitor_at`);
* any integer chain `X_k` (the backward chain of n-54e86f81fc), with `N_k = 2^{h_k}(X_k+1) − Z_k`,
  `E_k = w_k N_k / 2^{h_k}`, `P_k = w_k (U_k − X_k − 1)`,
  `b_k = 2^{d} − 2 − (3X_k + 1 − 2^{d} X_{k+1})`.

Proved here, with no extra hypothesis: `hrec` (`rec_identity`), `hstep` (`step_identity`, i.e. the
gap identity (2) of the note), `hEP` (`ep_le`, the reciprocal telescope: `E+P = 1 − Z/K(Z) ≤ F w`,
using that the normalized height of an escaping orbit tends to one, `exists_defect_lt`), and
`F ≥ 1` (`vF_ge_one`). `hP` follows from `X_k + 1 < U_k`, kept as a hypothesis.

What stays a hypothesis of `high_interval_le_92_visitor`: the certificate group bounds (4)
(`Σ b w = c w_start`, mass `≤ 32 c w_start`, excess mass `≤ 13 c w_start`, partial excess `≤ 7`),
`E > 0` at the first complete group, heights `≥ 6`, `X_k + 1 < U_k`, and `Summable w`.
-/

namespace CollatzConjecture.MixedTieVisitorBridge

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget

/-! ## The normalized height of an escaping odd orbit tends to one -/

/-- Along the odd orbit of an escaping odd start, `1 − Z_m / K(Z_m)` becomes arbitrarily small. -/
theorem exists_defect_lt {z : ℕ} (hz : Odd z) (hu : HasUnboundedOrbit z) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, 1 - ((syracuse^[m] z : ℕ) : ℝ) / K (syracuse^[m] z) < ε := by
  have hz0 : 0 < z := hz.pos
  have hK : (z:ℝ) ≤ K z := shortcutLimitScore_ge_start hz0 hu
  have hKpos : 0 < K z := lt_of_lt_of_le (by exact_mod_cast hz0) hK
  have hlt : K z * (1 - ε) < sSup (Set.range fun m : ℕ => shortcutEndpointScore m z) := by
    show K z * (1 - ε) < K z
    nlinarith
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  obtain ⟨t, hmt, hst, hcount⟩ := exists_shortcut_clock_of_syracuse_iterate hz m
  refine ⟨m, ?_⟩
  have hiter : K z = ((2:ℝ)^t / (3:ℝ)^shortcutOddCount t z) * K (shortcutStep^[t] z) :=
    shortcutLimitScore_iterate hz0 hu t
  rw [hst, hcount] at hiter
  have hmono : shortcutEndpointScore m z ≤ shortcutEndpointScore t z :=
    shortcutEndpointScore_mono z hmt
  have hsc : shortcutEndpointScore t z = (2:ℝ)^t * ((syracuse^[m] z : ℕ) : ℝ) / (3:ℝ)^m := by
    unfold shortcutEndpointScore
    rw [hst, hcount]
  have hKm : 0 < K (syracuse^[m] z) := by
    rcases lt_or_ge 0 (K (syracuse^[m] z)) with h | h
    · exact h
    · have : ((2:ℝ)^t / (3:ℝ)^m) * K (syracuse^[m] z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
  have hKm' : K (syracuse^[m] z) ≠ 0 := hKm.ne'
  have key : ((syracuse^[m] z : ℕ) : ℝ) / K (syracuse^[m] z) =
      shortcutEndpointScore t z / K z := by
    rw [hsc, hiter]
    field_simp
  rw [key]
  have h1 : K z * (1 - ε) < shortcutEndpointScore t z := lt_of_lt_of_le hm hmono
  have h2 : (1 - ε) < shortcutEndpointScore t z / K z := by
    rw [lt_div_iff₀ hKpos]
    linarith
  linarith

/-- The reciprocal telescope, upper half: if every finite reciprocal sum along the odd orbit is at
most `W`, then the true defect `1 − z / K z` is at most `W`. -/
theorem defect_le_of_partial {z : ℕ} (hz : Odd z) (hu : HasUnboundedOrbit z) {W : ℝ}
    (hW : ∀ m, ∑ j ∈ range m, 1 / (3 * K (syracuse^[j] z)) ≤ W) :
    1 - (z : ℝ) / K z ≤ W := by
  by_contra hcon
  have hlt : W < 1 - (z:ℝ) / K z := not_le.mp hcon
  obtain ⟨m, hm⟩ := exists_defect_lt hz hu (sub_pos.mpr hlt)
  have htel : ((syracuse^[m] z : ℕ) : ℝ) / K (syracuse^[m] z) - (z : ℝ) / K z =
      ∑ j ∈ range m, 1 / (3 * K (syracuse^[j] z)) :=
    shortcutLimitScore_syracuse_normalized_telescope hz hu m
  have := hW m
  linarith

/-! ## Every escaping odd start sits more than one below its limit score -/

/-- The defect `K x − x` transforms by `2^{e} D(Sx) = 3 D(x) − 1`. -/
theorem gap_step {x : ℕ} (hx : Odd x) (hu : HasUnboundedOrbit x) :
    (2:ℝ)^(syracuseExponent x) * (K (syracuse x) - (syracuse x : ℝ)) =
      3 * (K x - (x : ℝ)) - 1 := by
  have hK : K (syracuse x) = 3 / (2:ℝ)^syracuseExponent x * K x :=
    shortcutLimitScore_syracuse_eq hx hu
  have ha : (2:ℝ) ^ syracuseExponent x * (syracuse x : ℝ) = 3 * (x : ℝ) + 1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse x
  have hc : (2:ℝ)^syracuseExponent x * (3 / (2:ℝ)^syracuseExponent x) = 3 := by
    field_simp
  rw [mul_sub, ha, hK, ← mul_assoc, hc]
  ring

/-- `K x − x > 1/2` on every escaping odd start (two steps from `≤ 1/2` go negative). -/
theorem half_lt_gap {x : ℕ} (hx : Odd x) (hu : HasUnboundedOrbit x) :
    (1:ℝ)/2 < K x - (x : ℝ) := by
  by_contra hcon
  have hle : K x - (x:ℝ) ≤ 1/2 := not_lt.mp hcon
  have hy := syracuse_odd x
  have huy := (hasUnboundedOrbit_syracuse_iff_of_odd hx).2 hu
  have hz := syracuse_odd (syracuse x)
  have huz := (hasUnboundedOrbit_syracuse_iff_of_odd hy).2 huy
  have s1 := gap_step hx hu
  have s2 := gap_step hy huy
  have n1 : ((syracuse x : ℕ) : ℝ) ≤ K (syracuse x) := shortcutLimitScore_ge_start hy.pos huy
  have n2 : ((syracuse (syracuse x) : ℕ) : ℝ) ≤ K (syracuse (syracuse x)) :=
    shortcutLimitScore_ge_start hz.pos huz
  have p1 : (2:ℝ) ≤ 2^(syracuseExponent x) := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (syracuseExponent_pos_of_odd hx)
  have p2 : (0:ℝ) < 2^(syracuseExponent (syracuse x)) := by positivity
  have d1 : K (syracuse x) - (syracuse x : ℝ) ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr n1)]
  nlinarith [mul_nonneg p2.le (sub_nonneg.mpr n2)]

/-- If `K x − x ≤ 1`, the next gap is one and the defect stays `≤ 1`. -/
theorem step_one {x : ℕ} (hx : Odd x) (hu : HasUnboundedOrbit x) (h1 : K x - (x:ℝ) ≤ 1) :
    syracuseExponent x = 1 ∧ K (syracuse x) - (syracuse x : ℝ) ≤ 1 := by
  have hy := syracuse_odd x
  have huy := (hasUnboundedOrbit_syracuse_iff_of_odd hx).2 hu
  have s1 := gap_step hx hu
  have hh := half_lt_gap hy huy
  have he := syracuseExponent_pos_of_odd hx
  have hD0 : (0:ℝ) ≤ K (syracuse x) - (syracuse x : ℝ) :=
    (lt_trans (by norm_num : (0:ℝ) < 1/2) hh).le
  have e1 : syracuseExponent x = 1 := by
    by_contra hne
    have h2 : 2 ≤ syracuseExponent x := by omega
    have p : (4:ℝ) ≤ 2^(syracuseExponent x) := by
      calc (4:ℝ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) h2
    nlinarith [mul_le_mul_of_nonneg_right p hD0]
  refine ⟨e1, ?_⟩
  rw [e1, pow_one] at s1
  linarith

/-- **Every escaping odd start satisfies `x + 1 < K x`.** Otherwise every later gap is one, so
`2^k ∣ x + 1` for all `k`. -/
theorem add_one_lt {x : ℕ} (hx : Odd x) (hu : HasUnboundedOrbit x) : (x:ℝ) + 1 < K x := by
  by_contra hcon
  have h1 : K x - (x:ℝ) ≤ 1 := by linarith [not_lt.mp hcon]
  have key : ∀ k, (Odd (syracuse^[k] x) ∧ HasUnboundedOrbit (syracuse^[k] x) ∧
      K (syracuse^[k] x) - ((syracuse^[k] x : ℕ) : ℝ) ≤ 1) ∧
      3^k * (x+1) = 2^k * (syracuse^[k] x + 1) := by
    intro k
    induction k with
    | zero => exact ⟨⟨hx, hu, h1⟩, by simp⟩
    | succ k ih =>
      obtain ⟨⟨ho, hu', hd⟩, heq⟩ := ih
      obtain ⟨e1, hd'⟩ := step_one ho hu' hd
      have hstep := two_pow_syracuseExponent_mul_syracuse (syracuse^[k] x)
      rw [e1, pow_one] at hstep
      rw [iterate_succ_apply']
      refine ⟨⟨syracuse_odd _, (hasUnboundedOrbit_syracuse_iff_of_odd ho).2 hu', hd'⟩, ?_⟩
      rw [pow_succ, pow_succ]
      calc 3^k * 3 * (x+1) = 3 * (3^k * (x+1)) := by ring
        _ = 3 * (2^k * (syracuse^[k] x + 1)) := by rw [heq]
        _ = 2^k * (2 * syracuse (syracuse^[k] x) + 2) := by rw [hstep]; ring
        _ = 2^k * 2 * (syracuse (syracuse^[k] x) + 1) := by ring
  have hk := (key (x+1)).2
  have hdvd : 2^(x+1) ∣ 3^(x+1) * (x+1) := ⟨_, hk⟩
  have hcop : Nat.Coprime (2^(x+1)) (3^(x+1)) :=
    Nat.Coprime.pow (x+1) (x+1) (by norm_num)
  have h3 := hcop.dvd_of_dvd_mul_left hdvd
  have h4 := Nat.le_of_dvd (by omega) h3
  have h5 := Nat.lt_two_pow_self (n := x+1)
  omega

/-! ## The launched visitor along a minimum row -/

/-- Height of the visitor launched at phase `i₀` from `z` with price exponent `s`:
`h_{k+1} = h_k + d_{i₀+k} − e_k`, `e_k` the actual gap. -/
def height (d : Seq) (i₀ z s : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 => height d i₀ z s k + d (i₀+k) - syracuseExponent (syracuse^[k] z)

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- The launched visitor stays an aligned unit visitor with `K(Z_k) = 2^{h_k} U_k`. -/
theorem visitor_at (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s) :
    ∀ k, At a b n (i₀+k) (syracuse^[k] z) (height d i₀ z s k)
  | 0 => by simpa [height] using hz
  | k+1 => by
    have ih := visitor_at r hz k
    have hal := ih.allow r
    have hm := ih.move r (y := syracuse (syracuse^[k] z))
      (e := syracuseExponent (syracuse^[k] z)) (t := height d i₀ z s (k+1))
      (syracuse_odd _) (two_pow_syracuseExponent_mul_syracuse _)
      (by simp only [height]; omega)
    rw [show i₀ + (k+1) = i₀ + k + 1 by omega, iterate_succ_apply']
    exact hm

/-- The gap identity in height form: `h_{k+1} + e_k = h_k + d_{i₀+k}`. -/
theorem height_gap (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s) (k : ℕ) :
    height d i₀ z s (k+1) + syracuseExponent (syracuse^[k] z) =
      height d i₀ z s k + d (i₀+k) := by
  have hal := (visitor_at r hz k).allow r
  simp only [height]
  omega

/-! ## The concrete sequences of n-1c99f3c9e2 -/

/-- `U_k`, the minimum price of phase `i₀+k`. -/
noncomputable def vU (n : Seq) (i₀ k : ℕ) : ℝ := K (n (i₀+k))
/-- `w_k = 1/U_k`. -/
noncomputable def vw (n : Seq) (i₀ k : ℕ) : ℝ := 1 / vU n i₀ k
/-- `F_k w_k = ∑_{j ≥ k} w_j / 3`. -/
noncomputable def vW (n : Seq) (i₀ k : ℕ) : ℝ := ∑' j, vw n i₀ (j+k) / 3
/-- `F_k = ∑_{j ≥ k} w_j / (3 w_k)`. -/
noncomputable def vF (n : Seq) (i₀ k : ℕ) : ℝ := vU n i₀ k * vW n i₀ k
/-- `N_k = 2^{h_k} (X_k + 1) − Z_k`. -/
noncomputable def vN (d : Seq) (i₀ z s : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℝ :=
  (2:ℝ)^(height d i₀ z s k) * ((X k : ℝ) + 1) - ((syracuse^[k] z : ℕ) : ℝ)
/-- `E_k = w_k N_k / 2^{h_k}`. -/
noncomputable def vE (n d : Seq) (i₀ z s : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℝ :=
  vw n i₀ k * vN d i₀ z s X k / (2:ℝ)^(height d i₀ z s k)
/-- `P_k = w_k (U_k − X_k − 1)`. -/
noncomputable def vP (n : Seq) (i₀ : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℝ :=
  vw n i₀ k * (vU n i₀ k - X k - 1)
/-- `b_k = 2^{d} − 2 − q_k`, `q_k = 3 X_k + 1 − 2^{d} X_{k+1}`. -/
noncomputable def vb (d : Seq) (i₀ : ℕ) (X : ℕ → ℤ) (k : ℕ) : ℝ :=
  (2:ℝ)^(d (i₀+k)) - 2 - (3 * (X k : ℝ) + 1 - (2:ℝ)^(d (i₀+k)) * (X (k+1) : ℝ))
/-- The phase excess `d − 1`. -/
noncomputable def vx (d : Seq) (i₀ k : ℕ) : ℝ := (d (i₀+k) : ℝ) - 1

theorem vU_pos (r : Row a b n d) (i₀ k : ℕ) : 0 < vU n i₀ k :=
  (r.point _).score r.escape

theorem vw_pos (r : Row a b n d) (i₀ k : ℕ) : 0 < vw n i₀ k := by
  have := vU_pos r i₀ k
  unfold vw
  positivity

theorem vU_succ (r : Row a b n d) (i₀ k : ℕ) :
    vU n i₀ (k+1) = 3 / (2:ℝ)^(d (i₀+k)) * vU n i₀ k := by
  unfold vU
  rw [show i₀ + (k+1) = i₀ + k + 1 by omega]
  exact r.step _

theorem vw_succ (r : Row a b n d) (i₀ k : ℕ) :
    vw n i₀ (k+1) = (2:ℝ)^(d (i₀+k)) / 3 * vw n i₀ k := by
  have h := vU_pos r i₀ k
  unfold vw
  rw [vU_succ r]
  field_simp

theorem vx_nonneg (r : Row a b n d) {i₀ : ℕ} (k : ℕ) : 0 ≤ vx d i₀ k := by
  have h := r.pos (i₀+k)
  have h' : (1:ℝ) ≤ d (i₀+k) := by exact_mod_cast h
  unfold vx
  linarith

/-! ### `hrec` -/

theorem vF_mul_vw (r : Row a b n d) (i₀ k : ℕ) : vF n i₀ k * vw n i₀ k = vW n i₀ k := by
  have h := vU_pos r i₀ k
  unfold vF vw
  field_simp

theorem vW_succ {i₀ : ℕ} (hs : Summable (vw n i₀)) (k : ℕ) :
    vW n i₀ k = vw n i₀ k / 3 + vW n i₀ (k+1) := by
  have hg : Summable (fun j => vw n i₀ (j+k) / 3) :=
    ((summable_nat_add_iff k).mpr hs).div_const 3
  unfold vW
  rw [hg.tsum_eq_zero_add, zero_add]
  congr 1
  apply tsum_congr
  intro j
  rw [show j + 1 + k = j + (k+1) by omega]

/-- `hrec` of the abstract theorem, for the actual row. -/
theorem rec_identity (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) (k : ℕ) :
    vF n i₀ k * vw n i₀ k = vw n i₀ k / 3 + vF n i₀ (k+1) * vw n i₀ (k+1) := by
  rw [vF_mul_vw r, vF_mul_vw r]
  exact vW_succ hs k

/-! ### `hstep` -/

theorem step_algebra {w Z Z' X X' : ℝ} {h h' e D : ℕ}
    (hgap : h' + e = h + D) (hZ : (2:ℝ)^e * Z' = 3 * Z + 1) :
    3 * ((2:ℝ)^D / 3 * w * ((2:ℝ)^h' * (X' + 1) - Z') / (2:ℝ)^h' -
        w * ((2:ℝ)^h * (X + 1) - Z) / (2:ℝ)^h)
      = ((2:ℝ)^D - 2 - (3 * X + 1 - (2:ℝ)^D * X')) * w - w / (2:ℝ)^h := by
  have h2 : (2:ℝ)^h' * 2^e = 2^h * 2^D := by rw [← pow_add, ← pow_add, hgap]
  have k1 : (2:ℝ)^D * Z' / 2^h' = (3 * Z + 1) / 2^h := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-Z') * h2 + (2:ℝ)^h' * hZ
  have e1 : (2:ℝ)^D / 3 * w * ((2:ℝ)^h' * (X' + 1) - Z') / (2:ℝ)^h' =
      (2:ℝ)^D / 3 * w * (X' + 1) - w / 3 * ((2:ℝ)^D * Z' / 2^h') := by
    field_simp
  rw [e1, k1]
  field_simp
  ring

/-- `hstep` of the abstract theorem: `3 (E_{k+1} − E_k) = b_k w_k − w_k / 2^{h_k}`, from the actual
gap `2^{e} Z_{k+1} = 3 Z_k + 1` (identity (2) of n-1c99f3c9e2). -/
theorem step_identity (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s) (X : ℕ → ℤ)
    (k : ℕ) :
    3 * (vE n d i₀ z s X (k+1) - vE n d i₀ z s X k) =
      vb d i₀ X k * vw n i₀ k - vw n i₀ k / (2:ℝ)^(height d i₀ z s k) := by
  have hgap := height_gap r hz k
  have hZ : (2:ℝ)^(syracuseExponent (syracuse^[k] z)) * ((syracuse^[k+1] z : ℕ) : ℝ) =
      3 * ((syracuse^[k] z : ℕ) : ℝ) + 1 := by
    rw [iterate_succ_apply']
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse _
  unfold vE vN vb
  rw [vw_succ r]
  exact step_algebra hgap hZ

/-! ### `hEP`, `hP` -/

theorem vE_add_vP (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s) (X : ℕ → ℤ)
    (k : ℕ) :
    vE n d i₀ z s X k + vP n i₀ X k =
      1 - ((syracuse^[k] z : ℕ) : ℝ) / K (syracuse^[k] z) := by
  have hK : K (syracuse^[k] z) = (2:ℝ)^(height d i₀ z s k) * vU n i₀ k :=
    (visitor_at r hz k).2
  have hU := vU_pos r i₀ k
  rw [hK]
  unfold vE vN vP vw
  field_simp
  ring

/-- `hEP` of the abstract theorem: `E_k + P_k ≤ F_k w_k` (the reciprocal telescope). -/
theorem ep_le (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s) (hs : Summable (vw n i₀))
    (X : ℕ → ℤ) (k : ℕ) :
    vE n d i₀ z s X k + vP n i₀ X k ≤ vF n i₀ k * vw n i₀ k := by
  rw [vE_add_vP r hz X k, vF_mul_vw r]
  have hp := (visitor_at r hz k).1
  apply defect_le_of_partial hp.odd (hp.phase.hasUnboundedOrbit r.escape)
  intro m
  have hg : Summable (fun j => vw n i₀ (j+k) / 3) :=
    ((summable_nat_add_iff k).mpr hs).div_const 3
  calc ∑ j ∈ range m, 1 / (3 * K (syracuse^[j] (syracuse^[k] z)))
      ≤ ∑ j ∈ range m, vw n i₀ (j+k) / 3 := by
        apply sum_le_sum
        intro j _
        rw [← iterate_add_apply]
        have hv := visitor_at r hz (j+k)
        have hU := vU_pos r i₀ (j+k)
        have hge : vU n i₀ (j+k) ≤ K (syracuse^[j+k] z) := by
          have e2 : K (syracuse^[j+k] z) = (2:ℝ)^(height d i₀ z s (j+k)) * vU n i₀ (j+k) := hv.2
          rw [e2]
          exact le_mul_of_one_le_left hU.le (one_le_pow₀ (by norm_num))
        calc 1 / (3 * K (syracuse^[j+k] z)) ≤ 1 / (3 * vU n i₀ (j+k)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = vw n i₀ (j+k) / 3 := by unfold vw; ring
    _ ≤ ∑' j, vw n i₀ (j+k) / 3 :=
          hg.sum_le_tsum _ (fun j _ => by have := vw_pos r i₀ (j+k); positivity)
    _ = vW n i₀ k := rfl

/-- `hP` of the abstract theorem, from `X_k + 1 < U_k` (the chain sits strictly below its price). -/
theorem vP_pos (r : Row a b n d) {i₀ : ℕ} (X : ℕ → ℤ) (hX : ∀ k, (X k : ℝ) + 1 < vU n i₀ k)
    (k : ℕ) : 0 < vP n i₀ X k := by
  have h1 := vw_pos r i₀ k
  have h2 := hX k
  unfold vP
  apply mul_pos h1
  linarith

/-! ### `F ≥ 1` -/

theorem vw_ge (r : Row a b n d) (i₀ k j : ℕ) :
    (2/3:ℝ)^j * vw n i₀ k ≤ vw n i₀ (j+k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j + 1 + k = (j+k) + 1 by omega, vw_succ r]
    have hD : (2:ℝ) ≤ 2^(d (i₀+(j+k))) := by
      have := r.pos (i₀+(j+k))
      calc (2:ℝ) = 2^1 := by norm_num
        _ ≤ 2^(d (i₀+(j+k))) := pow_le_pow_right₀ (by norm_num) this
    have hw2 : 0 ≤ vw n i₀ (j+k) := (vw_pos r i₀ (j+k)).le
    have hint := mul_le_mul_of_nonneg_right hD hw2
    rw [pow_succ]
    nlinarith

theorem geom_third (M : ℕ) : ∑ j ∈ range M, (2/3:ℝ)^j / 3 = 1 - (2/3)^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- `F_k ≥ 1`, from `w_{j+1} ≥ 2 w_j / 3`. -/
theorem vF_ge_one (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) (k : ℕ) :
    1 ≤ vF n i₀ k := by
  have hw := vw_pos r i₀ k
  have hg : Summable (fun j => vw n i₀ (j+k) / 3) :=
    ((summable_nat_add_iff k).mpr hs).div_const 3
  have hpart : ∀ M, vw n i₀ k * (1 - (2/3:ℝ)^M) ≤ vW n i₀ k := by
    intro M
    rw [← geom_third, mul_sum]
    calc ∑ j ∈ range M, vw n i₀ k * ((2/3:ℝ)^j / 3)
        ≤ ∑ j ∈ range M, vw n i₀ (j+k) / 3 := by
          apply sum_le_sum
          intro j _
          have := vw_ge r i₀ k j
          linarith
      _ ≤ ∑' j, vw n i₀ (j+k) / 3 :=
          hg.sum_le_tsum _ (fun j _ => by have := vw_pos r i₀ (j+k); positivity)
      _ = vW n i₀ k := rfl
  have hFw := vF_mul_vw r i₀ k
  by_contra hlt
  have hF : vF n i₀ k < 1 := not_le.mp hlt
  have hWlt : vW n i₀ k < vw n i₀ k := by
    rw [← hFw]
    nlinarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hWlt) hw)
    (by norm_num : (2/3:ℝ) < 1)
  have h1 := hpart M
  rw [lt_div_iff₀ hw] at hM
  nlinarith

/-! ## The bound 92 for the actual row, visitor and chain -/

/-- **Mixed-tie high-interval bound 92 for the actual objects** (n-1c99f3c9e2). For the minimum
row `r`, a unit visitor launched at phase `i₀` and any integer chain `X` below the prices, if
`∑ w` converges, then on `[s₀, e₀)` cut into complete groups `[g q, g (q+1))`, `q < m`, and two
partial pieces, `∑ (d_k − 1)/F_k ≤ 92`. The identities `hrec`, `hEP`, `hP`, `hstep` and `F ≥ 1` are
proved here; the remaining hypotheses are the certificate bounds (4), `E > 0` at the first complete
group and heights `≥ 6`. -/
theorem high_interval_le_92_visitor (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s)
    (X : ℕ → ℤ) (hs : Summable (vw n i₀)) (hX : ∀ k, (X k : ℝ) + 1 < vU n i₀ k)
    {c : ℕ → ℝ} {g : ℕ → ℕ} {m s₀ e₀ : ℕ}
    (hg : Monotone g) (hs₀ : s₀ ≤ g 0) (he₀ : g m ≤ e₀)
    (hh : ∀ k, g 0 ≤ k → k < g m → 6 ≤ height d i₀ z s k)
    (hE0 : 0 < vE n d i₀ z s X (g 0))
    (hc : ∀ q < m, 0 < c q)
    (hb : ∀ q < m, ∑ k ∈ Ico (g q) (g (q+1)), vb d i₀ X k * vw n i₀ k = c q * vw n i₀ (g q))
    (hmass : ∀ q < m, ∑ k ∈ Ico (g q) (g (q+1)), vw n i₀ k ≤ 32 * c q * vw n i₀ (g q))
    (hexc : ∀ q < m,
      ∑ k ∈ Ico (g q) (g (q+1)), vx d i₀ k * vw n i₀ k ≤ 13 * c q * vw n i₀ (g q))
    (hpre : ∑ k ∈ Ico s₀ (g 0), vx d i₀ k ≤ 7)
    (hpost : ∑ k ∈ Ico (g m) e₀, vx d i₀ k ≤ 7) :
    ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ 92 :=
  MixedTieHighInterval.high_interval_le_92_conditional
    (fun k => vw_pos r i₀ k) (rec_identity r hs) (ep_le r hz hs X) (vP_pos r X hX)
    (step_identity r hz X) hg hs₀ he₀ hh (vx_nonneg r) hE0 hc hb hmass hexc
    (fun k _ _ => vF_ge_one r hs k) hpre hpost

/-- `hX` for a chain of unit minima (as `HLPhaseFlux.Chain.unit` provides): `X_k + 1 < U_k`. -/
theorem chain_below_price (r : Row a b n d) {i₀ : ℕ} {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) (k : ℕ) :
    (((X k : ℕ) : ℤ) : ℝ) + 1 < vU n i₀ k := by
  have hp := hXu k
  have hK : K (X k) = vU n i₀ k := by
    have := hp.2
    simp only [pow_zero, one_mul] at this
    exact this
  rw [← hK]
  have := add_one_lt hp.1.odd (hp.1.phase.hasUnboundedOrbit r.escape)
  exact_mod_cast this

/-- The bound 92 with the chain taken to be unit minima (e.g. `HLPhaseFlux.Chain.unit`, reindexed
from phase `i₀`): the hypothesis `X_k + 1 < U_k` is discharged. -/
theorem high_interval_le_92_unit_chain (r : Row a b n d) {i₀ z s : ℕ} (hz : At a b n i₀ z s)
    {X : Seq} (hXu : ∀ k, At a b n (i₀+k) (X k) 0) (hs : Summable (vw n i₀))
    {c : ℕ → ℝ} {g : ℕ → ℕ} {m s₀ e₀ : ℕ}
    (hg : Monotone g) (hs₀ : s₀ ≤ g 0) (he₀ : g m ≤ e₀)
    (hh : ∀ k, g 0 ≤ k → k < g m → 6 ≤ height d i₀ z s k)
    (hE0 : 0 < vE n d i₀ z s (fun k => (X k : ℤ)) (g 0))
    (hc : ∀ q < m, 0 < c q)
    (hb : ∀ q < m, ∑ k ∈ Ico (g q) (g (q+1)),
      vb d i₀ (fun k => (X k : ℤ)) k * vw n i₀ k = c q * vw n i₀ (g q))
    (hmass : ∀ q < m, ∑ k ∈ Ico (g q) (g (q+1)), vw n i₀ k ≤ 32 * c q * vw n i₀ (g q))
    (hexc : ∀ q < m,
      ∑ k ∈ Ico (g q) (g (q+1)), vx d i₀ k * vw n i₀ k ≤ 13 * c q * vw n i₀ (g q))
    (hpre : ∑ k ∈ Ico s₀ (g 0), vx d i₀ k ≤ 7)
    (hpost : ∑ k ∈ Ico (g m) e₀, vx d i₀ k ≤ 7) :
    ∑ k ∈ Ico s₀ e₀, vx d i₀ k / vF n i₀ k ≤ 92 :=
  high_interval_le_92_visitor r hz (fun k => (X k : ℤ)) hs (chain_below_price r hXu)
    hg hs₀ he₀ hh hE0 hc hb hmass hexc hpre hpost

end CollatzConjecture.MixedTieVisitorBridge
