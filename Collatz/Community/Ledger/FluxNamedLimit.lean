import Collatz.Community.Ledger.UniformOddTargetLimits

/-! # flux-hub: the density of an invariant set is an explicit linear flux

For `f : ℕ → [0,1]` invariant under the shortcut map `T`, with negligible shifts,
`Av f → (∑' x, f x * D x) / (∑' x, D x)`, and `∑' x, D x < 0`.
Corollary: if `f` vanishes below `X`, `|density| ≤ (∑' x, E (x + X)) / |∑' D|`. -/

namespace CollatzConjecture.FluxNamedLimit
open TaoDensity InvariantDensity Ceiling Filter Topology

lemma fD_summable (f : ℕ → ℝ) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) :
    Summable fun x => f x * D x :=
  Summable.of_norm_bounded E_summable fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f0 x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (f1 x)).trans (abs_D_le x)

/-- `flux_limit` with the limit named: it is `2 ∑' f D`. -/
lemma flux_limit_eq {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hT : ∀ x, f (T x) = f x)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) : Tendsto (fun M : ℕ =>
      Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 (2 * ∑' x, f x * D x)) := by
  have e2 : ∀ x, f (2 * x) = f x := fun x => by rw [← hT (2 * x), T_even]
  have e3 : ∀ s, f (3 * s + 2) = f (2 * s + 1) := fun s => by
    have := T_odd (odd_two_mul_add_one s)
    rw [← hT (2 * s + 1), show T (2 * s + 1) = 3 * s + 2 by omega]
  have hσ := (fD_summable f f0 f1).hasSum.tendsto_sum_nat
  have F := hσ.comp (tendsto_mul_nat (c := 6) (by norm_num))
  have w1 := window f0 f1 e2 hd (a := 2) (b := 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have w2 := window f0 f1 e2 hd (a := 3) (b := 6) (e := 0) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one
  have g := (F.sub (w1.sub w2)).const_mul 2
  have ab : Tendsto (fun M : ℕ => (∑ j ∈ Finset.Ico (2 * M) (3 * M), f j / j -
      ∑ j ∈ Finset.Ico (3 * M) (6 * M), f j / j) - Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [near f0 f1 ⟨two_pos, dil_two (hd 1) e2⟩ ⟨three_pos, dil_three (hd 1) e2 e3⟩
      (ε / 17) (by positivity), eventually_gt_atTop 0] with M hM M0
    have a1 := abel (Av f M) (ε / 17) M (2 * M) (3 * M) M0 (by omega) (by omega) (by omega) hM
    have a2 := abel (Av f M) (ε / 17) M (3 * M) (6 * M) M0 (by omega) (by omega) (by omega) hM
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [abs_le] at a1 a2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have := (g.sub ab)
  simp only [sub_zero] at this
  refine this.congr fun M => ?_
  simp only [Function.comp, flux f hT M]
  ring_nf

/-- **Density = explicit flux quotient.** -/
theorem density_eq_flux {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hT : ∀ x, f (T x) = f x)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) :
    (∑' x, D x) < 0 ∧ Tendsto (Av f) atTop (𝓝 ((∑' x, f x * D x) / ∑' x, D x)) := by
  have hσ := flux_limit_eq f0 f1 hT hd
  have h1 := flux_limit_eq (f := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ => rfl) (fun u => by
      have : dis (fun _ => (1 : ℝ)) u = fun _ => 0 := by funext n; simp [dis]
      rw [this]; exact tendsto_const_nhds)
  simp only [one_mul] at h1
  have one : ∀ᶠ M : ℕ in atTop, Av (fun _ => 1) M = 1 := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp [Av, this]
  have hc : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ)) atTop (𝓝 (2 * ∑' x, D x)) :=
    h1.congr' (by filter_upwards [one] with M hM; rw [hM, one_mul])
  have neg : 2 * ∑' x, D x ≤ -1 / 12 :=
    le_of_tendsto hc (by filter_upwards [eventually_gt_atTop 0] with M hM using harm_const hM)
  have τ0 : 2 * ∑' x, D x ≠ 0 := by linarith
  refine ⟨by linarith, ?_⟩
  have := hσ.div hc τ0
  rw [mul_div_mul_left _ _ (two_ne_zero)] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_div_cancel_right₀ _ ((harm_const hM).trans_lt (by norm_num)).ne

/-- **Tail bound.** An invariant `f` vanishing on `[0, X)` has mean at most the `E`-tail beyond `X`
over `|∑' D|`. -/
theorem density_le_tail {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (hT : ∀ x, f (T x) = f x)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) (X : ℕ) (hX : ∀ x, x < X → f x = 0) :
    ∃ d, Tendsto (Av f) atTop (𝓝 d) ∧ d ≤ (∑' x, E (x + X)) / -(∑' x, D x) := by
  obtain ⟨neg, h⟩ := density_eq_flux f0 f1 hT hd
  refine ⟨_, h, ?_⟩
  have hs := fD_summable f f0 f1
  have split : ∑' x, f x * D x = ∑' x, f (x + X) * D (x + X) := by
    rw [← hs.sum_add_tsum_nat_add X]
    have : ∑ i ∈ Finset.range X, f i * D i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hX i (Finset.mem_range.mp hi), zero_mul]
    rw [this, zero_add]
  have bound : -(∑' x, f (x + X) * D (x + X)) ≤ ∑' x, E (x + X) := by
    rw [← tsum_neg]
    refine Summable.tsum_le_tsum (fun x => ?_) ((summable_nat_add_iff X).mpr hs).neg
      ((summable_nat_add_iff X).mpr E_summable)
    have := abs_D_le (x + X)
    have a := f0 (x + X); have b := f1 (x + X)
    have : -(f (x + X) * D (x + X)) ≤ |f (x + X) * D (x + X)| := neg_le_abs _
    rw [abs_mul, abs_of_nonneg a] at this
    nlinarith [abs_nonneg (D (x + X))]
  rw [div_eq_mul_inv, div_eq_mul_inv, split, show (∑' x, f (x + X) * D (x + X)) * (∑' x, D x)⁻¹ =
      (-(∑' x, f (x + X) * D (x + X))) * (-(∑' x, D x))⁻¹ by rw [inv_neg]; ring]
  exact mul_le_mul_of_nonneg_right bound (inv_nonneg.mpr (by linarith))

/-- Shifts are negligible for every `shortcutStep`-invariant `f` (the merging step of `invariant_mean`). -/
lemma dis_of_inv {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (hT : ∀ x, f (shortcutStep x) = f x) (u : ℕ) : Tendsto (dis f u) atTop (𝓝 0) := by
  have it : ∀ k x, f (shortcutStep^[k] x) = f x := fun k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, ih, hT]
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, h⟩ := MergingTheorem.merging_theorem u (ε / 2) (by positivity)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have N1 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have nn : 0 ≤ dis f u N := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) N1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  unfold dis
  rw [div_le_iff₀ N1]
  refine le_trans ?_ (h N (by omega))
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases c : AdjacentMergeFraction.Merges u x
  · obtain ⟨k, hk⟩ := c
    rw [← it k (x + u), ← hk, it, sub_self, abs_zero]
    positivity
  · rw [ite_eq_left c, abs_le]
    push_cast
    constructor <;> linarith [f0 x, f1 x, f0 (x + u), f1 (x + u)]

/-- **Non-reach corollary.** If `P` is `shortcutStep`-invariant and fails on `[0, X)`, its density
is at most `(∑' x, E (x + X)) / |∑' D|`. -/
theorem invariant_set_density_le_tail (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m, P m ↔ P (shortcutStep m)) (X : ℕ) (hX : ∀ x, x < X → ¬ P x) :
    ∃ d, Tendsto (fun N : ℕ => (((Finset.range N).filter P).card : ℝ) / N) atTop (𝓝 d) ∧
      d ≤ (∑' x, E (x + X)) / -(∑' x, D x) := by
  set f : ℕ → ℝ := fun x => if P x then 1 else 0
  have f0 : ∀ x, 0 ≤ f x := fun x => ite_nonneg zero_le_one le_rfl
  have f1 : ∀ x, f x ≤ 1 := fun x => ite_le_one le_rfl zero_le_one
  have hT : ∀ x, f (shortcutStep x) = f x := fun x => if_congr (hP x).symm rfl rfl
  obtain ⟨d, hd, hle⟩ := density_le_tail f0 f1 hT (dis_of_inv f0 f1 hT) X
    fun x hx => ite_eq_right (hX x hx)
  refine ⟨d, ?_, hle⟩
  have e : ∀ N : ℕ, Av f N = (((Finset.range N).filter P).card : ℝ) / N := fun N => by
    simp only [Av, f]; rw [Finset.sum_boole]
  exact hd.congr e

/-! ## Non-reach starts

`shortcutStep` fixes `0`, which never reaches `1`, so the non-reach corollary is stated for the
positive non-reach starts `0 < x ∧ ¬ ∃ k, shortcutStep^[k] x = 1`, which are still invariant. -/

/-- Positive starts whose shortcut orbit never reaches `1`. -/
def NonReach (x : ℕ) : Prop := 0 < x ∧ ¬ ∃ k, shortcutStep^[k] x = 1

lemma nonReach_iff (m : ℕ) : NonReach m ↔ NonReach (shortcutStep m) := by
  have pos : 0 < m ↔ 0 < shortcutStep m := by
    unfold shortcutStep
    split_ifs with h
    · rcases h with ⟨r, rfl⟩; omega
    · omega
  have reach : (∃ k, shortcutStep^[k] m = 1) ↔ ∃ k, shortcutStep^[k] (shortcutStep m) = 1 := by
    constructor
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · have : m = 1 := hk
        subst this
        exact ⟨1, by decide⟩
      · exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  unfold NonReach
  rw [pos, reach]

/-- **Non-reach tail bound.** If every positive start below `X` reaches `1`, the density of the
positive non-reach starts exists and is at most `(∑' x, E (x + X)) / |∑' D|`. -/
theorem nonReach_density_le_tail [DecidablePred NonReach] (X : ℕ)
    (hver : ∀ x, 0 < x → x < X → ∃ k, shortcutStep^[k] x = 1) :
    ∃ d, Tendsto (fun N : ℕ => (((Finset.range N).filter NonReach).card : ℝ) / N) atTop (𝓝 d) ∧
      d ≤ (∑' x, E (x + X)) / -(∑' x, D x) := by
  exact invariant_set_density_le_tail NonReach nonReach_iff X fun x hx h => h.2 (hver x h.1 hx)

/-- **Non-reach density as a flux quotient.** -/
theorem nonReach_density_eq [DecidablePred NonReach] :
    Tendsto (fun N : ℕ => (((Finset.range N).filter NonReach).card : ℝ) / N) atTop
      (𝓝 ((∑' x, if NonReach x then D x else 0) / ∑' x, D x)) := by
  set f : ℕ → ℝ := fun x => if NonReach x then 1 else 0
  have f0 : ∀ x, 0 ≤ f x := fun x => ite_nonneg zero_le_one le_rfl
  have f1 : ∀ x, f x ≤ 1 := fun x => ite_le_one le_rfl zero_le_one
  have hT : ∀ x, f (shortcutStep x) = f x := fun x => if_congr (nonReach_iff x).symm rfl rfl
  have h := (density_eq_flux f0 f1 hT (dis_of_inv f0 f1 hT)).2
  have e : ∀ N : ℕ, Av f N = (((Finset.range N).filter NonReach).card : ℝ) / N := fun N => by
    simp only [Av, f]; rw [Finset.sum_boole]
  have e' : (fun x => f x * D x) = fun x => if NonReach x then D x else 0 := by
    funext x; simp only [f, ite_mul, one_mul, zero_mul]
  rw [e'] at h
  exact h.congr e

/-! ## The tree identity

For odd `z` not on a cycle, the label `f = 1_{A_z}` of the starts whose orbit passes through `z`
is invariant under doubling and under every odd step except the one at `z`, where it drops from
`1` to `0`. The landed `amended_flux` turns that single defect into the term `H z`. -/

/-- The constant function's flux tends to `2 ∑' D`, which is `≤ -1/12`. -/
lemma const_flux : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ)) atTop (𝓝 (2 * ∑' x, D x)) ∧
      2 * ∑' x, D x ≤ -1 / 12 := by
  have h1 := flux_limit_eq (f := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ => rfl) (fun u => by
      have : dis (fun _ => (1 : ℝ)) u = fun _ => 0 := by funext n; simp [dis]
      rw [this]; exact tendsto_const_nhds)
  simp only [one_mul] at h1
  have one : ∀ᶠ M : ℕ in atTop, Av (fun _ => 1) M = 1 := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp [Av, this]
  have hc : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ)) atTop (𝓝 (2 * ∑' x, D x)) :=
    h1.congr' (by filter_upwards [one] with M hM; rw [hM, one_mul])
  exact ⟨hc, le_of_tendsto hc (by filter_upwards [eventually_gt_atTop 0] with M hM using harm_const hM)⟩

/-- `corrected_limit` with the limit named: `2 (∑' f D + ∑_{s<R} correction f s)`. -/
lemma corrected_limit_eq {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (e2 : ∀ x, f (2*x) = f x) {R : ℕ} (e3 : ∀ s ≥ R, diff3 f s = 0)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) : Tendsto (fun M : ℕ =>
      Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop
      (𝓝 (2 * ((∑' x, f x * D x) + ∑ s ∈ Finset.range R, correction f s))) := by
  have hσ := (fD_summable f f0 f1).hasSum.tendsto_sum_nat
  have c : ∀ s ≥ R, correction f s = 0 := by
    intro s hs
    rw [correction,e3 s hs,zero_mul]
  have F := (hσ.comp (tendsto_mul_nat (c := 6) (by norm_num))).add_const
    (∑ s ∈ Finset.range R, correction f s)
  have w1 := window f0 f1 e2 hd (a := 2) (b := 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have w2 := window f0 f1 e2 hd (a := 3) (b := 6) (e := 0) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one
  have g := (F.sub (w1.sub w2)).const_mul 2
  have ab : Tendsto (fun M : ℕ => (∑ j ∈ Finset.Ico (2 * M) (3 * M), f j / j -
      ∑ j ∈ Finset.Ico (3 * M) (6 * M), f j / j) - Av f M * (∑ j ∈ Finset.Ico (2 * M) (3 * M), 1 / (j : ℝ) -
        ∑ j ∈ Finset.Ico (3 * M) (6 * M), 1 / (j : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [near f0 f1 ⟨two_pos, dil_two (hd 1) e2⟩ ⟨three_pos, late_three (hd 1) e2 e3⟩
      (ε / 17) (by positivity), eventually_gt_atTop 0] with M hM M0
    have a1 := abel (Av f M) (ε / 17) M (2 * M) (3 * M) M0 (by omega) (by omega) (by omega) hM
    have a2 := abel (Av f M) (ε / 17) M (3 * M) (6 * M) M0 (by omega) (by omega) (by omega) hM
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [abs_le] at a1 a2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have := g.sub ab
  simp only [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop R] with M hM
  simp only [Function.comp]
  rw [← finite_defect c (by omega : R ≤ 2*M),amended_flux f e2 M]
  ring_nf

/-- **Corrected density as a flux quotient.** A `[0,1]`-label invariant under doubling, whose odd
steps change it only below `R`, has density `(∑' f D + ∑_{s<R} correction f s) / ∑' D`. -/
theorem corrected_density_eq {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (e2 : ∀ x, f (2*x) = f x) {R : ℕ} (e3 : ∀ s ≥ R, diff3 f s = 0)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) :
    Tendsto (Av f) atTop (𝓝 (((∑' x, f x * D x) + ∑ s ∈ Finset.range R, correction f s) / ∑' x, D x)) := by
  obtain ⟨hc, neg⟩ := const_flux
  have τ0 : 2 * ∑' x, D x ≠ 0 := by linarith
  have := (corrected_limit_eq f0 f1 e2 e3 hd).div hc τ0
  rw [mul_div_mul_left _ _ (two_ne_zero)] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_div_cancel_right₀ _ ((harm_const hM).trans_lt (by norm_num)).ne

/-- The starts whose shortcut orbit passes through `z`. -/
def PassesThrough (z x : ℕ) : Prop := ∃ k, T^[k] x = z

/-- **Tree identity.** For odd `z` not on a cycle (`T z` does not pass through `z`), the starts
passing through `z` have density `(H z − ∑'_{x ∈ A_z} D x) / |∑' D|`.
(With the unproved value `∑' D = ½ log (3/4)` this is `(2 / log (4/3)) (H z − ∑'_{A_z} D)`.) -/
theorem tree_identity [DecidablePred (PassesThrough z)] (hz : Odd z)
    (hcyc : ¬ PassesThrough z (T z)) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (PassesThrough z)).card : ℝ) / N) atTop
      (𝓝 ((H z - ∑' x, if PassesThrough z x then D x else 0) / -(∑' x, D x))) := by
  set f : ℕ → ℝ := fun x => if PassesThrough z x then 1 else 0
  have f0 : ∀ x, 0 ≤ f x := fun x => ite_nonneg zero_le_one le_rfl
  have f1 : ∀ x, f x ≤ 1 := fun x => ite_le_one le_rfl zero_le_one
  have back : ∀ x, x ≠ z → (PassesThrough z (T x) ↔ PassesThrough z x) := fun x hx => by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · exact absurd hk hx
      · exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
  have e2 : ∀ x, f (2*x) = f x := fun x => by
    have : 2 * x ≠ z := fun h => by rw [← h] at hz; exact Nat.not_even_iff_odd.mpr hz (even_two_mul x)
    have i : PassesThrough z (2*x) ↔ PassesThrough z x := by
      rw [← back _ this, T_even]
    exact if_congr i rfl rfl
  have late : ∀ x > z, f (T x) = f x := fun x hx =>
    if_congr (back x (by omega)) rfl rfl
  have hT' : ∀ s, f (3*s+2) = f (T (2*s+1)) := fun s => by
    have := T_odd (odd_two_mul_add_one s)
    rw [show T (2*s+1) = 3*s+2 by omega]
  have e3 : ∀ s ≥ z, diff3 f s = 0 := fun s hs => by
    rw [diff3, hT', late _ (by omega), sub_self]
  obtain ⟨m, rfl⟩ := hz
  have corr : ∑ s ∈ Finset.range (2*m+1), correction f s = -H (2*m+1) := by
    rw [Finset.sum_eq_single m]
    · have p : f (2*m+1) = 1 := ite_eq_left ⟨0, rfl⟩
      have q : f (T (2*m+1)) = 0 := ite_eq_right hcyc
      rw [correction, diff3, hT', p, q]; ring
    · intro s _ hs
      have : f (T (2*s+1)) = f (2*s+1) := if_congr (back (2*s+1) (by omega)) rfl rfl
      rw [correction, diff3, hT', this, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have h := corrected_density_eq f0 f1 e2 e3 (late_shift f0 f1 _ late)
  rw [corr] at h
  have e : ∀ N : ℕ, Av f N = (((Finset.range N).filter (PassesThrough (2*m+1))).card : ℝ) / N :=
    fun N => by simp only [Av, f]; rw [Finset.sum_boole]
  have e' : (fun x => f x * D x) = fun x => if PassesThrough (2*m+1) x then D x else 0 := by
    funext x; simp only [f, ite_mul, one_mul, zero_mul]
  rw [e'] at h
  have v : ((∑' x, if PassesThrough (2*m+1) x then D x else 0) + -H (2*m+1)) / ∑' x, D x =
      (H (2*m+1) - ∑' x, if PassesThrough (2*m+1) x then D x else 0) / -(∑' x, D x) := by
    rw [div_neg, ← neg_div]; ring
  rw [v] at h
  exact h.congr e

end CollatzConjecture.FluxNamedLimit

#print axioms CollatzConjecture.FluxNamedLimit.density_eq_flux
#print axioms CollatzConjecture.FluxNamedLimit.density_le_tail
#print axioms CollatzConjecture.FluxNamedLimit.invariant_set_density_le_tail
#print axioms CollatzConjecture.FluxNamedLimit.nonReach_density_le_tail
#print axioms CollatzConjecture.FluxNamedLimit.nonReach_density_eq
#print axioms CollatzConjecture.FluxNamedLimit.corrected_density_eq
#print axioms CollatzConjecture.FluxNamedLimit.tree_identity
