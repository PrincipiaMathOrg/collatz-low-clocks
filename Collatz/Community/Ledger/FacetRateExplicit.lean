import Collatz.Community.Ledger.ApartDominationEffective

/-
An explicit uniform rate for fabianfranz's `PrefixLandingLaw.facet_event`.

All mathematics is fabianfranz's (MovingLandingLaw, PrefixLandingLaw,
PairMergeRate; note n-f9ba7eb966) and jtsonis's (InvariantDensity,
UniformOddTargetLimits, PairChainDescent), with the port of Lech Mazur's
explicit mixing constant (TaoNaturalDensity.h_osc). This file re-proves the
triangular-array limit theorem `MovingLanding.moving_average` as a single
finite inequality on one row, using fabianfranz's quantitative
`PairMergeRate.quantitative_shift` in place of the rate-free
`MergingTheorem.lim_eq_zero`, an elementary pigeonhole choice of a near-unit
ratio 3^p/2^m in place of `choose_ratio`, and an explicit tail of the summable
error `TaoDensity.E`. No sorry, no native_decide, standard axioms only.

* `moving_q`: one-row `moving_average`, |Av g M - v| ≤ nearErr (explicit).
* `facetRate_Λ₀`: for any constant `Cp` of `quantitative_shift` and any mixing
  constant `C`, the closed form `Λ₀ Cp C` is a rate for `facet_event`.
* `facetRate_explicit`: `∃ Cp, ShiftConst Cp ∧ FacetRate (Λ₀ Cp Ch)`.
* `apart_domination_explicit`: fabianfranz's `apart_domination` for all
  k ≥ K₀ k₁ C Cp ε (closed form), via `ApartDominationEffective.apart_domination_rate`.

The dependency closure of `apart_domination_explicit` contains none of
`facet_event`, `late_event`, `moving_average`, `Rows.shift`, `Rows.nearby`,
`choose_ratio`, `merged_by_fixed_time`, `MergingTheorem.lim_eq_zero`.
The only non-numeric constants left are the absolute existential constants
`Cp` (`quantitative_shift`) and `C₁, k₁, C` (`facet_gate_bound`, `facet_transfer`).
-/

namespace CollatzConjecture.Ceiling.FacetRateExplicit
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding Erdos1135.Tao
open scoped Classical

/-! ## One row -/

/-- The hypotheses of `MovingLanding.Rows` for a single row. -/
structure Row (R : ℕ) (g : ℕ → ℝ) : Prop where
  low : ∀ x, 0 ≤ g x
  high : ∀ x, g x ≤ 1
  twice : ∀ x, g (2*x) = g x
  step : ∀ x, R < x → g (T x) = g x

/-- The `h_osc` property for a constant `C` (Mazur/Tao mixing). -/
def Osc (C : ℝ) : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| ≤ 3 ^ n * (C / (m : ℝ) ^ 6)

/-- The explicit constant of `TaoNaturalDensity.h_osc`. -/
noncomputable def Ch : ℝ := Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient + 1

lemma Ch_pos : 0 < Ch := by unfold Ch; positivity

/-- `h_osc` with its explicit constant (same proof as `TaoDensity.h_osc`). -/
theorem osc_Ch : Osc Ch := by
  intro m n hm hmn
  have key := Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six n m hm hmn
  have e : ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| =
      3 ^ n * syracFineScaleOscillation m n := by
    unfold syracFineScaleOscillation taoZModPowOscillation
    rw [← sum_range_zmod n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zmodPowFiberSum_syracPMFMassVector_eq_projection hmn, taoZModThreeProjection_natCast]
    unfold h zmodPowFiberAverageScale
    rw [← abs_of_pos (show (0 : ℝ) < 3 ^ n by positivity), ← abs_mul,
      abs_of_pos (show (0 : ℝ) < 3 ^ n by positivity)]
    congr 1
    push_cast
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
  unfold Ch
  gcongr
  linarith

/-! ## Harmonic sums on a window -/

lemma harm_le (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log B - Real.log A ≤ ∑ j ∈ Ico A B, 1/(j:ℝ) ∧
      ∑ j ∈ Ico A B, 1/(j:ℝ) ≤ Real.log B - Real.log A + 1/A - 1/B := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hB ih =>
    have b0 : (0:ℝ) < B := by exact_mod_cast (lt_of_lt_of_le hA hB)
    rw [Finset.sum_Ico_succ_top hB]
    have l1 : Real.log ((B+1:ℕ):ℝ) - Real.log B ≤ 1/B := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((B+1:ℕ):ℝ)/B by positivity)
      rw [Real.log_div (by positivity) b0.ne'] at this
      push_cast at this ⊢
      have e : ((B:ℝ)+1)/B - 1 = 1/B := by field_simp; ring
      linarith
    have l2 : 1/((B+1:ℕ):ℝ) ≤ Real.log ((B+1:ℕ):ℝ) - Real.log B := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (B:ℝ)/((B+1:ℕ):ℝ) by positivity)
      rw [Real.log_div b0.ne' (by positivity)] at this
      push_cast at this ⊢
      have e : (B:ℝ)/(B+1) - 1 = -(1/(B+1)) := by field_simp; ring
      linarith
    constructor <;> linarith [ih.1, ih.2]

lemma harm_window (a b M : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hM : 0 < M) :
    |∑ j ∈ Ico (a*M) (b*M), 1/(j:ℝ) - (Real.log b - Real.log a)| ≤ 1/M := by
  have A1 : 1 ≤ a*M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨u,v⟩ := harm_le (a*M) (b*M) A1 (Nat.mul_le_mul_right _ hab)
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have e : Real.log ((b*M:ℕ):ℝ) - Real.log ((a*M:ℕ):ℝ) = Real.log b - Real.log a := by
    push_cast
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast ha.trans hab
    rw [Real.log_mul (by linarith) M0.ne', Real.log_mul (by linarith) M0.ne']
    ring
  rw [e] at u v
  have w : 1/((a*M:ℕ):ℝ) ≤ 1/M := by
    push_cast
    exact one_div_le_one_div_of_le M0 (le_mul_of_one_le_left M0.le a1)
  have z : 0 ≤ 1/((b*M:ℕ):ℝ) := by positivity
  rw [abs_le]; constructor <;> linarith

/-! ## An explicit tail for the summable error `E`

The shell estimate is the one inside jtsonis's / the port's `TaoDensity.E_summable`,
copied with the constant `C` as a parameter. -/

lemma shell_E {C : ℝ} (hC : 0 < C) (osc : Osc C) (L : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), E n ≤
      (5 * C + 9 * C) * (1 / (L : ℝ) ^ 6) + 9 * (1 + C) * (1 / 3 : ℝ) ^ L := by
  have p0 : (0 : ℝ) < 3 ^ L := by positivity
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold E
  rw [Finset.sum_add_distrib]
  have A : ∑ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), e1 z ≤ 5 * C * (1 / (L : ℝ) ^ 6) := by
    have : ∀ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), e1 z ≤
        1 / (2 * 3 ^ L) * |h (L + 2) (2 * z) - h (L + 1) (2 * z)| := by
      intro z hz
      obtain ⟨z1, z2⟩ := Finset.mem_Ico.mp hz
      have k1 : kk z = L + 1 := by unfold kk; rw [shell_kk z1 z2]
      have z1' : (3 : ℝ) ^ L ≤ z := by exact_mod_cast z1
      have k2 : kk (2 * z) = L + 1 ∨ kk (2 * z) = L + 2 := by
        unfold kk
        rcases lt_or_ge (2 * z) (3 ^ (L + 1)) with c | c
        · left; rw [shell_kk (by omega) c]
        · right; rw [shell_kk c (by rw [pow_succ]; omega)]
      unfold e1
      rw [k1]
      rcases k2 with k2 | k2 <;> rw [k2]
      · rw [sub_self, abs_zero, zero_div]; positivity
      · rw [div_eq_inv_mul, ← one_div]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        push_cast
        gcongr
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    have s : ∑ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), |h (L + 2) (2 * z) - h (L + 1) (2 * z)| ≤
        3 ^ (L + 2) * (C / ((L + 1 : ℕ) : ℝ) ^ 6) := by
      refine le_trans ?_ (osc (L + 1) (L + 2) (by omega) (by omega))
      rw [← Finset.sum_image (g := fun z => 2 * z) (f := fun a => |h (L + 2) a - h (L + 1) a|)
        (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => abs_nonneg _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      have := (Finset.mem_Ico.mp hz).2
      rw [Finset.mem_range, pow_succ]; omega
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
    have m : C / ((L + 1 : ℕ) : ℝ) ^ 6 ≤ C * (1 / (L : ℝ) ^ 6) := by
      rw [mul_one_div]; push_cast; gcongr; linarith
    have e : 1 / (2 * 3 ^ L) * (3 ^ (L + 2) * (C / ((L + 1 : ℕ) : ℝ) ^ 6)) =
        9 / 2 * (C / ((L + 1 : ℕ) : ℝ) ^ 6) := by rw [pow_add]; field_simp; norm_num
    rw [e]
    have : 0 ≤ C * (1 / (L : ℝ) ^ 6) := by positivity
    linarith
  have B : ∑ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), (if 3 * ((2 * z - 1) / 3) + 1 = 2 * z then
      e2 (Nat.log 3 z) ((2 * z - 1) / 3) else 0) ≤
      9 * C * (1 / (L : ℝ) ^ 6) + 9 * (1 + C) * (1 / 3 : ℝ) ^ L := by
    rw [← Finset.sum_filter]
    set Z := (Finset.Ico (3 ^ L) (3 ^ (L + 1))).filter fun z => 3 * ((2 * z - 1) / 3) + 1 = 2 * z
    have b : ∀ z ∈ Z, e2 (Nat.log 3 z) ((2 * z - 1) / 3) ≤
        (fun x => 3 / 3 ^ L * |h (L + 1) x - h L x| + 3 / 9 ^ L * (h (L + 1) x + |h (L + 1) x - h L x|))
          ((2 * z - 1) / 3) := by
      intro z hz
      obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
      obtain ⟨z1, z2⟩ := Finset.mem_Ico.mp hz
      rw [shell_kk z1 z2]
      generalize (2 * z - 1) / 3 = x at *
      obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
      have x1 : 3 ^ M ≤ x := by rw [pow_succ] at z1; omega
      have x2 : x < 3 ^ (M + 1 + 1) := by omega
      have x1' : (3 : ℝ) ^ (M + 1) / 3 ≤ x := by
        rw [pow_succ, mul_div_assoc, div_self (by norm_num), mul_one]; exact_mod_cast x1
      have k : kk x = M + 1 ∨ kk x = M + 1 + 1 := by
        unfold kk
        rcases lt_or_ge x (3 ^ (M + 1)) with c | c
        · left; rw [shell_kk x1 c]
        · right; rw [shell_kk c x2]
      have hx : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x1'
      unfold e2
      refine add_le_add ?_ ?_
      · rcases k with k | k <;> rw [k]
        · rw [sub_self, abs_zero, zero_div]; positivity
        · rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [inv_le_comm₀ hx (by positivity), inv_div]; exact x1'
      · rw [div_eq_inv_mul]
        refine mul_le_mul ?_ ?_ (h_nonneg _ _) (by positivity)
        · rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
          have : ((3 : ℝ) ^ (M + 1) / 3) * (3 * (3 ^ (M + 1) / 3)) ≤ x * (3 * x + 1) :=
            mul_le_mul x1' (by linarith) (by positivity) hx.le
          refine le_trans (le_of_eq ?_) this
          rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring
        · linarith [neg_abs_le (h (M + 1 + 1) x - h (M + 1) x)]
    refine (Finset.sum_le_sum b).trans ?_
    rw [← Finset.sum_image (s := Z) (g := fun z => (2 * z - 1) / 3)
      (f := fun x => 3 / 3 ^ L * |h (L + 1) x - h L x| +
        3 / 9 ^ L * (h (L + 1) x + |h (L + 1) x - h L x|)) (fun a ha b hb e => by
          have h1 := (Finset.mem_filter.mp ha).2
          have h2 := (Finset.mem_filter.mp hb).2
          simp only at e; omega)]
    have o := osc L (L + 1) hL (by omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (3 ^ (L + 1)))
      (fun x hx => ?_) fun x _ _ => ?_).trans ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
      have := (Finset.mem_Ico.mp hz).2
      rw [Finset.mem_range]; omega
    · have := h_nonneg (L + 1) x; positivity
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h_sum]
      have q6 : C / (L : ℝ) ^ 6 ≤ C := div_le_self hC.le (one_le_pow₀ (by exact_mod_cast hL))
      have o2 : (3 : ℝ) ^ (L + 1) + ∑ x ∈ Finset.range (3 ^ (L + 1)), |h (L + 1) x - h L x| ≤
          3 ^ (L + 1) * (1 + C) := by
        have := mul_le_mul_of_nonneg_left q6 (show (0 : ℝ) ≤ 3 ^ (L + 1) by positivity)
        linarith
      refine (add_le_add (mul_le_mul_of_nonneg_left o (by positivity))
        (mul_le_mul_of_nonneg_left o2 (by positivity))).trans (le_of_eq ?_)
      rw [show (9 : ℝ) ^ L = 3 ^ L * 3 ^ L by rw [← mul_pow]; norm_num, one_div_pow, pow_succ]
      field_simp
      ring
  refine (add_le_add A B).trans (le_of_eq (by ring))


lemma three_pow_ge (L : ℕ) (hL : 1 ≤ L) : L*(L+1) ≤ 3^L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; nlinarith

lemma shell_term {C : ℝ} (hC : 0 < C) (L : ℕ) (hL : 2 ≤ L) :
    (5 * C + 9 * C) * (1 / (L : ℝ) ^ 6) + 9 * (1 + C) * (1 / 3 : ℝ) ^ L ≤
      23*(1+C)*(1/(L:ℝ) - 1/((L+1:ℕ):ℝ)) := by
  have L2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have e : 1/(L:ℝ) - 1/((L+1:ℕ):ℝ) = 1/((L:ℝ)*(L+1)) := by push_cast; field_simp; ring
  rw [e]
  have p : (L:ℝ)*(L+1) ≤ (L:ℝ)^6 := by
    have : (L:ℝ)*(L+1) ≤ L*L^5 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (L:ℝ)^5 = L*L^4 := by ring
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) L2 4]
    linarith [show (L:ℝ)*L^5 = L^6 by ring]
  have q : (L:ℝ)*(L+1) ≤ 3^L := by exact_mod_cast three_pow_ge L (by omega)
  have a : 1/(L:ℝ)^6 ≤ 1/((L:ℝ)*(L+1)) := one_div_le_one_div_of_le (by positivity) p
  have b : (1/3:ℝ)^L ≤ 1/((L:ℝ)*(L+1)) := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) q
  have c : 0 ≤ 1/((L:ℝ)*(L+1)) := by positivity
  nlinarith

lemma block_E {C : ℝ} (hC : 0 < C) (osc : Osc C) (L : ℕ) (hL : 2 ≤ L) (n : ℕ) :
    ∑ x ∈ Finset.Ico (3 ^ L) (3 ^ (L + n)), E x ≤ 23*(1+C)*(1/(L:ℝ) - 1/((L+n:ℕ):ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) (show L ≤ L+n by omega))
      (Nat.pow_le_pow_right (by norm_num) (show L+n ≤ L+(n+1) by omega))]
    have s := shell_E hC osc (L+n) (by omega)
    have t := shell_term hC (L+n) (by omega)
    rw [show L+(n+1) = L+n+1 by omega]
    have e : ((L+n+1:ℕ):ℝ) = ((L+n:ℕ):ℝ) + 1 := by push_cast; ring
    have e' : ((L + n + 1 : ℕ) : ℝ) = (((L+n)+1 : ℕ) : ℝ) := rfl
    linarith

lemma tail_E {C : ℝ} (hC : 0 < C) (osc : Osc C) (L K : ℕ) (hL : 2 ≤ L) (hK : 3^L ≤ K) (n : ℕ) :
    ∑ i ∈ range n, E (i + K) ≤ 23*(1+C)/L := by
  have a : ∑ i ∈ range n, E (i + K) = ∑ x ∈ Ico K (K+n), E x := by
    rw [Finset.sum_Ico_eq_sum_range]; simp only [add_tsub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have b : ∑ x ∈ Ico K (K+n), E x ≤ ∑ x ∈ Ico (3^L) (3^(L+(K+n))), E x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hK ?_)
      fun _ _ _ => E_nonneg _
    have : K+n < 3^(K+n) := Nat.lt_pow_self (by norm_num)
    have : 3^(K+n) ≤ 3^(L+(K+n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have c := block_E hC osc L hL (K+n)
  have d : 0 ≤ 23*(1+C)*(1/((L+(K+n):ℕ):ℝ)) := by positivity
  rw [a]; refine b.trans (c.trans ?_)
  rw [mul_sub, mul_one_div]; linarith

theorem supply_tail {R : ℕ} {g : ℕ → ℝ} (p : Row R g) {C : ℝ} (hC : 0 < C) (osc : Osc C)
    (L K : ℕ) (hL : 2 ≤ L) (hK : 3^L ≤ K) :
    |(∑' x, g x * supply x) - ∑ x ∈ range K, g x * supply x| ≤ 23*(1+C)/L := by
  have s := label_summable p.low p.high
  rw [← s.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have b : ∀ i, ‖g (i+K) * supply (i+K)‖ ≤ E (i+K) := fun i => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (p.low _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.high _) |>.trans (supply_bound _)
  have sE : Summable fun i => E (i+K) := (summable_nat_add_iff K).mpr E_summable
  have sn : Summable fun i => ‖g (i+K) * supply (i+K)‖ := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) b sE
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum b sE).trans ?_)
  exact Real.tsum_le_of_sum_range_le (fun i => E_nonneg _) (tail_E hC osc L K hL hK)

/-! ## The window, harmonic and normalization steps on one row

Finite forms of fabianfranz's `Rows.window`, `Rows.harmonic`, `Rows.read`
and `Rows.normalization`: the same inequalities, before any limit. -/

section rowsteps
variable {R M : ℕ} {g : ℕ → ℝ} {C : ℝ}

/-- `Rows.window` before the limit. -/
theorem window_q (p : Row R g) (osc : Osc C) {l a b e : ℕ} (hl : 1 ≤ l) (hMl : 3^l ≤ M)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) (he : e ≤ 1) :
    |∑ j ∈ Ico (a*M) (b*M), g (2*j+e)*TaoDensity.H (2*j+e) -
      1/2 * ∑ j ∈ Ico (a*M) (b*M), g j / j| ≤
      9 * (C / (l : ℝ) ^ 6) + (3^l * (6*dis g 1 (12*M) + 6/M) + 1/2 *
        ∑ u ∈ range (3^l), 3^l * (6*dis g u (6*M) + 7*u/M)) := by
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hMl
  have p1 : M ≤ a * M := Nat.le_mul_of_pos_left M ha
  have p2 : a * M ≤ b * M := Nat.mul_le_mul_right M hab
  have p3 : b * M ≤ 6 * M := Nat.mul_le_mul_right M hb
  have s1 : |∑ j ∈ Finset.Ico (a * M) (b * M), g (2 * j + e) * H (2 * j + e) -
      ∑ j ∈ Finset.Ico (a * M) (b * M), g (2 * j + e) * (h l (2 * j + e) / (2 * j + e : ℕ))| ≤
      9 * (C / (l : ℝ) ^ 6) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((sum_lin_le (fun y => |h (kk y) y - h l y| / y) (fun y => by positivity) p1 p3 he).trans
        (window_osc osc hl hMl)))
    unfold H
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (p.low _), abs_div, abs_of_nonneg
      (Nat.cast_nonneg (α := ℝ) (2 * j + e))]
    exact mul_le_of_le_one_left (by positivity) (p.high _)
  have s2 := step_double p.low p.high p.twice l M0 p1 p3 he
  have s3 := InvariantDensity.step_shift p.low p.high l e M0 p1 p2 p3
  rw [abs_le] at s1 s2 s3
  rw [abs_le]
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

lemma av_range (p : Row R g) (n : ℕ) : 0 ≤ Av g n ∧ Av g n ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => p.low _) (by positivity),?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|a
  · simp [Av]
  rw [Av,div_le_iff₀ (by positivity)]
  exact (sum_le_sum (fun x (_ : x ∈ range n) => p.high x)).trans_eq (by simp)

/-- `Rows.harmonic` before the limit, given a nearby bound `ν`. -/
theorem harmonic_q (p : Row R g) {a b : ℕ} (hM : 0 < M) (l : 1 ≤ a) (r : a ≤ b) (u : b ≤ 6)
    {ν : ℝ} (hν : ∀ n, M ≤ n → n ≤ 6*M → |Av g n - Av g M| ≤ ν) :
    |(∑ j ∈ Ico (a*M) (b*M), g j / j) - Av g M * (Real.log b - Real.log a)| ≤ 8*ν + 1/M := by
  have v := InvariantDensity.abel (f := g) (Av g M) ν _ _ _ hM
      (Nat.le_mul_of_pos_left _ l) (Nat.mul_le_mul_right _ r) (Nat.mul_le_mul_right _ u) hν
  have z := harm_window a b M l r hM
  have t : |Av g M * ((∑ j ∈ Ico (a*M) (b*M), 1/(j:ℝ)) - (Real.log b - Real.log a))| ≤ 1/M := by
    rw [abs_mul, abs_of_nonneg (av_range p M).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (av_range p M).2).trans z
  have e : (∑ j ∈ Ico (a*M) (b*M), g j / j) - Av g M * (Real.log b - Real.log a) =
      ((∑ j ∈ Ico (a*M) (b*M), g j / j) - Av g M * ∑ j ∈ Ico (a*M) (b*M), 1/(j:ℝ)) +
      Av g M * ((∑ j ∈ Ico (a*M) (b*M), 1/(j:ℝ)) - (Real.log b - Real.log a)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add v t)

/-- `Rows.normalization` is an exact identity on each row. -/
theorem normalization_eq (p : Row R g) (hR : R ≤ 2*M) :
    ((∑ x ∈ range (6*M), g x * supply x) - ∑ s ∈ range R, correction g s) - scale * Av g M =
      ((∑ j ∈ Ico (3*M) (6*M), g (2*j+0)*TaoDensity.H (2*j+0)) -
        1/2*(Av g M * (Real.log (6:ℕ) - Real.log (3:ℕ)))) -
      ((∑ j ∈ Ico (2*M) (3*M), g (2*j+1)*TaoDensity.H (2*j+1)) -
        1/2*(Av g M * (Real.log (3:ℕ) - Real.log (2:ℕ)))) := by
  have diff0 (x : ℕ) (u : R ≤ x) : diff3 g x = 0 := by
    have t := T_odd (odd_two_mul_add_one x)
    rw [diff3,← p.step (2*x+1) (by omega),show T (2*x+1) = 3*x+2 by omega,sub_self]
  have c (s : ℕ) (u : R ≤ s) : correction g s = 0 := by
    rw [correction,diff0 s u,zero_mul]
  have z := amended_flux g p.twice M
  rw [finite_defect c hR] at z
  simp only [supply,mul_neg,sum_neg_distrib,Nat.add_zero]
  linarith only [z,flux_constant (Av g M)]

end rowsteps

/-! ## Nearby scales on one row

Finite form of fabianfranz's `Rows.nearby` (geometric covering adapted from
jtsonis's `InvariantDensity.near`). The near-unit ratio c/d of products of
powers of 2 and 3 is given explicitly; c > d are integers, so c/d ≥ 1 + 1/d
and 12d iterations cover the window [M, 6M] (Bernoulli). -/

section nearby
variable {R M : ℕ} {g : ℕ → ℝ} {η : ℝ}

lemma two_q (p : Row R g) (hη : ∀ N, M ≤ N → dis g 1 N ≤ η) {n : ℕ} (hn : M ≤ n) :
    |Av g (2*n) - Av g n| ≤ η :=
  (two_cost p.twice n).trans (hη _ (by omega))

lemma three_q (p : Row R g) (hη : ∀ N, M ≤ N → dis g 1 N ≤ η) (hM : 0 < M) (hRM : R ≤ M)
    {n : ℕ} (hn : M ≤ n) : |Av g (3*n) - Av g n| ≤ 4*η + R/M := by
  have t := three_cost p.twice n
  have n0 : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hM hn)
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have diff0 (x : ℕ) (u : R ≤ x) : diff3 g x = 0 := by
    have t := T_odd (odd_two_mul_add_one x)
    rw [diff3,← p.step (2*x+1) (by omega),show T (2*x+1) = 3*x+2 by omega,sub_self]
  have e : (∑ s ∈ range n, (g s + diff3 g s))/n = Av g n + (∑ s ∈ range R, diff3 g s)/n := by
    rw [sum_add_distrib, finite_defect diff0 (hRM.trans hn), add_div]; rfl
  have b : |(∑ s ∈ range R, diff3 g s)/n| ≤ R/M := by
    rw [abs_div, abs_of_pos n0]
    have h1 : |∑ s ∈ range R, diff3 g s| ≤ R := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ))
        fun x _ => ?_).trans_eq (by simp))
      rw [diff3, abs_le]
      constructor <;> linarith only [p.low (3*x+2), p.high (3*x+2), p.low (2*x+1), p.high (2*x+1)]
    have h2 : (M:ℝ) ≤ n := by exact_mod_cast hn
    calc _ ≤ (R:ℝ)/n := div_le_div_of_nonneg_right h1 n0.le
      _ ≤ R/M := div_le_div_of_nonneg_left (Nat.cast_nonneg _) M0 h2
  rw [e, Real.norm_eq_abs] at t
  have d1 := hη (3*n) (by omega)
  have d2 := hη (2*n) (by omega)
  have := abs_sub_le (Av g (3*n)) (Av g n + (∑ s ∈ range R, diff3 g s)/n) (Av g n)
  rw [show Av g n + (∑ s ∈ range R, diff3 g s)/n - Av g n = (∑ s ∈ range R, diff3 g s)/n
    by ring] at this
  linarith

lemma dil_q (p : Row R g) (hη : ∀ N, M ≤ N → dis g 1 N ≤ η) (hM : 0 < M) (hRM : R ≤ M)
    (a b : ℕ) {n : ℕ} (hn : M ≤ n) :
    |Av g (2^a*3^b*n) - Av g n| ≤ (a+b)*(4*η + R/M) := by
  have η0 : 0 ≤ η := (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)).trans
    (hη M le_rfl)
  have r0 : (0:ℝ) ≤ R/M := by positivity
  have three : ∀ b : ℕ, |Av g (3^b*n) - Av g n| ≤ b*(4*η + R/M) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      have m : M ≤ 3^b*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have t := three_q p hη hM hRM m
      rw [pow_succ, mul_comm (3^b) 3, mul_assoc]
      have := abs_sub_le (Av g (3*(3^b*n))) (Av g (3^b*n)) (Av g n)
      push_cast; linarith
  induction a with
  | zero => simpa using three b
  | succ a ih =>
    have m : M ≤ 2^a*3^b*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have t := two_q p hη m
    have t' : |Av g (2*(2^a*3^b*n)) - Av g (2^a*3^b*n)| ≤ 4*η + R/M := by linarith
    rw [show 2^(a+1)*3^b*n = 2*(2^a*3^b*n) by ring]
    have := abs_sub_le (Av g (2*(2^a*3^b*n))) (Av g (2^a*3^b*n)) (Av g n)
    push_cast; linarith

/-- One ratio step `n ↦ c n / d`: finite form of `Rows.ratio_step`. -/
lemma ratio_q (p : Row R g) (hη : ∀ N, M ≤ N → dis g 1 N ≤ η) (hM : 0 < M) (hRM : R ≤ M)
    {a b a' b' : ℕ} (hcd : 2^a'*3^b' ≤ 2^a*3^b) {n : ℕ} (hn : M ≤ n) :
    |Av g ((2^a*3^b)*n/(2^a'*3^b')) - Av g n| ≤
      (a+b+a'+b')*(4*η + R/M) + 2/M := by
  set c := 2^a*3^b
  set d := 2^a'*3^b'
  have d0 : 0 < d := by positivity
  have n0 : 0 < n := lt_of_lt_of_le hM hn
  set m := c*n/d
  have mn : n ≤ m := (Nat.le_div_iff_mul_le d0).mpr (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hcd)
  have A := dil_q p hη hM hRM a' b' (hn.trans mn)
  have B := dil_q p hη hM hRM a b hn
  have dm : d*m ≤ c*n := Nat.mul_div_le _ _
  have dm2 : c*n < d*(m+1) := Nat.lt_mul_div_succ _ d0
  have dm0 : 0 < d*m := Nat.mul_pos d0 (lt_of_lt_of_le n0 mn)
  have S := slow p.low p.high dm0 dm
  have S' : 2*(((c*n:ℕ):ℝ) - ((d*m:ℕ):ℝ))/((d*m:ℕ):ℝ) ≤ 2/M := by
    have M0 : (0:ℝ) < M := by exact_mod_cast hM
    have h1 : ((c*n:ℕ):ℝ) - ((d*m:ℕ):ℝ) ≤ d := by
      have : ((c*n:ℕ):ℝ) < ((d*(m+1):ℕ):ℝ) := by exact_mod_cast dm2
      push_cast at this ⊢; linarith
    have h2 : (d:ℝ)*M ≤ ((d*m:ℕ):ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn.trans mn) (Nat.cast_nonneg _)
    rw [div_le_div_iff₀ (by exact_mod_cast dm0) M0]
    have d0' : (0:ℝ) < d := by exact_mod_cast d0
    nlinarith
  have e1 : 2^a'*3^b'*m = d*m := rfl
  have e2 : 2^a*3^b*n = c*n := rfl
  rw [e1] at A; rw [e2] at B
  have T1 := abs_sub_le (Av g m) (Av g (d*m)) (Av g n)
  have T2 := abs_sub_le (Av g (d*m)) (Av g (c*n)) (Av g n)
  have T3 : |Av g (d*m) - Av g (c*n)| = |Av g (c*n) - Av g (d*m)| := abs_sub_comm _ _
  rw [abs_sub_comm] at A
  linarith

/-- `Rows.nearby` before the limit, for an explicit ratio `c/d`, `c = 2^a 3^b`, `d = 2^a' 3^b'`. -/
theorem nearby_q (p : Row R g) (hη : ∀ N, M ≤ N → dis g 1 N ≤ η) (hM : 0 < M) (hRM : R ≤ M)
    {a b a' b' : ℕ} {δ : ℝ} (hcd : 2^a'*3^b' < 2^a*3^b)
    (hδ : ((2^a*3^b : ℕ):ℝ) < (1+δ)*((2^a'*3^b' : ℕ):ℝ)) (hMd : 2*(2^a'*3^b') ≤ M) :
    ∀ n, M ≤ n → n ≤ 6*M → |Av g n - Av g M| ≤
      2*δ + 12*((2^a'*3^b' : ℕ):ℝ)*((a+b+a'+b')*(4*η + R/M) + 2/M) := by
  set c := 2^a*3^b with hc
  set d := 2^a'*3^b' with hd
  set s : ℝ := (a+b+a'+b')*(4*η + R/M) + 2/M with hs
  have d0 : 0 < d := by positivity
  have d0' : (0:ℝ) < d := by exact_mod_cast d0
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  set φ : ℕ → ℕ := fun n => c*n/d with hφ
  have s0 : 0 ≤ s := by
    have η0 : 0 ≤ η := (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)).trans
      (hη M le_rfl)
    positivity
  have f1 : ∀ n, n ≤ φ n := fun n =>
    (Nat.le_div_iff_mul_le d0).mpr (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hcd.le)
  have f2 : ∀ n, M ≤ n → (1 + 1/(2*(d:ℝ)))*n ≤ φ n := fun n hn => by
    have l : c*n < d*(φ n+1) := Nat.lt_mul_div_succ _ d0
    have l' : ((c:ℝ))*n < d*((φ n:ℝ)+1) := by exact_mod_cast l
    have cd : (d:ℝ) + 1 ≤ c := by exact_mod_cast hcd
    have nd : 2*(d:ℝ) ≤ n := by exact_mod_cast (hMd.trans hn)
    have key : ((d:ℝ)+1)*n < d*((φ n:ℝ)+1) := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right cd (Nat.cast_nonneg _)) l'
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    rw [← sub_nonneg]
    have e : (φ n:ℝ) - ((n:ℝ) + n/(2*d)) = (d*((φ n:ℝ)+1) - ((d:ℝ)+1)*n + (n/2 - d))/d := by
      field_simp; ring
    rw [e]; apply div_nonneg _ d0'.le; linarith
  have f3 : ∀ n, 0 < n → (φ n:ℝ) < (1+δ)*n := fun n hn => by
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    refine (Nat.cast_div_le (α := ℝ)).trans_lt ?_
    rw [div_lt_iff₀ d0']; push_cast
    have := mul_lt_mul_of_pos_right hδ n0
    linarith
  have f4 : ∀ n, M ≤ n → |Av g (φ n) - Av g n| ≤ s := fun n hn =>
    ratio_q p hη hM hRM hcd.le hn
  have it : ∀ i : ℕ, M ≤ φ^[i] M ∧ (1 + 1/(2*(d:ℝ)))^i * M ≤ φ^[i] M ∧
      |Av g (φ^[i] M) - Av g M| ≤ i*s := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨i1.trans (f1 _), ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left i2 (by positivity)).trans (f2 _ i1)
      · have := abs_sub_le (Av g (φ (φ^[i] M))) (Av g (φ^[i] M)) (Av g M)
        have := f4 _ i1
        push_cast; linarith
  have big : 6*M < φ^[12*d] M := by
    have b := (it (12*d)).2.1
    have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(2*(d:ℝ)) by
      have : (0:ℝ) ≤ 1/(2*(d:ℝ)) := by positivity
      linarith) (12*d)
    have e : (1:ℝ) + ((12*d:ℕ):ℝ)*(1/(2*(d:ℝ))) = 7 := by push_cast; field_simp; norm_num
    rw [e] at bern
    have : (7:ℝ)*M ≤ φ^[12*d] M := (mul_le_mul_of_nonneg_right bern M0.le).trans b
    have : ((6*M:ℕ):ℝ) < φ^[12*d] M := by push_cast; linarith
    exact_mod_cast this
  intro n h1 h2
  have ex : ∃ i, n < φ^[i] M := ⟨12*d, by omega⟩
  set j := Nat.find ex with hj
  have j1 : n < φ^[j] M := Nat.find_spec ex
  have jI : j ≤ 12*d := Nat.find_min' ex (by omega)
  have j0 : j ≠ 0 := fun h => by
    rw [h] at j1; simp at j1; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero j0
  have i1 : φ^[i] M ≤ n := not_lt.mp (Nat.find_min ex (show i < j by omega))
  rw [hi, Function.iterate_succ_apply'] at j1
  obtain ⟨k1, -, k3⟩ := it i
  have m0 : 0 < φ^[i] M := lt_of_lt_of_le hM k1
  have m0' : (0:ℝ) < φ^[i] M := by exact_mod_cast m0
  have S := slow p.low p.high m0 i1
  have S' : 2 * ((n : ℝ) - (φ^[i] M : ℕ)) / (φ^[i] M : ℕ) ≤ 2 * δ := by
    rw [div_le_iff₀ m0']
    have a := f3 _ m0
    have b : (n : ℝ) < φ (φ^[i] M) := by exact_mod_cast j1
    linarith
  have iI : (i:ℝ) ≤ 12*d := by exact_mod_cast (show i ≤ 12*d by omega)
  have T := abs_sub_le (Av g n) (Av g (φ^[i] M)) (Av g M)
  have : (i:ℝ)*s ≤ 12*d*s := mul_le_mul_of_nonneg_right iI s0
  linarith

end nearby

/-! ## An explicit near-unit ratio 3^p / 2^m

Replaces `MovingLanding.choose_ratio` (density of log 2 Z + log 3 Z).
Pigeonhole on the fractional parts of i·log₂3, i ≤ Q; since 3^p ≠ 2^m for
p ≥ 1, the ratio is ≠ 1. Only the size bounds matter, and they are explicit. -/

lemma two_rpow_le (Q : ℕ) (hQ : 1 ≤ Q) : (2:ℝ)^((1:ℝ)/Q) ≤ 1 + 1/Q := by
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have t0 : (0:ℝ) ≤ (2:ℝ)^((1:ℝ)/Q) := by positivity
  rw [← pow_le_pow_iff_left₀ t0 (by positivity) (show Q ≠ 0 by omega)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel Q0.ne', Real.rpow_one]
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/Q by
    have : (0:ℝ) ≤ 1/Q := by positivity
    linarith) Q
  rw [mul_one_div_cancel Q0.ne'] at this
  linarith

lemma three_ne_two (p m : ℕ) (hp : 1 ≤ p) : 3^p ≠ 2^m := by
  intro h
  rcases m with _ | m
  · have : 3 ≤ 3^p := Nat.le_self_pow (by omega) 3
    simp at h; omega
  · have e : Even (2^(m+1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have o : Odd (3^p) := Odd.pow (by decide)
    rw [h] at o
    exact (Nat.not_even_iff_odd.mpr o) e

lemma ratio_of_close (Q p m : ℕ) (hQ : 1 ≤ Q) (hp : 1 ≤ p) (hpQ : p ≤ Q)
    (hm : (m:ℝ) < 2*p + 1) (hc : |(p:ℝ) * Real.logb 2 3 - m| < 1/Q) :
    ∃ a b a' b' : ℕ, 2^a'*3^b' < 2^a*3^b ∧
      ((2^a*3^b:ℕ):ℝ) < (1 + 1/Q)*((2^a'*3^b':ℕ):ℝ) ∧ 2^a'*3^b' ≤ 4^Q ∧ a+b+a'+b' ≤ 3*Q := by
  have m2 : m ≤ 2*p := by
    have : (m:ℝ) < ((2*p+1 : ℕ):ℝ) := by push_cast; exact hm
    have := Nat.cast_lt.mp this
    omega
  have e3 : (3:ℝ)^p = (2:ℝ)^((p:ℝ) * Real.logb 2 3) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by norm_num), Real.rpow_natCast]
  have up := two_rpow_le Q hQ
  have Q4 : 4^p ≤ 4^Q := Nat.pow_le_pow_right (by norm_num) hpQ
  rcases lt_or_gt_of_ne (three_ne_two p m hp) with h | h
  · -- 3^p < 2^m : c = 2^m, d = 3^p
    refine ⟨m, 0, 0, p, by simpa using h, ?_, ?_, by omega⟩
    · have e : ((2:ℝ)^m) = (2:ℝ)^((m:ℝ) - p * Real.logb 2 3) * 3^p := by
        rw [e3, ← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_natCast]
      have lt : (2:ℝ)^((m:ℝ) - p * Real.logb 2 3) < (2:ℝ)^((1:ℝ)/Q) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [abs_lt] at hc; linarith)
      push_cast
      rw [e]
      nlinarith [show (0:ℝ) < 3^p by positivity]
    · simp only [pow_zero, one_mul]
      exact (Nat.pow_le_pow_left (by norm_num) p).trans Q4
  · -- 2^m < 3^p : c = 3^p, d = 2^m
    refine ⟨0, p, m, 0, by simpa using h, ?_, ?_, by omega⟩
    · have e : ((3:ℝ)^p) = (2:ℝ)^((p:ℝ) * Real.logb 2 3 - m) * 2^m := by
        rw [e3, ← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num), sub_add_cancel]
      have lt : (2:ℝ)^((p:ℝ) * Real.logb 2 3 - m) < (2:ℝ)^((1:ℝ)/Q) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [abs_lt] at hc; linarith)
      push_cast
      rw [e]
      nlinarith [show (0:ℝ) < 2^m by positivity]
    · simp only [pow_zero, mul_one]
      calc 2^m ≤ 2^(2*p) := Nat.pow_le_pow_right (by norm_num) m2
        _ = 4^p := by rw [pow_mul]; norm_num
        _ ≤ 4^Q := Q4

theorem choose_pair (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ a b a' b' : ℕ, 2^a'*3^b' < 2^a*3^b ∧
      ((2^a*3^b:ℕ):ℝ) < (1 + 1/Q)*((2^a'*3^b':ℕ):ℝ) ∧ 2^a'*3^b' ≤ 4^Q ∧ a+b+a'+b' ≤ 3*Q := by
  set x := Real.logb 2 3 with hx
  have x0 : 0 ≤ x := Real.logb_nonneg (by norm_num) (by norm_num)
  have x2 : x < 2 := by
    rw [hx, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  let fr : ℕ → ℝ := fun i => i*x - ⌊(i:ℝ)*x⌋
  have fr0 : ∀ i, 0 ≤ fr i := fun i => sub_nonneg.mpr (Int.floor_le _)
  have fr1 : ∀ i, fr i < 1 := fun i => by
    have := Int.lt_floor_add_one ((i:ℝ)*x); simp only [fr]; linarith
  let F : ℕ → ℕ := fun i => ⌊(Q:ℝ) * fr i⌋₊
  have maps : ∀ i ∈ range (Q+1), F i ∈ range Q := fun i _ => by
    rw [mem_range]
    exact (Nat.floor_lt (by have := fr0 i; positivity)).mpr
      (by have := fr1 i; nlinarith)
  obtain ⟨i, hi, j, hj, hij, hF⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) maps
  have close : ∀ i j : ℕ, F i = F j → |fr i - fr j| < 1/Q := fun i j h => by
    have a1 := Nat.floor_le (show 0 ≤ (Q:ℝ) * fr i by have := fr0 i; positivity)
    have a2 := Nat.lt_floor_add_one ((Q:ℝ) * fr i)
    have b1 := Nat.floor_le (show 0 ≤ (Q:ℝ) * fr j by have := fr0 j; positivity)
    have b2 := Nat.lt_floor_add_one ((Q:ℝ) * fr j)
    simp only [F] at h
    rw [h] at a1 a2
    have k : |(Q:ℝ)*fr i - Q*fr j| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [lt_div_iff₀ Q0]
    calc |fr i - fr j| * Q = |(Q:ℝ)*fr i - Q*fr j| := by
          rw [← mul_sub, abs_mul, abs_of_pos Q0, mul_comm]
      _ < 1 := k
  have main : ∀ i j : ℕ, j < i → i ≤ Q → F i = F j → ∃ a b a' b' : ℕ, 2^a'*3^b' < 2^a*3^b ∧
      ((2^a*3^b:ℕ):ℝ) < (1 + 1/Q)*((2^a'*3^b':ℕ):ℝ) ∧ 2^a'*3^b' ≤ 4^Q ∧
        a+b+a'+b' ≤ 3*Q := by
    intro i j hji hiQ hF
    have c := close i j hF
    set mz : ℤ := ⌊(i:ℝ)*x⌋ - ⌊(j:ℝ)*x⌋ with hmz
    have mz0 : 0 ≤ mz := sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hji.le) x0))
    have em : ((mz.toNat : ℕ) : ℝ) = (mz : ℝ) := by exact_mod_cast Int.toNat_of_nonneg mz0
    have ep : (((i - j : ℕ)) : ℝ) = (i:ℝ) - j := by rw [Nat.cast_sub hji.le]
    have key : ((i-j:ℕ):ℝ) * x - (mz.toNat : ℕ) = fr i - fr j := by
      rw [em, ep, hmz]; push_cast; simp only [fr]; ring
    refine ratio_of_close Q (i-j) mz.toNat hQ (by omega) (by omega) ?_ (by rw [key]; exact c)
    have : ((i-j:ℕ):ℝ) * x - (mz.toNat : ℕ) > -1 := by
      rw [key]; have := fr0 i; have := fr1 j; linarith
    have : ((i-j:ℕ):ℝ) * x ≤ 2*((i-j:ℕ):ℝ) := by
      nlinarith [show (0:ℝ) ≤ ((i-j:ℕ):ℝ) from Nat.cast_nonneg _]
    linarith
  rw [mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact main j i h (by omega) hF.symm
  · exact main i j h (by omega) hF

/-! ## `moving_average` on one row, as a finite inequality -/

lemma scale_ge : (1:ℝ)/8 ≤ scale := by
  have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
  unfold scale; norm_num at this ⊢; linarith

/-- The explicit error of the one-row mean theorem. -/
noncomputable def fluxErr (C η r m : ℝ) (l Q : ℕ) : ℝ :=
  23*(1+C)/l + 2*(9*(C/(l:ℝ)^6) + (3^l*(6*η+6/m) + 1/2*(9^l*(6*η + 7*3^l/m)))) +
    8*(2/Q + 12*4^Q*(3*Q*(4*η+r/m) + 2/m)) + 1/m

/-- The explicit error of the one-row mean theorem. -/
noncomputable def nearErr (C η r m : ℝ) (l Q : ℕ) : ℝ := 16 * fluxErr C η r m l Q

/-- Finite form of fabianfranz's `moving_average` for one row: the empirical mean at `M`
is within `nearErr` of the limit `v`, given a uniform bound `η` for the shift
disagreements at shifts `u ≤ 3^l` and sizes `N ≥ M`. -/
theorem flux_q {R M : ℕ} {g : ℕ → ℝ} (p : Row R g)
    {C : ℝ} (hC : 0 < C) (osc : Osc C) {l Q : ℕ} (hl : 2 ≤ l) (hQ : 1 ≤ Q)
    (hMl : 3^l ≤ M) (hMQ : 2*4^Q ≤ M) (hRM : R ≤ M) {η : ℝ}
    (hη : ∀ u, u ≤ 3^l → ∀ N, M ≤ N → dis g u N ≤ η) {m : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    |scale * Av g M - ((∑' x, g x * supply x) - ∑ s ∈ range R, correction g s)| ≤
      fluxErr C η R m l Q := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hMl
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have η0 : 0 ≤ η := (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)).trans
    (hη 0 (Nat.zero_le _) M le_rfl)
  have h1 : ∀ N, M ≤ N → dis g 1 N ≤ η := hη 1 (Nat.one_le_pow _ _ (by norm_num))
  -- nearby scales
  obtain ⟨a, b, a', b', hcd, hδ, hd, hdeg⟩ := choose_pair Q hQ
  have hMd : 2*(2^a'*3^b') ≤ M := (Nat.mul_le_mul_left 2 hd).trans hMQ
  set ν : ℝ := 2/Q + 12*4^Q*(3*Q*(4*η+R/M) + 2/M) with hν
  have near : ∀ n, M ≤ n → n ≤ 6*M → |Av g n - Av g M| ≤ ν := by
    intro n n1 n2
    refine (nearby_q p h1 hM hRM hcd hδ hMd n n1 n2).trans ?_
    have e1 : 2*(1/(Q:ℝ)) = 2/Q := by ring
    rw [e1, hν]
    have d1 : ((2^a'*3^b' : ℕ):ℝ) ≤ 4^Q := by exact_mod_cast hd
    have g1 : (a:ℝ)+b+a'+b' ≤ 3*Q := by exact_mod_cast hdeg
    have z : 0 ≤ 4*η + R/M := by positivity
    have z2 : ((a:ℝ)+b+a'+b')*(4*η + R/M) + 2/M ≤ 3*Q*(4*η+R/M) + 2/M := by
      have := mul_le_mul_of_nonneg_right g1 z; linarith
    have z3 : 0 ≤ ((a:ℝ)+b+a'+b')*(4*η + R/M) + 2/M := by positivity
    have := mul_le_mul d1 z2 z3 (by positivity)
    nlinarith
  -- the two reads
  have W : ∀ {a b e : ℕ}, 1 ≤ a → a ≤ b → b ≤ 6 → e ≤ 1 →
      |∑ j ∈ Ico (a*M) (b*M), g (2*j+e)*TaoDensity.H (2*j+e) -
        1/2 * ∑ j ∈ Ico (a*M) (b*M), g j / j| ≤
      9*(C/(l:ℝ)^6) + (3^l*(6*η+6/M) + 1/2*(9^l*(6*η + 7*3^l/M))) := by
    intro a b e ha hab hb he
    refine (window_q p osc (by omega) hMl ha hab hb he).trans ?_
    gcongr
    · exact h1 _ (by omega)
    · have : ∑ u ∈ range (3^l), (3:ℝ)^l * (6*dis g u (6*M) + 7*u/M) ≤
          ∑ u ∈ range (3^l), (3:ℝ)^l * (6*η + 7*3^l/M) := by
        refine sum_le_sum fun u hu => ?_
        have hu' : u < 3^l := mem_range.mp hu
        have u1 : (u:ℝ) ≤ 3^l := by exact_mod_cast hu'.le
        gcongr
        exact hη u hu'.le _ (by omega)
      refine this.trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [← mul_pow]; norm_num
  have Hm : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ 6 →
      |(∑ j ∈ Ico (a*M) (b*M), g j / j) - Av g M * (Real.log b - Real.log a)| ≤ 8*ν + 1/M :=
    fun ha hab hb => harmonic_q p hM ha hab hb near
  have W1 := W (a:=3) (b:=6) (e:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have W2 := W (a:=2) (b:=3) (e:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have H1 := Hm (a:=3) (b:=6) (by norm_num) (by norm_num) (by norm_num)
  have H2 := Hm (a:=2) (b:=3) (by norm_num) (by norm_num) (by norm_num)
  have N := normalization_eq p (M:=M) (by omega)
  have Tl := supply_tail p hC osc l (6*M) hl (by omega)
  have sc := scale_ge
  -- assemble
  set A := Av g M
  set S6 := ∑ x ∈ range (6*M), g x * supply x
  set St := ∑' x, g x * supply x
  set Co := ∑ s ∈ range R, correction g s
  set X1 := ∑ j ∈ Ico (3*M) (6*M), g (2*j+0)*TaoDensity.H (2*j+0)
  set X2 := ∑ j ∈ Ico (2*M) (3*M), g (2*j+1)*TaoDensity.H (2*j+1)
  set Y1 := ∑ j ∈ Ico (3*M) (6*M), g j / j
  set Y2 := ∑ j ∈ Ico (2*M) (3*M), g j / j
  set w := 9*(C/(l:ℝ)^6) + (3^l*(6*η+6/M) + 1/2*(9^l*(6*η + 7*3^l/M)))
  set t := 23*(1+C)/l
  have key : scale*A - (St - Co) = -(St - S6) - ((X1 - 1/2*Y1) + 1/2*(Y1 - A*(Real.log (6:ℕ) - Real.log (3:ℕ))))
      + ((X2 - 1/2*Y2) + 1/2*(Y2 - A*(Real.log (3:ℕ) - Real.log (2:ℕ)))) := by
    linarith
  have bound : |scale*A - (St - Co)| ≤ t + 2*w + 8*ν + 1/M := by
    rw [key]
    rw [abs_le] at W1 W2 H1 H2 Tl ⊢
    constructor <;> linarith [W1.1, W1.2, W2.1, W2.2, H1.1, H1.2, H2.1, H2.2, Tl.1, Tl.2]
  refine bound.trans ?_
  simp only [fluxErr, t, w, hν]
  have r0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  gcongr

/-- Finite form of fabianfranz's `moving_average` for one row: the empirical mean at `M`
is within `nearErr` of the limit `v`. (The limit enters only through its value: the flux
identity is re-derived here from `flux_q` at all larger sizes.) -/
theorem moving_q {R M : ℕ} {g : ℕ → ℝ} (p : Row R g) {v : ℝ} (hv : Tendsto (Av g) atTop (𝓝 v))
    {C : ℝ} (hC : 0 < C) (osc : Osc C) {l Q : ℕ} (hl : 2 ≤ l) (hQ : 1 ≤ Q)
    (hMl : 3^l ≤ M) (hMQ : 2*4^Q ≤ M) (hRM : R ≤ M) {η : ℝ}
    (hη : ∀ u, u ≤ 3^l → ∀ N, M ≤ N → dis g u N ≤ η) :
    |Av g M - v| ≤ nearErr C η R M l Q := by
  have M0 : (0:ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by positivity) hMl)
  set X := (∑' x, g x * supply x) - ∑ s ∈ range R, correction g s
  have all : ∀ M', M ≤ M' → |scale * Av g M' - X| ≤ fluxErr C η R M l Q := fun M' h =>
    flux_q p hC osc hl hQ (hMl.trans h) (hMQ.trans h) (hRM.trans h)
      (fun u hu N hN => hη u hu N (h.trans hN)) M0 (by exact_mod_cast h)
  have lim : |scale * v - X| ≤ fluxErr C η R M l Q := by
    have t := ((hv.const_mul scale).sub_const X).abs
    exact le_of_tendsto t (eventually_atTop.mpr ⟨M, all⟩)
  have one := all M le_rfl
  have sp := scale_pos
  have sc := scale_ge
  have b : scale * |Av g M - v| ≤ 2 * fluxErr C η R M l Q := by
    rw [← abs_of_pos sp, ← abs_mul]
    have e : scale*(Av g M - v) = (scale*Av g M - X) - (scale*v - X) := by ring
    rw [e]
    have := abs_sub (scale*Av g M - X) (scale*v - X)
    linarith
  have : |Av g M - v| ≤ 8*(scale*|Av g M - v|) := by nlinarith [abs_nonneg (Av g M - v)]
  rw [nearErr]; linarith

/-! ## The shift input: fabianfranz's `quantitative_shift`

`ShiftConst Cp` is exactly the body of `PairMergeRate.quantitative_shift`
for the constant `Cp`. It replaces `Rows.shift` (jtsonis's rate-free
`MergingTheorem.lim_eq_zero`). -/

def ShiftConst (Cp : ℝ) : Prop := 1 ≤ Cp ∧ ∀ (f : ℕ → ℝ) (R u d k N : ℕ),
    (∀ a, 0 ≤ f a ∧ f a ≤ 1) → (∀ a > R, f (T a) = f a) → u ≤ 2^d →
      dis f u N ≤ (2^k*R+1 + Cp*(1+Real.sqrt d)*(N+2^k)/Real.sqrt ((k:ℝ)+1)) / N

theorem shiftConst_exists : ∃ Cp, ShiftConst Cp := PairMergeRate.quantitative_shift

/-- The uniform shift bound used by `moving_q`, with `k = K²`. -/
theorem eta_bound {Cp : ℝ} (hS : ShiftConst Cp) {R : ℕ} {g : ℕ → ℝ} (p : Row R g)
    (l K M : ℕ) (hK : 1 ≤ K) (hM : 2^(K^2) ≤ M) :
    ∀ u, u ≤ 3^l → ∀ N, M ≤ N →
      dis g u N ≤ 2^(K^2)*((R:ℝ)+1)/M + 2*Cp*(2+2*l)/K := by
  intro u hu N hN
  have hu' : u ≤ 2^(2*l) := hu.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) l)
  have t := hS.2 g R u (2*l) (K^2) N (fun a => ⟨p.low a, p.high a⟩) (fun a ha => p.step a ha) hu'
  refine t.trans ?_
  have C1 := hS.1
  have Mp : (2:ℝ)^(K^2) ≤ M := by exact_mod_cast hM
  have NM : (M:ℝ) ≤ N := by exact_mod_cast hN
  have M0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) Mp
  have N0 : (0:ℝ) < N := lt_of_lt_of_le M0 NM
  have K1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have sq : (K:ℝ) ≤ Real.sqrt (((K^2:ℕ):ℝ)+1) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; push_cast; linarith
  have sd : 1 + Real.sqrt ((2*l:ℕ):ℝ) ≤ 2 + 2*l := by
    have : Real.sqrt ((2*l:ℕ):ℝ) ≤ (2*l:ℝ) + 1 := by
      rw [Real.sqrt_le_iff]; push_cast; constructor <;> nlinarith
    linarith
  rw [add_div]
  have a1 : ((2:ℝ)^(K^2)*R+1)/N ≤ 2^(K^2)*((R:ℝ)+1)/M := by
    have : (2:ℝ)^(K^2)*R+1 ≤ 2^(K^2)*((R:ℝ)+1) := by
      have : (1:ℝ) ≤ 2^(K^2) := one_le_pow₀ (by norm_num)
      nlinarith
    calc _ ≤ (2:ℝ)^(K^2)*((R:ℝ)+1)/N := div_le_div_of_nonneg_right this N0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) M0 NM
  have a2 : Cp*(1+Real.sqrt ((2*l:ℕ):ℝ))*(N+2^(K^2))/Real.sqrt (((K^2:ℕ):ℝ)+1)/N ≤
      2*Cp*(2+2*l)/K := by
    have s0 : (0:ℝ) < Real.sqrt (((K^2:ℕ):ℝ)+1) := lt_of_lt_of_le (by linarith) sq
    have h2 : (N:ℝ) + 2^(K^2) ≤ 2*N := by linarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : Cp*(1+Real.sqrt ((2*l:ℕ):ℝ))*(N+2^(K^2)) ≤ Cp*(2+2*l)*(2*N) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left sd (by linarith)) h2 (by positivity) (by positivity)
    have e2 : (K:ℝ)*N ≤ Real.sqrt (((K^2:ℕ):ℝ)+1) * N := mul_le_mul_of_nonneg_right sq N0.le
    calc Cp*(1+Real.sqrt ((2*l:ℕ):ℝ))*(N+2^(K^2)) * K ≤ Cp*(2+2*l)*(2*N) * K :=
          mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = 2*Cp*(2+2*l) * (K*N) := by ring
      _ ≤ 2*Cp*(2+2*l) * (Real.sqrt (((K^2:ℕ):ℝ)+1) * N) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
  push_cast at a1 a2 ⊢
  linarith

/-! ## From one row to `facet_event` (finite form of `late_event`) -/

/-- `flag_mean` without its existence step: the averages of the flag and the
positive-start fractions differ by at most `1/n`. -/
lemma flag_mean' {P : ℕ → Prop} {d : ℝ} (t : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    Tendsto (Av (fun x => flag (P x))) atTop (𝓝 d) := by
  have r : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have z : Tendsto (fun n => positiveStartsFraction P n - Av (fun x => flag (P x)) n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) r
    rw [Real.norm_eq_abs, av_endpoints, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨x,y⟩ := flag_bounds (P n)
    obtain ⟨a,b⟩ := flag_bounds (P 0)
    rw [abs_le]; constructor <;> linarith
  have := t.sub z
  rw [sub_zero] at this
  exact this.congr fun n => sub_sub_cancel _ _

open PrefixLandingLaw ApartDominationEffective in
/-- The event-level inequality: finite form of `late_event` / `facet_event` for one event. -/
theorem facet_q {Cp : ℝ} (hS : ShiftConst Cp) {C : ℝ} (hC : 0 < C) (osc : Osc C)
    {l Q K H N : ℕ} (hl : 2 ≤ l) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (h3 : 3^l ≤ N) (h4 : 2*4^Q ≤ N) (hH : H ≤ N) (h2 : 2^(K^2) ≤ N)
    {F : ℕ → Prop} {d : ℝ} (hf : facetStable H F) (hd : facetMean F d) :
    |positiveStartsFraction F N - d| ≤ ((H:ℝ)+1)/N +
      nearErr C (2^(K^2)*((H:ℝ)+1)/N + 2*Cp*(2+2*l)/K) H N l Q := by
  have g : ∀ x > H, F (T x) ↔ F x := fun x hx => hf x hx.le
  set P := Raised H F
  set G : ℕ → ℝ := fun x => flag (P x)
  have p : Row H G := ⟨fun _ => (flag_bounds _).1, fun _ => (flag_bounds _).2,
    fun x => by simp only [G, P]; rw [raised_double g x],
    fun x hx => by simp only [G, P]; rw [raised_step g hx]⟩
  have hP : Tendsto (positiveStartsFraction P) atTop (𝓝 d) := by
    have q := hd.sub (raised_limit g)
    rw [sub_zero] at q
    exact q.congr fun _ => sub_sub_cancel ..
  have hv : Tendsto (Av G) atTop (𝓝 d) := flag_mean' hP
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) h3
  have N0' : (0:ℝ) < N := by exact_mod_cast N0
  have mq := moving_q p hv hC osc hl hQ h3 h4 hH (eta_bound hS p l K N hK h2)
  have r1 := raised_at g N
  have r2 : |positiveStartsFraction P N - Av G N| ≤ 1/N := by
    rw [av_endpoints, abs_div, abs_of_pos N0']
    refine div_le_div_of_nonneg_right ?_ N0'.le
    obtain ⟨x,y⟩ := flag_bounds (P N)
    obtain ⟨a,b⟩ := flag_bounds (P 0)
    rw [abs_le]; constructor <;> linarith
  have e : ((H:ℝ)+1)/N = H/N + 1/N := by rw [add_div]
  have := abs_sub_le (positiveStartsFraction F N) (positiveStartsFraction P N) (Av G N)
  have := abs_sub_le (positiveStartsFraction F N) (Av G N) d
  linarith

/-! ## Explicit parameters and the explicit rate -/

/-- Pure bookkeeping: `nearErr` against four simple terms. -/
lemma nearErr_le {C η r m B : ℝ} {l Q : ℕ} (hC : 0 ≤ C) (hη : 0 ≤ η) (hr : 0 ≤ r) (hm : 0 < m)
    (hl : 1 ≤ l) (hQ : 1 ≤ Q) (hB : (27:ℝ)^l*4^Q*Q ≤ B) :
    nearErr C η r m l Q ≤ 656*(1+C)/l + 256/Q + 200000*B*η + 8000*B*(r+1)/m := by
  set w := 1/m with hw
  have w0 : 0 ≤ w := by positivity
  set x3 : ℝ := 3^l
  set x9 : ℝ := 9^l
  set y : ℝ := 4^Q
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have x31 : 1 ≤ x3 := one_le_pow₀ (by norm_num)
  have x91 : 1 ≤ x9 := one_le_pow₀ (by norm_num)
  have y1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have e9 : x9 = x3*x3 := by simp only [x9, x3]; rw [← mul_pow]; norm_num
  have e27 : (27:ℝ)^l = x9*x3 := by simp only [x9, x3]; rw [← mul_pow]; norm_num
  rw [e27] at hB
  have yq1 : 1 ≤ y*Q := one_le_mul_of_one_le_of_one_le y1 q1
  have xx1 : 1 ≤ x9*x3 := one_le_mul_of_one_le_of_one_le x91 x31
  have hB' : x9*x3*(y*Q) ≤ B := by rw [← mul_assoc]; exact hB
  have b27 : x9*x3 ≤ B := (le_mul_of_one_le_right (by positivity) yq1).trans hB'
  have bx9 : x9 ≤ B := (le_mul_of_one_le_right (by positivity) x31).trans b27
  have bx3 : x3 ≤ B := (le_mul_of_one_le_left (by positivity) x91).trans b27
  have byq : y*Q ≤ B := (le_mul_of_one_le_left (by positivity) xx1).trans hB'
  have by1 : y ≤ B := (le_mul_of_one_le_right (by positivity) q1).trans byq
  have b1 : 1 ≤ B := y1.trans by1
  have c6 : C*(1/(l:ℝ)^6) ≤ C*(1/l) := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) (le_self_pow₀ l1 (by norm_num))) hC
  have e : nearErr C η r m l Q = 368*(1+C)*(1/l) + 288*(C*(1/(l:ℝ)^6)) + 192*(x3*η) + 192*(x3*w)
      + 96*(x9*η) + 112*(x9*x3*w) + 256*(1/Q) + 18432*(y*Q*η) + 4608*(y*Q*(r*w)) + 3072*(y*w)
      + 16*w := by
    simp only [nearErr, fluxErr, hw, x3, x9, y]; ring
  have e2 : 656*(1+C)/l + 256/Q + 200000*B*η + 8000*B*(r+1)/m =
      656*(1+C)*(1/l) + 256*(1/Q) + 200000*(B*η) + 8000*(B*(r*w)) + 8000*(B*w) := by
    simp only [hw]; ring
  rw [e, e2]
  have f1 := mul_le_mul_of_nonneg_right bx3 hη
  have f2 := mul_le_mul_of_nonneg_right bx3 w0
  have f3 := mul_le_mul_of_nonneg_right bx9 hη
  have f4 := mul_le_mul_of_nonneg_right b27 w0
  have f5 := mul_le_mul_of_nonneg_right byq hη
  have f6 := mul_le_mul_of_nonneg_right byq (mul_nonneg hr w0)
  have f7 := mul_le_mul_of_nonneg_right by1 w0
  have f8 := mul_le_mul_of_nonneg_right b1 w0
  have f9 : 0 ≤ B*η := by positivity
  have f10 : 0 ≤ B*w := by positivity
  have f11 : 0 ≤ (1+C)*(1/(l:ℝ)) := by positivity
  have f12 : 0 ≤ 1/(l:ℝ) := by positivity
  have f13 : 0 ≤ B*(r*w) := by positivity
  have f14 : C*(1/(l:ℝ)) ≤ (1+C)*(1/(l:ℝ)) := by nlinarith
  linarith

/-- Window depth. -/
noncomputable def lPar (C ε : ℝ) : ℕ := ⌈2624*(1+C)/ε⌉₊ + 2
/-- Pigeonhole resolution for the ratio 3^p/2^m. -/
noncomputable def QPar (ε : ℝ) : ℕ := ⌈1024/ε⌉₊ + 1
/-- The combined amplification 27^l·4^Q·Q. -/
noncomputable def BPar (C ε : ℝ) : ℕ := 27^(lPar C ε) * 4^(QPar ε) * QPar ε
/-- Merging date k = K² in `quantitative_shift`. -/
noncomputable def KPar (Cp C ε : ℝ) : ℕ := ⌈6400000*(BPar C ε)*Cp*(1+lPar C ε)/ε⌉₊ + 1
/-- **The explicit rate.** For the facet tolerance `ε`, the onset is
`(⌈1/ε⌉+1) · 3200000 · 27^l · 4^Q · Q · 2^(K²)` with `l, Q, K` as above. -/
noncomputable def Λ₀ (Cp C : ℝ) (ε : ℝ) : ℕ :=
  (⌈1/ε⌉₊+1) * (3200000 * BPar C ε * 2^(KPar Cp C ε ^ 2))

/-- Pure real bookkeeping for the final choice of parameters. -/
lemma budget {ε C Cp l Q B K2 K h n : ℝ} (he : 0 < ε)
    (l1 : 1 ≤ l) (q1 : 1 ≤ Q) (b1 : 1 ≤ B) (k2 : 1 ≤ K2) (k0 : 0 < K) (h0 : 0 ≤ h) (n0 : 0 < n)
    (hl : 2624*(1+C) ≤ l*ε) (hQ : 1024 ≤ Q*ε) (hK : 6400000*B*Cp*(1+l) ≤ K*ε)
    (hN : 3200000*B*K2*(h+1) ≤ n*ε) :
    (h+1)/n + (656*(1+C)/l + 256/Q + 200000*B*(K2*(h+1)/n + 2*Cp*(2+2*l)/K) +
      8000*B*(h+1)/n) < ε := by
  have i1 : 656*(1+C)/l ≤ ε/4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have i2 : 256/Q ≤ ε/4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have i3 : 200000*B*(2*Cp*(2+2*l)/K) ≤ ε/8 := by
    rw [mul_div_assoc', div_le_iff₀ k0]; linarith
  have hp : 0 ≤ h+1 := by linarith
  have i4 : (h+1)/n + 200000*B*(K2*(h+1)/n) + 8000*B*(h+1)/n ≤ ε/8 := by
    have e : (h+1)/n + 200000*B*(K2*(h+1)/n) + 8000*B*(h+1)/n =
        ((h+1) + 200000*B*K2*(h+1) + 8000*B*(h+1))/n := by ring
    rw [e, div_le_iff₀ n0]
    have a1 : (h+1) ≤ B*K2*(h+1) := by
      have : 1 ≤ B*K2 := one_le_mul_of_one_le_of_one_le b1 k2
      nlinarith
    have a2 : B*(h+1) ≤ B*K2*(h+1) := by
      have : B ≤ B*K2 := le_mul_of_one_le_right (by linarith) k2
      nlinarith
    nlinarith
  have e : 200000*B*(K2*(h+1)/n + 2*Cp*(2+2*l)/K) =
      200000*B*(K2*(h+1)/n) + 200000*B*(2*Cp*(2+2*l)/K) := by ring
  rw [e]
  linarith

open PrefixLandingLaw ApartDominationEffective in
/-- **`facet_event` with an explicit rate**: for any constant `Cp` of fabianfranz's
`quantitative_shift` and any mixing constant `C` (e.g. `Ch`), `Λ₀ Cp C` is a uniform rate. -/
theorem facetRate_Λ₀ {Cp C : ℝ} (hS : ShiftConst Cp) (hC : 0 < C) (osc : Osc C) :
    FacetRate (Λ₀ Cp C) := by
  intro ε he H N hN F d hf hd
  obtain ⟨l, hl⟩ : ∃ l, l = lPar C ε := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = QPar ε := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 27^l * 4^Q * Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ⌈6400000*(B:ℝ)*Cp*(1+l)/ε⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3200000 * B * 2^(K^2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ⌈1/ε⌉₊ + 1 := ⟨_, rfl⟩
  have hΛ : Λ₀ Cp C ε = c * Z := by
    rw [hc, hZ, hK, hB, hl, hQ]; rfl
  rw [hΛ] at hN
  have l2 : 2 ≤ l := by rw [hl, lPar]; omega
  have Q1 : 1 ≤ Q := by rw [hQ, QPar]; omega
  have K1 : 1 ≤ K := by omega
  have c1 : 1 ≤ c := by omega
  have q4 : 1 ≤ 4^Q * Q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p27 : 1 ≤ 27^l := Nat.one_le_pow _ _ (by norm_num)
  have pK : 1 ≤ 2^(K^2) := Nat.one_le_two_pow
  have B1 : 27^l ≤ B := by rw [hB, mul_assoc]; exact Nat.le_mul_of_pos_right _ q4
  have B2 : 4^Q ≤ B := by
    rw [hB]
    calc 4^Q ≤ 27^l * 4^Q := Nat.le_mul_of_pos_left _ p27
      _ ≤ 27^l * 4^Q * Q := Nat.le_mul_of_pos_right _ Q1
  have Z1 : 2*B ≤ Z := by
    rw [hZ]
    calc 2*B ≤ 3200000*B := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 3200000*B*2^(K^2) := Nat.le_mul_of_pos_right _ pK
  have Z2 : 2^(K^2) ≤ Z := by
    rw [hZ]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by omega))
  have ZN : Z*(H+1) ≤ N := by
    refine le_trans ?_ hN
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ c1
  have ZH : Z ≤ Z*(H+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : 3^l ≤ N := by
    have : 3^l ≤ 27^l := Nat.pow_le_pow_left (by norm_num) l
    omega
  have h4 : 2*4^Q ≤ N := by omega
  have hH : H ≤ N := by
    have : H+1 ≤ Z*(H+1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : 2^(K^2) ≤ N := by omega
  have main := facet_q hS hC osc l2 Q1 K1 h3 h4 hH h2 hf hd
  have N0 : (0:ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by positivity) h2)
  have hBr : (27:ℝ)^l*4^Q*Q ≤ B := by rw [hB]; push_cast; rfl
  have η0 : 0 ≤ 2^(K^2)*((H:ℝ)+1)/N + 2*Cp*(2+2*l)/K := by
    have := hS.1; positivity
  have ne := nearErr_le hC.le η0 (Nat.cast_nonneg H) N0 (by omega) Q1 hBr
  refine lt_of_le_of_lt main (lt_of_le_of_lt (add_le_add le_rfl ne) ?_)
  -- real bookkeeping
  have hl' : 2624*(1+C) ≤ (l:ℝ)*ε := by
    have : 2624*(1+C)/ε ≤ l := by
      rw [hl, lPar]; push_cast; linarith [Nat.le_ceil (2624*(1+C)/ε)]
    rwa [div_le_iff₀ he] at this
  have hQ' : 1024 ≤ (Q:ℝ)*ε := by
    have : 1024/ε ≤ Q := by
      rw [hQ, QPar]; push_cast; linarith [Nat.le_ceil (1024/ε)]
    rwa [div_le_iff₀ he] at this
  have hK' : 6400000*(B:ℝ)*Cp*(1+l) ≤ (K:ℝ)*ε := by
    have : 6400000*(B:ℝ)*Cp*(1+l)/ε ≤ K := by
      rw [hK]; push_cast; linarith [Nat.le_ceil (6400000*(B:ℝ)*Cp*(1+l)/ε)]
    rwa [div_le_iff₀ he] at this
  have hN' : 3200000*(B:ℝ)*2^(K^2)*((H:ℝ)+1) ≤ (N:ℝ)*ε := by
    have cε : 1 ≤ (c:ℝ)*ε := by
      have : 1/ε ≤ c := by rw [hc]; push_cast; linarith [Nat.le_ceil (1/ε)]
      rwa [div_le_iff₀ he] at this
    have r : ((c*Z*(H+1) : ℕ):ℝ) ≤ N := by exact_mod_cast hN
    have z : ((Z:ℕ):ℝ) = 3200000*(B:ℝ)*2^(K^2) := by rw [hZ]; push_cast; ring
    push_cast at r
    rw [z] at r
    have p : 0 ≤ 3200000*(B:ℝ)*2^(K^2)*((H:ℝ)+1) := by positivity
    calc 3200000*(B:ℝ)*2^(K^2)*((H:ℝ)+1) ≤ 3200000*(B:ℝ)*2^(K^2)*((H:ℝ)+1) * ((c:ℝ)*ε) :=
          le_mul_of_one_le_right p cε
      _ = ((c:ℝ) * (3200000*(B:ℝ)*2^(K^2)) * ((H:ℝ)+1)) * ε := by ring
      _ ≤ N*ε := mul_le_mul_of_nonneg_right r he.le
  exact budget he (by exact_mod_cast (show 1 ≤ l by omega)) (by exact_mod_cast Q1)
    (by exact_mod_cast (show 1 ≤ B by omega)) (one_le_pow₀ (by norm_num))
    (by exact_mod_cast (show 0 < K by omega)) (Nat.cast_nonneg H) N0 hl' hQ' hK' hN'

open PrefixLandingLaw ApartDominationEffective in
/-- `facet_event` with the explicit rate `Λ₀ Cp Ch`, where `Ch` is the explicit
mixing constant and `Cp` is the absolute constant of fabianfranz's `quantitative_shift`. -/
theorem facetRate_explicit : ∃ Cp : ℝ, ShiftConst Cp ∧ FacetRate (Λ₀ Cp Ch) := by
  obtain ⟨Cp, hS⟩ := shiftConst_exists
  exact ⟨Cp, hS, facetRate_Λ₀ hS Ch_pos osc_Ch⟩

/-! ## apart_domination with an explicit onset -/

/-- The explicit onset: `k₁ + 4·(⌈(C+20)/(ε/2)⌉ + log₂(2(Λ₀(ε/6)+2)) + 1)`. -/
noncomputable def K₀ (k₁ : ℕ) (C Cp ε : ℝ) : ℕ :=
  k₁ + 4*(⌈(C+20)/(ε/2)⌉₊ + Nat.log 2 (2*(Λ₀ Cp Ch (ε/2/3) + 2)) + 1)

open PrefixLandingLaw ApartDominationEffective ApartLandingSquare in
/-- **fabianfranz's `apart_domination` with an explicit onset.** The conclusion is his
verbatim, for every `k ≥ K₀ k₁ C Cp ε`, where `K₀` is the closed form above in the
absolute constants `k₁, C` (his `facet_gate_bound` / `facet_transfer`) and `Cp`
(his `quantitative_shift`), the explicit mixing constant `Ch`, and `ε`. -/
theorem apart_domination_explicit :
    ∃ (C₁ : ℝ) (k₁ : ℕ) (C Cp : ℝ), 0 < C₁ ∧ 0 < C ∧ ShiftConst Cp ∧ ∀ ε : ℝ, 0 < ε →
    ∀ k H K p c : ℕ, K₀ k₁ C Cp ε ≤ k →
    H ≤ 2^(k/2) → K ≤ 2^(k/2) → p ≤ 1 → c < 3^p →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart K x) →
    ∀ F d, facetStable H F → facetMean F d →
      Real.sqrt k * facetCount S p c F ≤ C₁*2^k*(d+ε) := by
  obtain ⟨C₁, k₁, C, hC₁, hC, h⟩ := apart_domination_rate
  obtain ⟨Cp, hS, hΛ⟩ := facetRate_explicit
  refine ⟨C₁, k₁, C, Cp, hC₁, hC, hS, ?_⟩
  intro ε he k H K p c hk
  set X := ⌈(C+20)/(ε/2)⌉₊
  set Y := Nat.log 2 (2*(Λ₀ Cp Ch (ε/2/3) + 2))
  have hk' : k₁ + 4*(X + Y + 1) ≤ k := hk
  have q : X + Y + 1 ≤ k/4 := by omega
  refine h _ hΛ ε he k H K p c (by omega) ?_ ?_
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (show X ≤ k/4 by omega))
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2*(Λ₀ Cp Ch (ε/2/3) + 2))
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end CollatzConjecture.Ceiling.FacetRateExplicit
