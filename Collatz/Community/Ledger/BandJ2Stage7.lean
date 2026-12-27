import Mathlib

/-! Stage7 draft lean-282e40ac071f DO NOT SUBMIT until stage6 verdict:
generic assembly bridges for the band/redundancy stages. (a) concrete
t = (2/3)^(m+2), m >= 6 gives 0 < t <= (2/3)^8 < 1, feeding the stage1
factor-negativity hypotheses; (b) G-interval alpha in [T/2, 3T/2] gives
|alpha - T| <= T/2 and the band bound |gap| <= (T/2) * C for
gap = (alpha - T) * f with |f| <= C; (c) finite/tail case-split:
gap_other < 0 for m <= 12 (finite scan, stage6) and for m > 12
(core/high corner bounds, stages 3-4) implies gap_other < 0 for all
m >= 6, as an explicit-hypothesis assembly. Concrete predicate
identification and the per-case instantiation of the hypotheses are
NOT in this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage7

theorem t_pos (m : ℕ) : (0 : ℝ) < (2 / 3) ^ (m + 2) :=
  pow_pos (by norm_num) _

theorem t_le_of_m_ge_six {m : ℕ} (hm : 6 ≤ m) :
    (2 / 3 : ℝ) ^ (m + 2) ≤ (2 / 3) ^ 8 := by
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

theorem t_lt_one_of_m_ge_six {m : ℕ} (hm : 6 ≤ m) :
    (2 / 3 : ℝ) ^ (m + 2) < 1 :=
  lt_of_le_of_lt (t_le_of_m_ge_six hm) (by norm_num)

theorem t_mem_Icc_of_m_ge_six {m : ℕ} (hm : 6 ≤ m) :
    (2 / 3 : ℝ) ^ (m + 2) ∈ Set.Icc 0 ((2 / 3) ^ 8) :=
  ⟨le_of_lt (t_pos m), t_le_of_m_ge_six hm⟩

theorem abs_alpha_sub_T_le {alpha T : ℝ} (hT : 0 < T)
    (hlo : T / 2 ≤ alpha) (hhi : alpha ≤ 3 * T / 2) :
    |alpha - T| ≤ T / 2 := by
  rw [abs_le]
  constructor <;> linarith

theorem alpha_pos_of_mem {alpha T : ℝ} (hT : 0 < T)
    (hlo : T / 2 ≤ alpha) : 0 < alpha := by linarith

theorem alpha_div_T_mem {alpha T : ℝ} (hT : 0 < T)
    (hlo : T / 2 ≤ alpha) (hhi : alpha ≤ 3 * T / 2) :
    alpha / T ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  constructor
  · rw [le_div_iff₀ hT]; linarith
  · rw [div_le_iff₀ hT]; linarith

theorem band_abs_le {gap alpha T f C : ℝ} (hT : 0 < T)
    (hlo : T / 2 ≤ alpha) (hhi : alpha ≤ 3 * T / 2)
    (hgap : gap = (alpha - T) * f) (hf : |f| ≤ C) (hC : 0 ≤ C) :
    |gap| ≤ (T / 2) * C := by
  rw [hgap, abs_mul]
  exact mul_le_mul (abs_alpha_sub_T_le hT hlo hhi) hf (abs_nonneg f)
    (by linarith)

theorem band_abs_le_of_factor_neg {gap alpha T f C : ℝ} (hT : 0 < T)
    (hlo : T / 2 ≤ alpha) (hhi : alpha ≤ 3 * T / 2)
    (hgap : gap = (alpha - T) * f) (hf : f < 0) (hfC : -C ≤ f)
    (hC : 0 ≤ C) :
    |gap| ≤ (T / 2) * C := by
  apply band_abs_le hT hlo hhi hgap _ hC
  rw [abs_le]
  constructor <;> linarith

theorem gap_neg_of_alpha_gt {gap alpha T f : ℝ}
    (hgap : gap = (alpha - T) * f) (hf : f < 0) (h : T < alpha) :
    gap < 0 := by
  rw [hgap]
  exact mul_neg_of_pos_of_neg (by linarith) hf

theorem gap_pos_of_alpha_lt {gap alpha T f : ℝ}
    (hgap : gap = (alpha - T) * f) (hf : f < 0) (h : alpha < T) :
    0 < gap := by
  rw [hgap]
  exact mul_pos_of_neg_of_neg (by linarith) hf

/-- Finite/tail assembly: the m <= 12 finite scan and the m > 12
corner bounds together give the redundancy sign for every m >= 6.
The two hypotheses are exactly the stage6 and stages3-4 outputs,
to be instantiated per pair (j, d). -/
theorem redundancy_all {gap : ℕ → ℝ}
    (hfinite : ∀ m : ℕ, 6 ≤ m → m ≤ 12 → gap m < 0)
    (htail : ∀ m : ℕ, 12 < m → gap m < 0) :
    ∀ m : ℕ, 6 ≤ m → gap m < 0 := by
  intro m hm
  by_cases h : m ≤ 12
  · exact hfinite m hm h
  · exact htail m (by omega)

theorem redundancy_all_real {gap : ℝ → ℝ}
    (hfinite : ∀ m : ℝ, 6 ≤ m → m ≤ 12 → gap m < 0)
    (htail : ∀ m : ℝ, 12 < m → gap m < 0) :
    ∀ m : ℝ, 6 ≤ m → gap m < 0 := by
  intro m hm
  by_cases h : m ≤ 12
  · exact hfinite m hm h
  · exact htail m (by linarith)

end BandJ2Stage7
