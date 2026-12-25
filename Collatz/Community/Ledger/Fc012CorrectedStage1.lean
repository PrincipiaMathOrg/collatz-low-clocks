import Mathlib

/-! Fc012CorrectedStage1 for lean-b5a0e173fb47: Lean-expressible
E_peak definition for fc012 (consumer lean-0f0d6887cae1).
Candidate CDEA counts (2, s+delta, t+2, s); partners i <= min (s+2)
(s+2+t), orders o = 0,1,2 for ACDE, DEAC, EACD with counts
(s+2-i, i+delta, s+2+t-i, i). gap = (CDEA - partner)/V, V = (3/2)^s,
is affine in c with the coefficients below (exact identity against the
beta formulas, verified in audit scripts of thinking-e). E is the
supremum over c in [0,2] of the minimum gap. NOTE: the earlier hid
equality E = F_r/F_s and single-gap witness equality are FALSE
(thinking-e counterexamples); only hid_le and min-gap witness
inequalities are to be proved in later stages. Nothing here yet
establishes the E sandwich or Gamma. -/
namespace Fc012CorrectedStage1

/-- Slope of gap in c. U = (3/2)^(t+2), V = (3/2)^s,
W = U / 2^(s+2+delta), Xi = 1/2^(s+2-i), Yi = 1/2^(i+delta),
p = (3/2)^i / V. -/
noncomputable def gapAlpha (s delta t i o : ℕ) : ℝ :=
  let U : ℝ := (3 / 2) ^ (t + 2)
  let V : ℝ := (3 / 2) ^ s
  let W : ℝ := U / 2 ^ (s + 2 + delta)
  let Xi : ℝ := 1 / 2 ^ (s + 2 - i)
  let Yi : ℝ := 1 / 2 ^ (i + delta)
  let p : ℝ := (3 / 2) ^ i / V
  match o with
  | 0 => -(6 * U + 1) / 4 - W + Yi * U + p
  | 1 => (2 * U - 1) / 4 - 2 * W + Xi * Yi * p - (1 - Yi) / V
  | _ => (2 * U - 1 - 4 * W) / 4 - (2 - Yi) * U / (3 / 2) ^ i + 1 / V

/-- Intercept of gap in c, same notation as gapAlpha. -/
noncomputable def gapBeta (s delta t i o : ℕ) : ℝ :=
  let U : ℝ := (3 / 2) ^ (t + 2)
  let V : ℝ := (3 / 2) ^ s
  let W : ℝ := U / 2 ^ (s + 2 + delta)
  let Xi : ℝ := 1 / 2 ^ (s + 2 - i)
  let Yi : ℝ := 1 / 2 ^ (i + delta)
  let p : ℝ := (3 / 2) ^ i / V
  match o with
  | 0 => 2 * p - 1 / 2 + 2 * (1 - Xi) * Yi * U - 3 / V
  | 1 => -1 / 2 - 1 / V + 2 * Xi * Yi * p + (2 * Yi - 4 * Xi * Yi) / V
  | _ => -1 / 2 - 1 / V - 2 * W / (3 / 2) ^ i + 2 * W
      + 2 * (1 - Xi) * Yi * U / (3 / 2) ^ i

/-- Affine gap (CDEA - partner)/V at parameter c. -/
noncomputable def gap (s delta t i o : ℕ) (c : ℝ) : ℝ :=
  gapAlpha s delta t i o * c + gapBeta s delta t i o

/-- Partner index set: i <= min (s+2) (s+2+t), o in {0,1,2}. -/
def partners (s t : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (min (s + 2) (s + 2 + t) + 1) ×ˢ Finset.range 3

theorem partners_nonempty (s t : ℕ) : (partners s t).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  simp [partners]

/-- Minimum gap over all partners and orders at c. -/
noncomputable def minGap (s delta t : ℕ) (c : ℝ) : ℝ :=
  ((partners s t).image
    (fun p => gap s delta t p.1 p.2 c)).min'
    ((partners_nonempty s t).image _)

/-- E_peak: supremum over c in [0,2] of the minimum gap. -/
noncomputable def Epeak (s delta t : ℕ) : ℝ :=
  sSup {y | ∃ c, 0 ≤ c ∧ c ≤ 2 ∧ y = minGap s delta t c}

theorem minGap_le_gap {s delta t i o : ℕ} (hi : i ≤ min (s + 2) (s + 2 + t))
    (ho : o < 3) (c : ℝ) :
    minGap s delta t c ≤ gap s delta t i o c := by
  unfold minGap
  apply Finset.min'_le
  apply Finset.mem_image.mpr
  exact ⟨(i, o), by simp only [partners, Finset.mem_product, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le hi, ho⟩, rfl⟩

theorem le_minGap {s delta t : ℕ} {B c : ℝ}
    (h : ∀ i, i ≤ min (s + 2) (s + 2 + t) → ∀ o, o < 3 →
      B ≤ gap s delta t i o c) :
    B ≤ minGap s delta t c := by
  unfold minGap
  apply Finset.le_min'
  intro y hy
  obtain ⟨⟨i, o⟩, hmem, rfl⟩ := Finset.mem_image.mp hy
  simp only [partners, Finset.mem_product, Finset.mem_range] at hmem
  exact h i (Nat.lt_succ_iff.mp hmem.1) o hmem.2

theorem minGap_le_Epeak {s delta t : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    minGap s delta t c ≤ Epeak s delta t := by
  unfold Epeak
  have hmem : minGap s delta t c ∈
      {y : ℝ | ∃ c, 0 ≤ c ∧ c ≤ 2 ∧ y = minGap s delta t c} :=
    ⟨c, hc0, hc2, rfl⟩
  have hbdd : BddAbove
      {y : ℝ | ∃ c, 0 ≤ c ∧ c ≤ 2 ∧ y = minGap s delta t c} := by
    refine ⟨2 * |gapAlpha s delta t 0 0| + |gapBeta s delta t 0 0|, ?_⟩
    rintro y ⟨c, hc0, hc2, rfl⟩
    have step1 : minGap s delta t c ≤ gap s delta t 0 0 c :=
      minGap_le_gap (Nat.zero_le _) (by norm_num) c
    refine le_trans step1 ?_
    unfold gap
    refine le_trans (add_le_add (le_abs_self _) (le_abs_self _)) ?_
    rw [abs_mul]
    have hcabs : |c| ≤ 2 := abs_le.mpr ⟨by linarith, hc2⟩
    have hmul : |gapAlpha s delta t 0 0| * |c|
        ≤ 2 * |gapAlpha s delta t 0 0| := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hcabs (abs_nonneg _)
    linarith

  exact le_csSup hbdd hmem

theorem Epeak_le_of_forall {s delta t : ℕ} {B : ℝ}
    (h : ∀ c, 0 ≤ c → c ≤ 2 → minGap s delta t c ≤ B) :
    Epeak s delta t ≤ B := by
  unfold Epeak
  have hne : ({y : ℝ | ∃ c, 0 ≤ c ∧ c ≤ 2 ∧ y = minGap s delta t c}).Nonempty :=
    ⟨minGap s delta t 0, ⟨0, le_refl 0, by norm_num, rfl⟩⟩
  refine csSup_le hne ?_
  rintro y ⟨c, hc0, hc2, rfl⟩
  exact h c hc0 hc2

/-- Witness form: a uniform lower bound on all gaps at one c0 in
[0,2] lower-bounds Epeak. This replaces the FALSE single-gap
witness equality. -/
theorem le_Epeak_of_forall_gap {s delta t : ℕ} {B c : ℝ}
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (h : ∀ i, i ≤ min (s + 2) (s + 2 + t) → ∀ o, o < 3 →
      B ≤ gap s delta t i o c) :
    B ≤ Epeak s delta t :=
  le_trans (le_minGap h) (minGap_le_Epeak hc0 hc2)

/-- Upper form: if at every c some partner/order gap is at most B,
then Epeak <= B. This is the shape hid_le will supply. -/
theorem Epeak_le_of_exists_gap {s delta t : ℕ} {B : ℝ}
    (h : ∀ c, 0 ≤ c → c ≤ 2 → ∃ i, i ≤ min (s + 2) (s + 2 + t) ∧
      ∃ o, o < 3 ∧ gap s delta t i o c ≤ B) :
    Epeak s delta t ≤ B := by
  apply Epeak_le_of_forall
  intro c hc0 hc2
  obtain ⟨i, hi, o, ho, hgap⟩ := h c hc0 hc2
  exact le_trans (minGap_le_gap hi ho c) hgap

end Fc012CorrectedStage1
