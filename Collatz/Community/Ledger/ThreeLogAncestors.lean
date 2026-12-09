import Collatz.Community.Ledger.PhysicalFirstHitTransfer

/-! Full physical first-hit sparsity through three binary logarithms.
The named Inselmann quantitative upper input remains an explicit hypothesis. -/


namespace CollatzConjecture.BinaryShortcutAncestors

open Function

/-- The only possible even and odd inverse candidates, with legality checked
against the actual shortcut map. -/
def parents (z : ℕ) : Finset ℕ :=
  ({2 * z, (2 * z - 1) / 3} : Finset ℕ).filter (fun q => shortcutStep q = z)

theorem mem_parents {z q : ℕ} : q ∈ parents z ↔ shortcutStep q = z := by
  constructor
  · intro hq
    exact (Finset.mem_filter.mp hq).2
  · intro hq
    apply Finset.mem_filter.mpr
    refine ⟨?_, hq⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases he : Even q
    · left
      have hdiv : q / 2 = z := by simpa only [shortcutStep, ite_eq_left he] using hq
      have hmod := Nat.even_iff.mp he
      omega
    · right
      have hdiv : (3 * q + 1) / 2 = z := by
        simpa only [shortcutStep, ite_eq_right he] using hq
      rw [Nat.even_iff] at he
      omega

theorem parents_card_le (z : ℕ) : (parents z).card ≤ 2 := by
  calc
    _ ≤ ({2 * z, (2 * z - 1) / 3} : Finset ℕ).card := Finset.card_filter_le _ _
    _ ≤ 2 := by
      have hh := Finset.card_insert_le (2 * z) ({(2 * z - 1) / 3} : Finset ℕ)
      simpa only [Finset.card_singleton] using hh

theorem parent_set_finite (z : ℕ) : {q : ℕ | shortcutStep q = z}.Finite := by
  have he : {q : ℕ | shortcutStep q = z} = (parents z : Set ℕ) := by
    ext q
    exact mem_parents.symm
  rw [he]
  exact (parents z).finite_toSet

theorem parent_set_ncard_le (z : ℕ) : {q : ℕ | shortcutStep q = z}.ncard ≤ 2 := by
  have he : {q : ℕ | shortcutStep q = z} = (parents z : Set ℕ) := by
    ext q
    exact mem_parents.symm
  rw [he]
  simpa only [Set.ncard_coe_finset] using parents_card_le z

def level (z : ℕ) : ℕ → Finset ℕ
  | 0 => {z}
  | s + 1 => (level z s).biUnion parents

theorem mem_level {z q s : ℕ} : q ∈ level z s ↔ shortcutStep^[s] q = z := by
  induction s generalizing q with
  | zero => simp [level]
  | succ s ih =>
    constructor
    · intro hq
      obtain ⟨y, hy, hqy⟩ := Finset.mem_biUnion.mp hq
      have hstep := mem_parents.mp hqy
      rw [iterate_succ_apply, hstep]
      exact ih.mp hy
    · intro hq
      apply Finset.mem_biUnion.mpr
      refine ⟨shortcutStep q, ?_, mem_parents.mpr rfl⟩
      exact ih.mpr (by simpa only [iterate_succ_apply] using hq)

theorem level_card_le (z s : ℕ) : (level z s).card ≤ 2 ^ s := by
  induction s with
  | zero => simp [level]
  | succ s ih =>
    calc
      _ ≤ ∑ y ∈ level z s, (parents y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ level z s, 2 := Finset.sum_le_sum (fun y _hy => parents_card_le y)
      _ = (level z s).card * 2 := by simp
      _ ≤ 2 ^ s * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (s + 1) := (pow_succ _ _).symm

/-- All positive sources with an actual shortcut hit by `H`, including time zero. -/
def ancestorBall (z H : ℕ) : Finset ℕ :=
  ((Finset.range (H + 1)).biUnion (level z)).filter (fun q => 0 < q)

theorem mem_ancestorBall {z H q : ℕ} :
    q ∈ ancestorBall z H ↔ 0 < q ∧ ∃ s ≤ H, shortcutStep^[s] q = z := by
  constructor
  · intro hq
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hq
    obtain ⟨s, hs, hlevel⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨hpos, s, by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hs,
      mem_level.mp hlevel⟩
  · rintro ⟨hpos, s, hs, hhit⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨s, ?_, mem_level.mpr hhit⟩, hpos⟩
    exact Finset.mem_range.mpr (by omega)

theorem target_mem_ancestorBall {z : ℕ} (hz : 0 < z) (H : ℕ) :
    z ∈ ancestorBall z H :=
  mem_ancestorBall.mpr ⟨hz, 0, Nat.zero_le _, by simp⟩

private theorem sum_two_pow_add_one (H : ℕ) :
    (∑ s ∈ Finset.range H, (2 : ℕ) ^ s) + 1 = 2 ^ H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- The binary-tree bound is proved from the actual two-parent calculation. -/
theorem ancestorBall_card_le (z H : ℕ) : (ancestorBall z H).card ≤ 2 ^ (H + 1) - 1 := by
  calc
    _ ≤ ((Finset.range (H + 1)).biUnion (level z)).card := Finset.card_filter_le _ _
    _ ≤ ∑ s ∈ Finset.range (H + 1), (level z s).card := Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.range (H + 1), 2 ^ s :=
      Finset.sum_le_sum (fun s _hs => level_card_le z s)
    _ = 2 ^ (H + 1) - 1 := by have := sum_two_pow_add_one (H + 1); omega

theorem hit_by_iff_first_hit_by {z q H : ℕ} :
    (∃ s ≤ H, shortcutStep^[s] q = z) ↔
      ∃ s ≤ H, shortcutStep^[s] q = z ∧ ∀ j < s, shortcutStep^[j] q ≠ z := by
  constructor
  · rintro ⟨s, hs, hhit⟩
    have hex : ∃ k, shortcutStep^[k] q = z := ⟨s, hhit⟩
    refine ⟨Nat.find hex, (Nat.find_min' hex hhit).trans hs, Nat.find_spec hex, ?_⟩
    intro j hj
    exact Nat.find_min hex hj
  · rintro ⟨s, hs, hhit, _⟩
    exact ⟨s, hs, hhit⟩

theorem mem_ancestorBall_iff_first_hit {z q H : ℕ} :
    q ∈ ancestorBall z H ↔ 0 < q ∧
      ∃ s ≤ H, shortcutStep^[s] q = z ∧ ∀ j < s, shortcutStep^[j] q ≠ z := by
  rw [mem_ancestorBall, hit_by_iff_first_hit_by]

theorem finite_sources_card_le {z H : ℕ} {S : Finset ℕ}
    (hpos : ∀ q ∈ S, 0 < q)
    (hhit : ∀ q ∈ S, ∃ s ≤ H, shortcutStep^[s] q = z) :
    S.card ≤ 2 ^ (H + 1) - 1 := by
  apply (Finset.card_le_card (t := ancestorBall z H) ?_).trans (ancestorBall_card_le z H)
  intro q hq
  exact mem_ancestorBall.mpr ⟨hpos q hq, hhit q hq⟩

#print axioms mem_parents
#print axioms ancestorBall_card_le
#print axioms hit_by_iff_first_hit_by

end CollatzConjecture.BinaryShortcutAncestors


/-!
# The remaining late part of the three-logarithm first-hit window

The analytic input is exactly the already accepted
`InselmannHeightBand.QuantitativeUpperInput`, at epsilon = 1/16.
No new estimate on the analytic exceptional set is asserted.
-/

namespace CollatzConjecture.ThreeLogHeightBand

open Function InselmannHeightBand

/-- Good sources above X^(3/4) cannot reach the upper half of the cutoff
throughout the extended band [3/4 log_2 X, 3 log_2 X]. -/
theorem good_large_source_lt_half_extended {X q s : ℕ}
    (hX : 2 ^ 33 ≤ X) (hqX : q ≤ X)
    (hlarge : (X : ℝ) ^ (3 / 4 : ℝ) < q) (hgood : Good q)
    (hslo : (3 / 4 : ℝ) * Real.logb 2 X ≤ (s : ℝ))
    (hshi : (s : ℝ) ≤ 3 * Real.logb 2 X) :
    (shortcutStep^[s] q : ℝ) < (X : ℝ) / 2 := by
  have hXone : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hXpos : (0 : ℝ) < X := lt_trans zero_lt_one hXone
  have hqpos : (0 : ℝ) < q :=
    lt_trans (Real.rpow_pos_of_pos hXpos _) hlarge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log X := Real.log_pos hXone
  have hlogq : (3 / 4 : ℝ) * Real.log X < Real.log q := by
    have hh := Real.log_lt_log (Real.rpow_pos_of_pos hXpos _) hlarge
    rwa [Real.log_rpow hXpos] at hh
  have hupperclock : (s : ℝ) * Real.log 2 ≤ 3 * Real.log X := by
    have hh := mul_le_mul_of_nonneg_right hshi hlog2.le
    dsimp only [Real.logb] at hh
    field_simp at hh
    nlinarith
  have hlowerclock : (3 / 4 : ℝ) * Real.log X ≤ (s : ℝ) * Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hslo hlog2.le
    dsimp only [Real.logb] at hh
    field_simp at hh
    nlinarith
  have hhorizon : (s : ℝ) ≤ Real.logb 2 q / kappa := by
    apply (le_div_iff₀ kappa_pos).mpr
    apply (le_div_iff₀ hlog2).mpr
    have hka := mul_le_mul_of_nonneg_right kappa_bounds.2.le
      (mul_nonneg (Nat.cast_nonneg s) hlog2.le)
    have hsu := mul_le_mul_of_nonneg_left hupperclock (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hheight := hgood s hhorizon
  let P : ℝ := (Real.sqrt 3 / 2) ^ s * (q : ℝ) ^ (17 / 16 : ℝ)
  have hrpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hlogP : Real.log P =
      (s : ℝ) * Real.log (Real.sqrt 3 / 2) + (17 / 16 : ℝ) * Real.log q := by
    dsimp [P]
    rw [Real.log_mul (pow_ne_zero _ hrpos.ne') (Real.rpow_pos_of_pos hqpos _).ne',
      Real.log_pow, Real.log_rpow hqpos]
  have hcontraction : (s : ℝ) * Real.log (Real.sqrt 3 / 2) ≤
      -(3 / 4 : ℝ) * kappa * Real.log X := by
    rw [log_contraction]
    have hh := mul_le_mul_of_nonneg_left hlowerclock kappa_pos.le
    nlinarith
  have hqlog : Real.log q ≤ Real.log X :=
    Real.log_le_log hqpos (by exact_mod_cast hqX)
  have hlogPupper : Real.log P ≤
      ((17 / 16 : ℝ) - (3 / 4 : ℝ) * kappa) * Real.log X := by
    rw [hlogP]
    nlinarith
  have hXlogbudget : 33 * Real.log 2 ≤ Real.log X := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 33)
      (by exact_mod_cast hX : (2 : ℝ) ^ 33 ≤ X)
    rwa [Real.log_pow] at hh
  have hlogstrict : ((17 / 16 : ℝ) - (3 / 4 : ℝ) * kappa) * Real.log X <
      Real.log X - Real.log 2 := by
    have hh := mul_lt_mul_of_pos_right kappa_bounds.1 hlogX
    nlinarith
  have hPlt : P < (X : ℝ) / 2 := by
    apply (Real.log_lt_log_iff hPpos (by positivity)).mp
    rw [Real.log_div hXpos.ne' (by norm_num)]
    exact hlogPupper.trans_lt hlogstrict
  exact hheight.trans_lt hPlt

/-- All actual sources with a target hit in the extended late band. -/
noncomputable def lateBandSources (X z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun q => ∃ s : ℕ,
    (3 / 4 : ℝ) * Real.logb 2 X ≤ (s : ℝ) ∧
      (s : ℝ) ≤ 3 * Real.logb 2 X ∧ shortcutStep^[s] q = z)

theorem lateBandSources_subset_small_union_bad {X z : ℕ}
    (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    lateBandSources X z ⊆
      Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ∪ badSources X := by
  classical
  intro q hq
  obtain ⟨hqrange, s, hslo, hshi, hhit⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqone, hqX⟩ := Finset.mem_Icc.mp hqrange
  by_cases hsmall : (q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ)
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hqone, Nat.le_floor hsmall⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hqrange, ?_⟩
    intro hgood
    have hh := good_large_source_lt_half_extended hX hqX (lt_of_not_ge hsmall) hgood hslo hshi
    rw [hhit] at hh
    exact (not_lt_of_ge hz) hh

/-- The late-band count uses precisely the same external exceptional-set
constants as the previously accepted central band. -/
theorem late_source_count_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    (lateBandSources X z).card ≤
      (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D) := by
  classical
  have hcard : (lateBandSources X z).card ≤
      ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ + (badSources X).card := by
    calc
      _ ≤ (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ∪ badSources X).card :=
        Finset.card_le_card (lateBandSources_subset_small_union_bad hX hz)
      _ ≤ (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊).card + (badSources X).card :=
        Finset.card_union_le _ _
      _ = _ := by simp
  have hcardR : ((lateBandSources X z).card : ℝ) ≤
      (⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) + (badSources X).card := by exact_mod_cast hcard
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) (3 / 4 : ℝ))
  have hb := hbad X (by omega)
  linarith

theorem late_simplified_source_count_bound {C D : ℝ} (hC : 0 ≤ C)
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    (lateBandSources X z).card ≤ (C + 1) * (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) := by
  have hb := late_source_count_bound hbad hX hz
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hs : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by have := min_le_left (1 / 4 : ℝ) D; linarith)
  have hd : (X : ℝ) ^ (1 - D) ≤ (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by have := min_le_right (1 / 4 : ℝ) D; linarith)
  have hcm := mul_le_mul_of_nonneg_left hd hC
  nlinarith

#print axioms good_large_source_lt_half_extended
#print axioms late_source_count_bound
#print axioms late_simplified_source_count_bound

end CollatzConjecture.ThreeLogHeightBand


namespace CollatzConjecture.ThreeLogBudgets

/-- The binary predecessor-tree budget at the rounded three-quarter log clock. -/
theorem early_power_le {X : ℕ} (hX : 1 ≤ X) :
    (2 : ℝ) ^ (⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ + 1) ≤
      2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hXone
  have hlog : 0 ≤ Real.logb 2 (X : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hXone
  have hfloor : (⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ : ℝ) ≤
      (3 / 4 : ℝ) * Real.logb 2 (X : ℝ) :=
    Nat.floor_le (mul_nonneg (by norm_num) hlog)
  have hpower : (2 : ℝ) ^ ⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ ≤
      (2 : ℝ) ^ ((3 / 4 : ℝ) * Real.logb 2 (X : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
  have he : (2 : ℝ) ^ ((3 / 4 : ℝ) * Real.logb 2 (X : ℝ)) =
      (X : ℝ) ^ (3 / 4 : ℝ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hXpos]
  calc
    (2 : ℝ) ^ (⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ + 1) =
        2 * (2 : ℝ) ^ ⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ := by rw [pow_succ]; ring
    _ ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left (hpower.trans_eq he) (by norm_num)

/-- The finite early ancestor bound retains the zero-clock source. -/
theorem early_card_le {ι : Type*} (S : Finset ι) {X : ℕ} (hX : 1 ≤ X)
    (hcard : S.card ≤ 2 ^ (⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ + 1)) :
    (S.card : ℝ) ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
  have hh : (S.card : ℝ) ≤
      (2 : ℝ) ^ (⌊(3 / 4 : ℝ) * Real.logb 2 (X : ℝ)⌋₊ + 1) := by
    exact_mod_cast hcard
  exact hh.trans (early_power_le hX)

/-- The final saving remains positive for every positive external exceptional exponent. -/
theorem eta_pos {D : ℝ} (hD : 0 < D) : 0 < min (1 / 4 : ℝ) D :=
  lt_min (by norm_num) hD

/-- Combine the early-tree count and the late good/bad-source count without
changing the external constants into claimed numerical values. -/
theorem combine_count_bounds {X C D : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C) :
    3 * X ^ (3 / 4 : ℝ) + C * X ^ (1 - D) ≤
      (C + 3) * X ^ (1 - min (1 / 4 : ℝ) D) := by
  have hfirst : X ^ (3 / 4 : ℝ) ≤ X ^ (1 - min (1 / 4 : ℝ) D) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hh := min_le_left (1 / 4 : ℝ) D
    linarith
  have hsecond : X ^ (1 - D) ≤ X ^ (1 - min (1 / 4 : ℝ) D) := by
    apply Real.rpow_le_rpow_of_exponent_le hX
    have hh := min_le_right (1 / 4 : ℝ) D
    linarith
  have ha := mul_le_mul_of_nonneg_left hfirst (by norm_num : (0 : ℝ) ≤ 3)
  have hb := mul_le_mul_of_nonneg_left hsecond hC
  nlinarith only [ha, hb]

/-- Apply the final real-power budget to an actual finite count already partitioned
into its early and late parts. -/
theorem count_le_final_power {X : ℕ} {N C D : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C)
    (hcount : N ≤ 3 * (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D)) :
    N ≤ (C + 3) * (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
  hcount.trans (combine_count_bounds (by exact_mod_cast hX) hC)

#print axioms early_power_le
#print axioms early_card_le
#print axioms eta_pos
#print axioms combine_count_bounds
#print axioms count_le_final_power

end CollatzConjecture.ThreeLogBudgets


namespace CollatzConjecture.ThreeLogAncestorSparsity

open Function

/-- The actual quantity A(X,H;z): positive odd starts at most X whose FIRST
shortcut hit to z is at a clock at most H. Clock zero is included. -/
noncomputable def ancestors (X H z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun q => Odd q ∧ ∃ s ≤ H,
    shortcutStep^[s] q = z ∧ ∀ j < s, shortcutStep^[j] q ≠ z)

theorem mem_ancestors {X H z q : ℕ} : q ∈ ancestors X H z ↔
    1 ≤ q ∧ q ≤ X ∧ Odd q ∧ ∃ s ≤ H,
      shortcutStep^[s] q = z ∧ ∀ j < s, shortcutStep^[j] q ≠ z := by
  classical
  simp only [ancestors, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Equivalent any-hit definition, proved without an assumption on cycles. -/
theorem mem_ancestors_iff_hit_by {X H z q : ℕ} : q ∈ ancestors X H z ↔
    1 ≤ q ∧ q ≤ X ∧ Odd q ∧ ∃ s ≤ H, shortcutStep^[s] q = z := by
  rw [mem_ancestors, ← BinaryShortcutAncestors.hit_by_iff_first_hit_by]

theorem target_mem_ancestors {X H z : ℕ} (hz : Odd z) (hzX : z ≤ X) :
    z ∈ ancestors X H z := by
  apply mem_ancestors.mpr
  exact ⟨hz.pos, hzX, hz, 0, Nat.zero_le _, by simp, by simp⟩

theorem one_le_card_of_odd_target {X H z : ℕ} (hz : Odd z) (hzX : z ≤ X) :
    1 ≤ (ancestors X H z).card :=
  Finset.one_le_card.mpr ⟨z, target_mem_ancestors hz hzX⟩

noncomputable def horizon (X : ℕ) : ℕ := ⌊3 * Real.logb 2 (X : ℝ)⌋₊

noncomputable def ancestorCount (X z : ℕ) : ℝ := (ancestors X (horizon X) z).card

theorem ancestorCount_nonneg (X z : ℕ) : 0 ≤ ancestorCount X z := Nat.cast_nonneg _

/-- Every clock through the full horizon belongs either to the explicitly
counted binary tree or to the extended height band. -/
theorem ancestors_subset_early_union_late {X z : ℕ} (hX : 1 ≤ X) :
    ancestors X (horizon X) z ⊆
      BinaryShortcutAncestors.ancestorBall z ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊ ∪
        ThreeLogHeightBand.lateBandSources X z := by
  classical
  intro q hq
  obtain ⟨hqone,hqX,hqodd,s,hs,hhit,_⟩ := mem_ancestors.mp hq
  by_cases hearly : s ≤ ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊
  · exact Finset.mem_union_left _
      (BinaryShortcutAncestors.mem_ancestorBall.mpr ⟨hqone,s,hearly,hhit⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hqone,hqX⟩,s,?_,?_,hhit⟩
    · exact (Nat.lt_of_floor_lt (by omega :
        ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊ < s)).le
    · have hlog : 0 ≤ Real.logb 2 (X : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hX)
      have hfloor := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlog)
      exact (show (s : ℝ) ≤ ⌊3 * Real.logb 2 (X : ℝ)⌋₊ by exact_mod_cast hs).trans hfloor

/-- The exact input constants remain visible. The additional early-source
cost is derived from actual inverse branches and retains q=z at clock zero. -/
theorem three_log_count_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (InselmannHeightBand.badSources X).card ≤
      C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    ancestorCount X z ≤ 3 * (X : ℝ) ^ (3 / 4 : ℝ) +
      C * (X : ℝ) ^ (1 - D) := by
  classical
  have hXone : 1 ≤ X := by omega
  let early := BinaryShortcutAncestors.ancestorBall z
    ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊
  have hearlyNat : early.card ≤ 2 ^ (⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊ + 1) :=
    (BinaryShortcutAncestors.ancestorBall_card_le z _).trans (Nat.sub_le _ _)
  have hearly := ThreeLogBudgets.early_card_le early hXone hearlyNat
  have hlate := ThreeLogHeightBand.late_source_count_bound hbad hX hz
  have hcard : (ancestors X (horizon X) z).card ≤
      early.card + (ThreeLogHeightBand.lateBandSources X z).card := by
    exact (Finset.card_le_card (ancestors_subset_early_union_late hXone)).trans
      (Finset.card_union_le _ _)
  have hcardR : ancestorCount X z ≤
      (early.card : ℝ) + (ThreeLogHeightBand.lateBandSources X z).card := by
    dsimp only [ancestorCount]
    exact_mod_cast hcard
  linarith

/-- Explicit functions of the analytic input constants: epsilon=min(1/4,D),
constant=C+3, and cutoff X0=2^33. No numerical D is asserted from the paper. -/
theorem three_log_power_bound {C D : ℝ} (hC : 0 ≤ C)
    (hbad : ∀ X : ℕ, 1 ≤ X → (InselmannHeightBand.badSources X).card ≤
      C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    ancestorCount X z ≤ (C + 3) * (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
  ThreeLogBudgets.count_le_final_power (by omega) hC (three_log_count_bound hbad hX hz)

/-- Conditional three-logarithm sparsity for the actual full finite-clock
ancestor count, uniform in all high targets. -/
theorem exists_uniform_three_log_sparsity
    (hinput : InselmannHeightBand.QuantitativeUpperInput) :
    ∃ A epsilon : ℝ, 0 < A ∧ 0 < epsilon ∧ epsilon ≤ 1 / 4 ∧
      ∀ X : ℕ, 2 ^ 33 ≤ X → ∀ z : ℕ, (X : ℝ) / 2 ≤ z →
        ancestorCount X z ≤ A * (X : ℝ) ^ (1 - epsilon) := by
  obtain ⟨C,D,hC,hD,_hD1,hbad⟩ := hinput
  refine ⟨C+3,min (1/4 : ℝ) D,by linarith,ThreeLogBudgets.eta_pos hD,
    min_le_left _ _,?_⟩
  intro X hX z hz
  exact three_log_power_bound hC.le hbad hX hz

/-- Arbitrary physical high-target sequences inherit a summable normalized
bound for all first hits by three binary logarithms. -/
theorem exists_summable_full_ancestor_transfer
    (hinput : InselmannHeightBand.QuantitativeUpperInput) :
    ∃ A epsilon : ℝ, 0 < A ∧ 0 < epsilon ∧
      ∀ z : ℕ → ℕ, (∀ K, ((2 ^ K : ℕ) : ℝ) / 2 ≤ z K) →
        Summable (fun K : ℕ => ancestorCount (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ)) := by
  obtain ⟨A,e,hA,he,_he1,hcount⟩ := exists_uniform_three_log_sparsity hinput
  refine ⟨A,e,hA,he,?_⟩
  intro z hz
  apply PhysicalTransferSummability.dyadic_summable (K0:=33) hA.le he
    (fun K => ancestorCount_nonneg _ _)
  intro K hK
  exact hcount _ (Nat.pow_le_pow_right (by norm_num) hK) _ (hz K)

#print axioms target_mem_ancestors
#print axioms mem_ancestors_iff_hit_by
#print axioms three_log_count_bound
#print axioms three_log_power_bound
#print axioms exists_uniform_three_log_sparsity
#print axioms exists_summable_full_ancestor_transfer

end CollatzConjecture.ThreeLogAncestorSparsity
