import Collatz.Community.Ledger.ThreeLogAncestors

/-! # All-clock ancestor sparsity for targets without a tiny visitor

Conditional on the same explicit `InselmannHeightBand` exceptional-set bound
used by `ThreeLogAncestors`, the sources `q ≤ X` that hit a high target
`z ≥ X/2` at *any* shortcut clock are few, provided no positive start
`y ≤ 2 X^(1/16)` reaches `z`. A good source above `X^(3/4)` is below `X/2`
throughout its horizon and has dropped to at most `2 q^(1/16)` at the end of
it, so a later hit would pass through such a tiny visitor.
-/

namespace CollatzConjecture
namespace AllClockAncestors

open Function InselmannHeightBand

private theorem shortcutStep_pos' {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  by_cases he : Even n
  · rw [ite_eq_left he]
    have := Nat.even_iff.mp he
    omega
  · rw [ite_eq_right he]
    omega

private theorem shortcutIterate_pos' {n : ℕ} (hn : 0 < n) (s : ℕ) :
    0 < shortcutStep^[s] n := by
  induction s with
  | zero => simpa using hn
  | succ s ih =>
    rw [iterate_succ_apply']
    exact shortcutStep_pos' ih

/-- A good source above `X^(3/4)` stays below `X/2` at every clock from
`(3/4) log₂ X` to the end of its own horizon `log₂ q / κ`. -/
theorem good_large_source_lt_half_full_horizon {X q s : ℕ}
    (hX : 2 ^ 33 ≤ X) (hqX : q ≤ X)
    (hlarge : (X : ℝ) ^ (3 / 4 : ℝ) < q) (hgood : Good q)
    (hslo : (3 / 4 : ℝ) * Real.logb 2 X ≤ (s : ℝ))
    (hhor : (s : ℝ) ≤ Real.logb 2 q / kappa) :
    (shortcutStep^[s] q : ℝ) < (X : ℝ) / 2 := by
  have hXone : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hXpos : (0 : ℝ) < X := lt_trans zero_lt_one hXone
  have hqpos : (0 : ℝ) < q :=
    lt_trans (Real.rpow_pos_of_pos hXpos _) hlarge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log X := Real.log_pos hXone
  have hlowerclock : (3 / 4 : ℝ) * Real.log X ≤ (s : ℝ) * Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hslo hlog2.le
    dsimp only [Real.logb] at hh
    field_simp at hh
    nlinarith
  have hheight := hgood s hhor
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

/-- At the end of its horizon a good source has dropped to at most `2 q^(1/16)`. -/
theorem good_source_small_at_horizon {q : ℕ} (hq : 1 ≤ q) (hgood : Good q) :
    (shortcutStep^[⌊Real.logb 2 q / kappa⌋₊] q : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 16 : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 ≤ Real.logb 2 (q : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  have hquot : 0 ≤ Real.logb 2 (q : ℝ) / kappa := div_nonneg hlogq kappa_pos.le
  have hfloor_le : ((⌊Real.logb 2 (q : ℝ) / kappa⌋₊ : ℕ) : ℝ) ≤ Real.logb 2 q / kappa :=
    Nat.floor_le hquot
  have hfloor_gt : Real.logb 2 (q : ℝ) / kappa <
      ((⌊Real.logb 2 (q : ℝ) / kappa⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hheight := hgood _ hfloor_le
  have hrpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hpow : (Real.sqrt 3 / 2) ^ ⌊Real.logb 2 (q : ℝ) / kappa⌋₊ ≤ 2 / (q : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos hrpos _) (by positivity)).mp
    rw [Real.log_pow, log_contraction, Real.log_div (by norm_num) hqne]
    have h1 : Real.logb 2 (q : ℝ) <
        (((⌊Real.logb 2 (q : ℝ) / kappa⌋₊ : ℕ) : ℝ) + 1) * kappa :=
      (div_lt_iff₀ kappa_pos).mp hfloor_gt
    have h2 : Real.log (q : ℝ) = Real.logb 2 q * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
    have h4 : Real.log (q : ℝ) <
        (((⌊Real.logb 2 (q : ℝ) / kappa⌋₊ : ℕ) : ℝ) + 1) * kappa * Real.log 2 := by
      rw [h2]
      exact mul_lt_mul_of_pos_right h1 hlog2
    have h5 : kappa * Real.log 2 < Real.log 2 := by
      have hk := kappa_bounds.2
      nlinarith
    linarith only [h4, h5]
  have hq17 : (q : ℝ) ^ (17 / 16 : ℝ) = (q : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ) := by
    rw [show (17 / 16 : ℝ) = 1 + 1 / 16 by norm_num, Real.rpow_add hqpos, Real.rpow_one]
  calc
    (shortcutStep^[⌊Real.logb 2 (q : ℝ) / kappa⌋₊] q : ℝ) ≤
        (Real.sqrt 3 / 2) ^ ⌊Real.logb 2 (q : ℝ) / kappa⌋₊ * (q : ℝ) ^ (17 / 16 : ℝ) := hheight
    _ ≤ (2 / (q : ℝ)) * ((q : ℝ) * (q : ℝ) ^ (1 / 16 : ℝ)) := by
      rw [hq17]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * ((q : ℝ) / (q : ℝ)) * (q : ℝ) ^ (1 / 16 : ℝ) := by ring
    _ = 2 * (q : ℝ) ^ (1 / 16 : ℝ) := by rw [div_self hqne, mul_one]

/-- All positive sources at most `X` that hit `z` at some shortcut clock. -/
noncomputable def allClockSources (X z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun q => ∃ s, shortcutStep^[s] q = z)

theorem mem_allClockSources {X z q : ℕ} :
    q ∈ allClockSources X z ↔ (1 ≤ q ∧ q ≤ X) ∧ ∃ s, shortcutStep^[s] q = z := by
  classical
  simp only [allClockSources, Finset.mem_filter, Finset.mem_Icc]

/-- **Dichotomy.** If no positive start `y ≤ 2 X^(1/16)` reaches `z`, every
source `q ≤ X` of the high target `z ≥ X/2` hits it early, is at most
`X^(3/4)`, or is one of the exceptional sources. -/
theorem allClockSources_subset {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z)
    (hno : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 16 : ℝ) →
      ∀ s, shortcutStep^[s] y ≠ z) :
    allClockSources X z ⊆
      BinaryShortcutAncestors.ancestorBall z ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊ ∪
        (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ∪ badSources X) := by
  classical
  intro q hq
  obtain ⟨⟨hqone, hqX⟩, s, hhit⟩ := mem_allClockSources.mp hq
  by_cases hearly : s ≤ ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊
  · exact Finset.mem_union_left _
      (BinaryShortcutAncestors.mem_ancestorBall.mpr ⟨hqone, s, hearly, hhit⟩)
  apply Finset.mem_union_right
  by_cases hsmall : (q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ)
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hqone, Nat.le_floor hsmall⟩)
  apply Finset.mem_union_right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hqone, hqX⟩, ?_⟩
  intro hgood
  have hslo : (3 / 4 : ℝ) * Real.logb 2 X ≤ (s : ℝ) :=
    (Nat.lt_of_floor_lt (by omega : ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊ < s)).le
  by_cases hhor : (s : ℝ) ≤ Real.logb 2 q / kappa
  · have hh := good_large_source_lt_half_full_horizon hX hqX (lt_of_not_ge hsmall) hgood
      hslo hhor
    rw [hhit] at hh
    exact (not_lt_of_ge hz) hh
  · have hquot : 0 ≤ Real.logb 2 (q : ℝ) / kappa :=
      div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hqone)) kappa_pos.le
    have hs₁ : ⌊Real.logb 2 (q : ℝ) / kappa⌋₊ ≤ s := by
      have hreal : ((⌊Real.logb 2 (q : ℝ) / kappa⌋₊ : ℕ) : ℝ) ≤ (s : ℝ) :=
        (Nat.floor_le hquot).trans (not_le.mp hhor).le
      exact_mod_cast hreal
    have hy := good_source_small_at_horizon hqone hgood
    have hqXr : (q : ℝ) ≤ X := by exact_mod_cast hqX
    have hmono := Real.rpow_le_rpow (Nat.cast_nonneg q) hqXr (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have hyX : (shortcutStep^[⌊Real.logb 2 (q : ℝ) / kappa⌋₊] q : ℝ) ≤
        2 * (X : ℝ) ^ (1 / 16 : ℝ) := by linarith only [hy, hmono]
    exact hno _ (shortcutIterate_pos' hqone _) hyX (s - ⌊Real.logb 2 (q : ℝ) / kappa⌋₊)
      (by rw [← iterate_add_apply, Nat.sub_add_cancel hs₁, hhit])

/-- **All-clock count.** With the exceptional-set bound as an explicit
hypothesis, a high target without a tiny visitor has at most
`3 X^(3/4) + C X^(1-D)` sources at most `X`, at all clocks together. -/
theorem allClock_count_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z)
    (hno : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 16 : ℝ) →
      ∀ s, shortcutStep^[s] y ≠ z) :
    ((allClockSources X z).card : ℝ) ≤
      3 * (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D) := by
  classical
  have hXone : 1 ≤ X := by omega
  have h1 := Finset.card_le_card (allClockSources_subset hX hz hno)
  have h2 := Finset.card_union_le
    (BinaryShortcutAncestors.ancestorBall z ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊)
    (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ∪ badSources X)
  have h3 := Finset.card_union_le (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊) (badSources X)
  have h4 : (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊).card = ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by
    simp
  have hE : (BinaryShortcutAncestors.ancestorBall z ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊).card ≤
      2 ^ (⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊ + 1) :=
    (BinaryShortcutAncestors.ancestorBall_card_le z _).trans (Nat.sub_le _ _)
  have hEr := ThreeLogBudgets.early_card_le _ hXone hE
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) (3 / 4 : ℝ))
  have hb := hbad X hXone
  have hnat : (allClockSources X z).card ≤
      (BinaryShortcutAncestors.ancestorBall z ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊).card +
        (⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ + (badSources X).card) := by omega
  have hreal : ((allClockSources X z).card : ℝ) ≤
      ((BinaryShortcutAncestors.ancestorBall z ⌊(3 / 4 : ℝ) * Real.logb 2 X⌋₊).card : ℝ) +
        ((⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) + ((badSources X).card : ℝ)) := by
    exact_mod_cast hnat
  linarith only [hreal, hEr, hf, hb]

/-- The same bound as one power of `X`. -/
theorem allClock_power_bound {C D : ℝ} (hC : 0 ≤ C)
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z)
    (hno : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 16 : ℝ) →
      ∀ s, shortcutStep^[s] y ≠ z) :
    ((allClockSources X z).card : ℝ) ≤ (C + 3) * (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
  ThreeLogBudgets.count_le_final_power (by omega) hC (allClock_count_bound hbad hX hz hno)

/-- **Many sources force a tiny visitor.** Under the exceptional-set bound, a
high target with more than `3 X^(3/4) + C X^(1-D)` sources at most `X` is
reached by a positive start at most `2 X^(1/16)`. -/
theorem exists_tiny_visitor_of_many_sources {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 33 ≤ X) (hz : (X : ℝ) / 2 ≤ z)
    (hmany : 3 * (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D) <
      ((allClockSources X z).card : ℝ)) :
    ∃ y : ℕ, 0 < y ∧ (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 16 : ℝ) ∧ ∃ s, shortcutStep^[s] y = z := by
  by_contra hcon
  have hno : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 16 : ℝ) →
      ∀ s, shortcutStep^[s] y ≠ z := by
    intro y hy hle s hs
    exact hcon ⟨y, hy, hle, s, hs⟩
  exact (not_lt_of_ge (allClock_count_bound hbad hX hz hno)) hmany

/-- The uniform conditional statement with the named outside input. -/
theorem exists_uniform_allClock_sparsity (hinput : QuantitativeUpperInput) :
    ∃ A epsilon : ℝ, 0 < A ∧ 0 < epsilon ∧ epsilon ≤ 1 / 4 ∧
      ∀ X : ℕ, 2 ^ 33 ≤ X → ∀ z : ℕ, (X : ℝ) / 2 ≤ z →
        (∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 16 : ℝ) →
          ∀ s, shortcutStep^[s] y ≠ z) →
        ((allClockSources X z).card : ℝ) ≤ A * (X : ℝ) ^ (1 - epsilon) := by
  obtain ⟨C, D, hC, hD, _hD1, hbad⟩ := hinput
  refine ⟨C + 3, min (1 / 4 : ℝ) D, by linarith, ThreeLogBudgets.eta_pos hD,
    min_le_left _ _, ?_⟩
  intro X hX z hz hno
  exact allClock_power_bound hC.le hbad hX hz hno

end AllClockAncestors
end CollatzConjecture
