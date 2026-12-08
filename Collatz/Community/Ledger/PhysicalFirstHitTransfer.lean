import Mathlib
import Collatz.Community.Ledger.InitialSiblingDepth

/-! Actual physical first-hit word control in a critical logarithmic band.
All analytic dependence is retained in InselmannHeightBand.QuantitativeUpperInput,
a proposition describing the cited external theorem, not an axiom or an asserted proof. -/


/-!
# Actual source counts in a logarithmic shortcut-time band

The quantitative height approximation of Inselmann, Theorem 2.18 with
epsilon = 1/16, is a named explicit input. No analytic existence claim is
introduced as an axiom. All finite counting and band deductions are separate.
-/

namespace CollatzConjecture.InselmannHeightBand

open Function

noncomputable def kappa : ℝ := 1 - Real.log (Real.sqrt 3) / Real.log 2

def Good (q : ℕ) : Prop :=
  ∀ s : ℕ, (s : ℝ) ≤ Real.logb 2 q / kappa →
    (shortcutStep^[s] q : ℝ) ≤ (Real.sqrt 3 / 2) ^ s * (q : ℝ) ^ (17 / 16 : ℝ)

noncomputable def badSources (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun q => ¬Good q)

/-- The external quantitative consequence of Inselmann's theorem used here.
It remains a proposition to supply, not an axiom or an asserted theorem. -/
def QuantitativeUpperInput : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ D ≤ 1 ∧
    ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D)

theorem kappa_bounds : (1 / 8 : ℝ) < kappa ∧ kappa < 1 / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt : Real.log (Real.sqrt 3) = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
  have hsmall := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 4)
    (by norm_num : (3 : ℝ) ^ 4 < 2 ^ 7)
  have hlarge := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 3)
    (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
  rw [Real.log_pow, Real.log_pow] at hsmall hlarge
  norm_num only [Nat.cast_ofNat] at hsmall hlarge
  have hratio_hi : Real.log (Real.sqrt 3) / Real.log 2 < 7 / 8 := by
    apply (div_lt_iff₀ hlog2).mpr
    rw [hsqrt]
    nlinarith
  have hratio_lo : (3 / 4 : ℝ) < Real.log (Real.sqrt 3) / Real.log 2 := by
    apply (lt_div_iff₀ hlog2).mpr
    rw [hsqrt]
    nlinarith
  unfold kappa
  constructor <;> linarith

theorem kappa_pos : 0 < kappa := lt_trans (by norm_num) kappa_bounds.1

theorem log_contraction : Real.log (Real.sqrt 3 / 2) = -kappa * Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Real.log_div (by positivity) (by norm_num)]
  unfold kappa
  field_simp
  ring

/-- A good source above X^(3/4) is strictly below X/2 throughout the whole
published time band. There is no restriction on the intervening orbit. -/
theorem good_large_source_lt_half {X q s : ℕ}
    (hX : 2 ^ 17 ≤ X) (hqX : q ≤ X)
    (hlarge : (X : ℝ) ^ (3 / 4 : ℝ) < q) (hgood : Good q)
    (hslo : Real.logb 2 X ≤ (s : ℝ))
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
    have hh := (mul_le_mul_of_nonneg_right hshi hlog2.le)
    dsimp only [Real.logb] at hh
    field_simp at hh
    nlinarith
  have hlowerclock : Real.log X ≤ (s : ℝ) * Real.log 2 := by
    exact (div_le_iff₀ hlog2).mp hslo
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
  have hcontraction : (s : ℝ) * Real.log (Real.sqrt 3 / 2) ≤ -kappa * Real.log X := by
    rw [log_contraction]
    have hh := mul_le_mul_of_nonneg_left hlowerclock kappa_pos.le
    nlinarith
  have hqlog : Real.log q ≤ Real.log X :=
    Real.log_le_log hqpos (by exact_mod_cast hqX)
  have hlogPupper : Real.log P ≤ ((17 / 16 : ℝ) - kappa) * Real.log X := by
    rw [hlogP]
    nlinarith
  have hXlogbudget : 17 * Real.log 2 ≤ Real.log X := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 17)
      (by exact_mod_cast hX : (2 : ℝ) ^ 17 ≤ X)
    rwa [Real.log_pow] at hh
  have hlogstrict : ((17 / 16 : ℝ) - kappa) * Real.log X < Real.log X - Real.log 2 := by
    have hh := mul_lt_mul_of_pos_right kappa_bounds.1 hlogX
    nlinarith
  have hPlt : P < (X : ℝ) / 2 := by
    apply (Real.log_lt_log_iff hPpos (by positivity)).mp
    rw [Real.log_div hXpos.ne' (by norm_num)]
    exact hlogPupper.trans_lt hlogstrict
  exact hheight.trans_lt hPlt

/-- Actual sources reaching the specified target at some time in the full band.
No first-hit or oddness restriction is needed for this stronger upper bound. -/
noncomputable def bandSources (X z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun q => ∃ s : ℕ,
    Real.logb 2 X ≤ (s : ℝ) ∧ (s : ℝ) ≤ 3 * Real.logb 2 X ∧ shortcutStep^[s] q = z)

theorem bandSources_subset_small_union_bad {X z : ℕ}
    (hX : 2 ^ 17 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    bandSources X z ⊆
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
    have hh := good_large_source_lt_half hX hqX (lt_of_not_ge hsmall) hgood hslo hshi
    rw [hhit] at hh
    exact (not_lt_of_ge hz) hh

/-- The actual source count is controlled by a small-source term and the
explicit quantitative exceptional-set bound. -/
theorem source_count_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 17 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    (bandSources X z).card ≤ (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D) := by
  classical
  have hcard : (bandSources X z).card ≤
      ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ + (badSources X).card := by
    calc
      _ ≤ (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ∪ badSources X).card :=
        Finset.card_le_card (bandSources_subset_small_union_bad hX hz)
      _ ≤ (Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊).card + (badSources X).card :=
        Finset.card_union_le _ _
      _ = _ := by simp
  have hcardR : ((bandSources X z).card : ℝ) ≤
      (⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) + (badSources X).card := by exact_mod_cast hcard
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) (3 / 4 : ℝ))
  have hb := hbad X (by omega)
  linarith

/-- A single positive exponent gives a convenient power-saving form. -/
theorem simplified_source_count_bound {C D : ℝ} (hC : 0 ≤ C)
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 17 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    (bandSources X z).card ≤ (C + 1) * (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) := by
  have hb := source_count_bound hbad hX hz
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hs : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by have := min_le_left (1 / 4 : ℝ) D; linarith)
  have hd : (X : ℝ) ^ (1 - D) ≤ (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) :=
    Real.rpow_le_rpow_of_exponent_le hXone (by have := min_le_right (1 / 4 : ℝ) D; linarith)
  have hcm := mul_le_mul_of_nonneg_left hd hC
  nlinarith

/-- The published analytic input yields a uniform power saving at actual
integer targets, even after taking the union over all clocks in the band. -/
theorem exists_power_bound_of_quantitativeUpperInput (hinput : QuantitativeUpperInput) :
    ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧ eta ≤ 1 / 4 ∧
      ∀ X : ℕ, 2 ^ 17 ≤ X → ∀ z : ℕ, (X : ℝ) / 2 ≤ z →
        (bandSources X z).card ≤ C * (X : ℝ) ^ (1 - eta) := by
  obtain ⟨C, D, hC, hD, _hD1, hbad⟩ := hinput
  refine ⟨C + 1, min (1 / 4 : ℝ) D, by linarith, lt_min (by norm_num) hD,
    min_le_left _ _, ?_⟩
  intro X hX z hz
  exact simplified_source_count_bound hC.le hbad hX hz

#print axioms good_large_source_lt_half
#print axioms source_count_bound
#print axioms simplified_source_count_bound
#print axioms exists_power_bound_of_quantitativeUpperInput

end CollatzConjecture.InselmannHeightBand


namespace CollatzConjecture.FirstHitOddWords

open Function

set_option maxHeartbeats 2000000

/-- A genuine positive-gap odd word, stopped at its first shortcut hit.
The endpoint at `w.sum` is derived from `AffineWord`, rather than assumed. -/
def FirstHitWord (z q : ℕ) (w : List ℕ) : Prop :=
  Odd q ∧ Odd z ∧ (∀ a ∈ w, 0 < a) ∧ AffineWord w q z ∧
    ∀ j < w.sum, shortcutStep^[j] q ≠ z

theorem FirstHitWord.hit {z q : ℕ} {w : List ℕ} (hw : FirstHitWord z q w) :
    shortcutStep^[w.sum] q = z :=
  InitialSiblingMerger.shortcut_of_affineWord hw.2.2.2.1 hw.2.2.1

theorem FirstHitWord.affine_formula {z q : ℕ} {w : List ℕ} (hw : FirstHitWord z q w) :
    2 ^ w.sum * z = 3 ^ w.length * q + wordNumerator w :=
  affineWord_formula hw.2.2.2.1

theorem FirstHitWord.source_formula {z q : ℕ} {w : List ℕ} (hw : FirstHitWord z q w) :
    q = (2 ^ w.sum * z - wordNumerator w) / 3 ^ w.length := by
  rw [hw.affine_formula, Nat.add_sub_cancel_right]
  symm
  exact Nat.mul_div_cancel_left q (by positivity)

theorem source_unique_of_formula {z q q' : ℕ} {w : List ℕ}
    (hq : 2 ^ w.sum * z = 3 ^ w.length * q + wordNumerator w)
    (hq' : 2 ^ w.sum * z = 3 ^ w.length * q' + wordNumerator w) : q = q' := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ) ^ w.length)
  exact Nat.add_right_cancel (hq.symm.trans hq')

theorem FirstHitWord.source_unique {z q q' : ℕ} {w : List ℕ}
    (hq : FirstHitWord z q w) (hq' : FirstHitWord z q' w) : q = q' :=
  source_unique_of_formula hq.affine_formula hq'.affine_formula

theorem positive_affineWord_source_odd {q z : ℕ} {w : List ℕ}
    (hw : AffineWord w q z) (hpos : ∀ a ∈ w, 0 < a) (hz : Odd z) : Odd q := by
  cases hw with
  | nil => exact hz
  | @cons a w q y z hs _ =>
    have ha := hpos a (by simp)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have he : 2 * (2 ^ b * y) = 3 * q + 1 := by
      rw [← hs, pow_succ]
      ring
    rw [Nat.odd_iff]
    omega

private theorem odd_affine_exponent {a q y : ℕ} (hy : Odd y)
    (hs : 2 ^ a * y = 3 * q + 1) : multiplicity 2 (3 * q + 1) = a := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact ⟨y, hs.symm⟩
  · intro hd
    rw [← hs, pow_succ] at hd
    have htwo : 2 ∣ y :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (2 : ℕ) ^ a)).mp hd
    obtain ⟨r, hr⟩ := htwo
    have := Nat.odd_iff.mp hy
    omega

/-- The next exponent and odd state are determined by the current state. -/
theorem odd_affine_step_unique {a b q y y' : ℕ} (hy : Odd y) (hy' : Odd y')
    (hs : 2 ^ a * y = 3 * q + 1) (hs' : 2 ^ b * y' = 3 * q + 1) :
    a = b ∧ y = y' := by
  have hab : a = b := (odd_affine_exponent hy hs).symm.trans
    (odd_affine_exponent hy' hs')
  refine ⟨hab, ?_⟩
  subst b
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ a) (hs.trans hs'.symm)

/-- Positive words between odd endpoints with the same shortcut duration are equal. -/
theorem positive_affineWord_unique_of_sum {q z : ℕ} {u v : List ℕ}
    (hu : AffineWord u q z) (hv : AffineWord v q z)
    (hupos : ∀ a ∈ u, 0 < a) (hvpos : ∀ a ∈ v, 0 < a)
    (hz : Odd z) (hs : u.sum = v.sum) : u = v := by
  induction u generalizing q v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have hb := hvpos b (by simp)
      simp only [List.sum_nil, List.sum_cons] at hs
      omega
  | cons a u ih =>
    cases v with
    | nil =>
      have ha := hupos a (by simp)
      simp only [List.sum_nil, List.sum_cons] at hs
      omega
    | cons b v =>
      cases hu with
      | @cons _ _ _ y _ hstep htail =>
        cases hv with
        | @cons _ _ _ y' _ hstep' htail' =>
          have hupos' : ∀ c ∈ u, 0 < c := fun c hc => hupos c (by simp [hc])
          have hvpos' : ∀ c ∈ v, 0 < c := fun c hc => hvpos c (by simp [hc])
          obtain ⟨hab, hyy⟩ := odd_affine_step_unique
            (positive_affineWord_source_odd htail hupos' hz)
            (positive_affineWord_source_odd htail' hvpos' hz) hstep hstep'
          subst b
          subst y'
          have hsum : u.sum = v.sum := by simpa only [List.sum_cons, Nat.add_left_cancel_iff] using hs
          exact congrArg (List.cons a) (ih htail htail' hupos' hvpos' hsum)

theorem FirstHitWord.sum_unique {z q : ℕ} {u v : List ℕ}
    (hu : FirstHitWord z q u) (hv : FirstHitWord z q v) : u.sum = v.sum := by
  rcases lt_trichotomy u.sum v.sum with h | h | h
  · exact False.elim (hv.2.2.2.2 _ h hu.hit)
  · exact h
  · exact False.elim (hu.2.2.2.2 _ h hv.hit)

/-- First-hit stopping removes every possible cycle padding of a word. -/
theorem FirstHitWord.word_unique {z q : ℕ} {u v : List ℕ}
    (hu : FirstHitWord z q u) (hv : FirstHitWord z q v) : u = v :=
  positive_affineWord_unique_of_sum hu.2.2.2.1 hv.2.2.2.1 hu.2.2.1 hv.2.2.1
    hu.2.1 (hu.sum_unique hv)

theorem firstHitWord_nil_iff {z q : ℕ} : FirstHitWord z q [] ↔ Odd q ∧ z = q := by
  constructor
  · intro h
    exact ⟨h.1, by simpa using h.hit.symm⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨hq, hq, by simp, .nil _, by simp⟩

private theorem shortcut_double (y : ℕ) : shortcutStep (2 * y) = y := by
  rw [shortcutStep, ite_eq_left (even_two_mul y)]
  omega

private theorem shortcut_halving_prefix (r b y : ℕ) :
    shortcutStep^[r] (2 ^ (r + b) * y) = 2 ^ b * y := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply, show r + 1 + b = (r + b) + 1 by omega, pow_succ,
      show 2 ^ (r + b) * 2 * y = 2 * (2 ^ (r + b) * y) by ring,
      shortcut_double, ih]

private theorem shortcut_affine_prefix {a q y j : ℕ}
    (hq : Odd q) (ha : 0 < a) (hs : 2 ^ a * y = 3 * q + 1)
    (hj : 0 < j) (hja : j ≤ a) :
    shortcutStep^[j] q = 2 ^ (a - j) * y := by
  have hpair : 3 * q + 1 = 2 * (2 ^ (a - 1) * y) := by
    have hp : (2 : ℕ) ^ a = 2 * 2 ^ (a - 1) := by
      calc
        _ = 2 ^ ((a - 1) + 1) := congrArg (fun t : ℕ => 2 ^ t) (by omega)
        _ = _ := by rw [pow_succ]; ring
    rw [← hs, hp]
    ring
  have hfirst : shortcutStep q = 2 ^ (a - 1) * y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hq), hpair]
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [iterate_succ_apply, hfirst,
    show a - 1 = r + (a - (r + 1)) by omega, shortcut_halving_prefix]

/-- Every actual shortcut segment between odd states has its exact positive
odd-step word, including its full shortcut clock. -/
theorem exists_affineWord_of_odd_shortcut_iterate {q z k : ℕ}
    (hq : Odd q) (hz : Odd z) (hk : shortcutStep^[k] q = z) :
    ∃ w : List ℕ, AffineWord w q z ∧ (∀ a ∈ w, 0 < a) ∧ w.sum = k := by
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    by_cases hkzero : k = 0
    · subst k
      have hqz : q = z := by simpa using hk
      subst q
      exact ⟨[], .nil _, by simp, by simp⟩
    · have hkpos : 0 < k := by omega
      obtain ⟨a, y, hy, hs⟩ := Nat.exists_eq_two_pow_mul_odd
        (by omega : 3 * q + 1 ≠ 0)
      have ha : 0 < a := by
        by_contra! hazero
        have ha0 : a = 0 := by omega
        rw [ha0, pow_zero, one_mul] at hs
        have hqodd := Nat.odd_iff.mp hq
        have hyodd := Nat.odd_iff.mp hy
        omega
      have hak : a ≤ k := by
        by_contra! hka
        have hp := shortcut_affine_prefix hq ha hs.symm hkpos hka.le
        rw [hk] at hp
        have hzpair : z = 2 * (2 ^ (a - k - 1) * y) := by
          have hp2 : (2 : ℕ) ^ (a - k) = 2 * 2 ^ (a - k - 1) := by
            calc
              _ = 2 ^ ((a - k - 1) + 1) := congrArg (fun t : ℕ => 2 ^ t) (by omega)
              _ = _ := by rw [pow_succ]; ring
          rw [hp, hp2]
          ring
        have hzodd := Nat.odd_iff.mp hz
        omega
      have hnext : shortcutStep^[a] q = y :=
        InitialSiblingMerger.shortcut_of_affine_step ha hs.symm
      have htail : shortcutStep^[k - a] y = z := by
        rw [← hnext, ← iterate_add_apply, Nat.sub_add_cancel hak]
        exact hk
      obtain ⟨w, hw, hpos, hsum⟩ := ih (k - a) (by omega) hy htail
      refine ⟨a :: w, .cons hs.symm hw, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact hpos b hb
      · simp only [List.sum_cons]
        omega

/-- The canonical first-hit word family contains every actual odd first hit. -/
theorem exists_firstHitWord {q z k : ℕ} (hq : Odd q) (hz : Odd z)
    (hk : shortcutStep^[k] q = z) (hfirst : ∀ j < k, shortcutStep^[j] q ≠ z) :
    ∃ w, FirstHitWord z q w ∧ w.sum = k := by
  obtain ⟨w, hw, hpos, hsum⟩ := exists_affineWord_of_odd_shortcut_iterate hq hz hk
  exact ⟨w, ⟨hq, hz, hpos, hw, by simpa only [hsum] using hfirst⟩, hsum⟩

theorem exists_unique_firstHitWord {q z k : ℕ} (hq : Odd q) (hz : Odd z)
    (hk : shortcutStep^[k] q = z) (hfirst : ∀ j < k, shortcutStep^[j] q ≠ z) :
    ∃! w, FirstHitWord z q w ∧ w.sum = k := by
  obtain ⟨w, hw, hsum⟩ := exists_firstHitWord hq hz hk hfirst
  exact ⟨w, ⟨hw, hsum⟩, fun v hv => hv.1.word_unique hw⟩

/-- The whole actual word family, with an arbitrary depth/cost selector. -/
def wordFamily (z X : ℕ) (B : ℕ → ℕ → Prop) : Set (ℕ × List ℕ) :=
  {p | p.1 ∈ Set.Icc 1 X ∧ FirstHitWord z p.1 p.2 ∧ B p.2.length p.2.sum}

theorem firstHit_source_injOn (z : ℕ) :
    Set.InjOn (Prod.fst : ℕ × List ℕ → ℕ) {p | FirstHitWord z p.1 p.2} := by
  rintro ⟨q, u⟩ hu ⟨q', v⟩ hv he
  dsimp only [Prod.fst] at he
  subst q'
  exact Prod.ext rfl (hu.word_unique hv)

theorem wordFamily_source_injOn (z X : ℕ) (B : ℕ → ℕ → Prop) :
    Set.InjOn (Prod.fst : ℕ × List ℕ → ℕ) (wordFamily z X B) :=
  (firstHit_source_injOn z).mono (fun _ hp => hp.2.1)

/-- No finite-family assumption or finite cost bound is needed. -/
theorem wordFamily_finite (z X : ℕ) (B : ℕ → ℕ → Prop) : (wordFamily z X B).Finite :=
  Set.Finite.of_injOn (fun _ hp => hp.1) (wordFamily_source_injOn z X B)
    (Set.finite_Icc 1 X)

/-- The physical first-hit source set, specified without mentioning words. -/
def firstHitSources (z X : ℕ) (C : ℕ → Prop) : Set ℕ :=
  {q | q ∈ Set.Icc 1 X ∧ Odd q ∧ Odd z ∧ ∃ s, C s ∧
    shortcutStep^[s] q = z ∧ ∀ j < s, shortcutStep^[j] q ≠ z}

theorem firstHitSources_finite (z X : ℕ) (C : ℕ → Prop) :
    (firstHitSources z X C).Finite :=
  (Set.finite_Icc 1 X).subset (fun _ hq => hq.1)

/-- The cost-selected canonical family is exhaustive for actual first hits. -/
theorem wordFamily_source_image (z X : ℕ) (C : ℕ → Prop) :
    Prod.fst '' wordFamily z X (fun _ s => C s) = firstHitSources z X C := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1, hp.2.1.1, hp.2.1.2.1, p.2.sum, hp.2.2,
      hp.2.1.hit, hp.2.1.2.2.2.2⟩
  · rintro ⟨hbound, hq, hz, s, hC, hs, hfirst⟩
    obtain ⟨w, hw, hsum⟩ := exists_firstHitWord hq hz hs hfirst
    exact ⟨(q, w), ⟨hbound, hw, by simpa only [hsum] using hC⟩, rfl⟩

theorem wordFamily_ncard_eq_firstHitSources (z X : ℕ) (C : ℕ → Prop) :
    (wordFamily z X (fun _ s => C s)).ncard = (firstHitSources z X C).ncard := by
  calc
    _ = (Prod.fst '' wordFamily z X (fun _ s => C s)).ncard :=
      (wordFamily_source_injOn z X (fun _ s => C s)).ncard_image.symm
    _ = _ := by rw [wordFamily_source_image]

/-- Any physical source estimate bounds the entire aggregate word count. -/
theorem wordFamily_ncard_le_of_source_subset {z X : ℕ} {B : ℕ → ℕ → Prop}
    {S : Set ℕ} (hS : S.Finite) (hsource : ∀ p ∈ wordFamily z X B, p.1 ∈ S) :
    (wordFamily z X B).ncard ≤ S.ncard :=
  Set.ncard_le_ncard_of_injOn Prod.fst hsource (wordFamily_source_injOn z X B) hS

theorem finite_family_card_le {z : ℕ} {W : Finset (ℕ × List ℕ)} {S : Finset ℕ}
    (hactual : ∀ p ∈ W, FirstHitWord z p.1 p.2) (hsource : ∀ p ∈ W, p.1 ∈ S) :
    W.card ≤ S.card := by
  have hh := Set.ncard_le_ncard_of_injOn (s := (W : Set (ℕ × List ℕ)))
    (t := (S : Set ℕ)) Prod.fst hsource
    ((firstHit_source_injOn z).mono (fun p hp => hactual p hp)) S.finite_toSet
  simpa using hh

#print axioms FirstHitWord.word_unique
#print axioms wordFamily_finite
#print axioms wordFamily_ncard_le_of_source_subset
#print axioms exists_unique_firstHitWord

end CollatzConjecture.FirstHitOddWords


namespace CollatzConjecture.PhysicalTransferSummability

open Filter
open scoped BigOperators Topology

/-- The critical strip controls the affine kernel coefficient, not its reciprocal. -/
theorem critical_kernel_le_three {h s : ℕ}
    (hband : |(h : ℝ) - (Real.log 2 / Real.log 3) * (s : ℝ)| ≤ 1) :
    (3 : ℝ) ^ h / (2 : ℝ) ^ s ≤ 3 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp hband).2 hl3.le
  have he : ((Real.log 2 / Real.log 3) * (s : ℝ)) * Real.log 3 =
      (s : ℝ) * Real.log 2 := by field_simp
  have hlin : (h : ℝ) * Real.log 3 - (s : ℝ) * Real.log 2 ≤ Real.log 3 := by
    nlinarith only [hh, he]
  apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < 3 ^ h / 2 ^ s)
    (by norm_num : (0 : ℝ) < 3)).mp
  simpa only [Real.log_div (by positivity : (3 : ℝ) ^ h ≠ 0)
    (by positivity : (2 : ℝ) ^ s ≠ 0), Real.log_pow] using hlin

/-- Uniformly critical finite words have total kernel weight at most three per word. -/
theorem finite_critical_kernel_sum_le {ι : Type*} (W : Finset ι)
    (depth cost : ι → ℕ)
    (hband : ∀ w ∈ W, |(depth w : ℝ) -
      (Real.log 2 / Real.log 3) * (cost w : ℝ)| ≤ 1) :
    (∑ w ∈ W, (3 : ℝ) ^ depth w / (2 : ℝ) ^ cost w) ≤ 3 * (W.card : ℝ) := by
  calc
    _ ≤ ∑ _w ∈ W, (3 : ℝ) := Finset.sum_le_sum
      (fun w hw => critical_kernel_le_three (hband w hw))
    _ = _ := by simp; ring

/-- Normalize a power saving at a dyadic source cutoff. -/
theorem dyadic_normalized_le {N : ℕ → ℕ → ℝ} {z : ℕ → ℕ}
    {A eta : ℝ} {K : ℕ}
    (hcount : N (2 ^ K) (z K) ≤ A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :
    N (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ) ≤
      A * ((2 : ℝ) ^ (-eta)) ^ K := by
  have hx : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  have hp : (((2 ^ K : ℕ) : ℝ) ^ (1 - eta)) =
      ((2 ^ K : ℕ) : ℝ) * (((2 ^ K : ℕ) : ℝ) ^ (-eta)) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  have hn : N (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ) ≤
      A * (((2 ^ K : ℕ) : ℝ) ^ (-eta)) := by
    apply (div_le_iff₀ hx).mpr
    simpa only [hp, mul_assoc, mul_left_comm, mul_comm] using hcount
  have he : (((2 ^ K : ℕ) : ℝ) ^ (-eta)) = ((2 : ℝ) ^ (-eta)) ^ K := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simpa only [he] using hn

/-- Any target sequence is allowed; a shell restriction belongs in the supplied
actual count theorem. Finitely many small cutoffs do not affect summability. -/
theorem dyadic_summable {N : ℕ → ℕ → ℝ} {z : ℕ → ℕ}
    {A eta : ℝ} {K0 : ℕ} (_hA : 0 ≤ A) (heta : 0 < eta)
    (hN : ∀ K, 0 ≤ N (2 ^ K) (z K))
    (hcount : ∀ K, K0 ≤ K →
      N (2 ^ K) (z K) ≤ A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :
    Summable (fun K : ℕ => N (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ)) := by
  let r : ℝ := (2 : ℝ) ^ (-eta)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun K : ℕ => A * r ^ K) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left A
  apply (summable_nat_add_iff K0).mp
  apply Summable.of_nonneg_of_le
    (fun j => div_nonneg (hN (j + K0)) (by positivity))
    (fun j => dyadic_normalized_le (hcount (j + K0) (by omega)))
  exact (summable_nat_add_iff K0).mpr hgeom

/-- The normalized tail has an explicit geometric upper bound. -/
theorem dyadic_tail_le {N : ℕ → ℕ → ℝ} {z : ℕ → ℕ}
    {A eta : ℝ} {K0 K : ℕ} (hA : 0 ≤ A) (heta : 0 < eta)
    (hN : ∀ j, 0 ≤ N (2 ^ j) (z j))
    (hcount : ∀ j, K0 ≤ j →
      N (2 ^ j) (z j) ≤ A * (((2 ^ j : ℕ) : ℝ) ^ (1 - eta)))
    (hK : K0 ≤ K) :
    (∑' j : ℕ, N (2 ^ (j + K)) (z (j + K)) / ((2 ^ (j + K) : ℕ) : ℝ)) ≤
      A * ((2 : ℝ) ^ (-eta)) ^ K / (1 - (2 : ℝ) ^ (-eta)) := by
  let r : ℝ := (2 : ℝ) ^ (-eta)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hf := dyadic_summable hA heta hN hcount
  have hg : Summable (fun j : ℕ => A * r ^ (j + K)) :=
    (summable_nat_add_iff K).mpr
      ((summable_geometric_of_lt_one hr0 hr1).mul_left A)
  calc
    _ ≤ ∑' j : ℕ, A * r ^ (j + K) :=
      Summable.tsum_le_tsum
        (fun j => dyadic_normalized_le (hcount (j + K) (by omega)))
        ((summable_nat_add_iff K).mpr hf) hg
    _ = ∑' j : ℕ, (A * r ^ K) * r ^ j := by
      apply tsum_congr
      intro j
      rw [pow_add]
      ring
    _ = (A * r ^ K) * (∑' j : ℕ, r ^ j) := tsum_mul_left
    _ = _ := by rw [tsum_geometric_of_lt_one hr0 hr1]; rfl

/-- Summability is proved as well as the convergence of the genuine series tails. -/
theorem dyadic_summable_and_tails {N : ℕ → ℕ → ℝ} {z : ℕ → ℕ}
    {A eta : ℝ} {K0 : ℕ} (hA : 0 ≤ A) (heta : 0 < eta)
    (hN : ∀ K, 0 ≤ N (2 ^ K) (z K))
    (hcount : ∀ K, K0 ≤ K →
      N (2 ^ K) (z K) ≤ A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :
    Summable (fun K : ℕ => N (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ)) ∧
    Tendsto (fun K : ℕ => ∑' j : ℕ,
      N (2 ^ (j + K)) (z (j + K)) / ((2 ^ (j + K) : ℕ) : ℝ)) atTop (𝓝 0) := by
  exact ⟨dyadic_summable hA heta hN hcount,
    tendsto_sum_nat_add (fun K : ℕ => N (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ))⟩

/-- A nonnegative aggregate bounded by three times the actual count inherits the
same power saving and the same summability, with constant 3A. -/
theorem weighted_dyadic_summable {N W : ℕ → ℕ → ℝ} {z : ℕ → ℕ}
    {A eta : ℝ} {K0 : ℕ} (hA : 0 ≤ A) (heta : 0 < eta)
    (hW : ∀ K, 0 ≤ W (2 ^ K) (z K))
    (hWN : ∀ K, W (2 ^ K) (z K) ≤ 3 * N (2 ^ K) (z K))
    (hcount : ∀ K, K0 ≤ K →
      N (2 ^ K) (z K) ≤ A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :
    Summable (fun K : ℕ => W (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ)) := by
  apply dyadic_summable (A := 3 * A) (by positivity) heta hW
  intro K hK
  calc
    W (2 ^ K) (z K) ≤ 3 * N (2 ^ K) (z K) := hWN K
    _ ≤ 3 * (A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :=
      mul_le_mul_of_nonneg_left (hcount K hK) (by norm_num)
    _ = _ := by ring

/-- Pointwise weighted normalization keeps its explicit geometric constant. -/
theorem weighted_dyadic_normalized_le {N W : ℕ → ℕ → ℝ} {z : ℕ → ℕ}
    {A eta : ℝ} {K : ℕ}
    (hWN : W (2 ^ K) (z K) ≤ 3 * N (2 ^ K) (z K))
    (hcount : N (2 ^ K) (z K) ≤ A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :
    W (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ) ≤
      (3 * A) * ((2 : ℝ) ^ (-eta)) ^ K := by
  apply dyadic_normalized_le (A := 3 * A)
  calc
    W (2 ^ K) (z K) ≤ 3 * N (2 ^ K) (z K) := hWN
    _ ≤ 3 * (A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta))) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    _ = _ := by ring

#print axioms critical_kernel_le_three
#print axioms finite_critical_kernel_sum_le
#print axioms dyadic_normalized_le
#print axioms dyadic_summable
#print axioms dyadic_tail_le
#print axioms dyadic_summable_and_tails
#print axioms weighted_dyadic_summable
#print axioms weighted_dyadic_normalized_le

end CollatzConjecture.PhysicalTransferSummability



/-! Physical critical-band consequences. The analytic hypothesis is supplied
only in the final consumer; these arithmetic and occupation bounds are unconditional. -/

namespace CollatzConjecture.PhysicalWordTransfer

open scoped BigOperators

theorem critical_modulus_exceeds_height {X : ℝ} {s h : ℕ}
    (hX : 3 < X)
    (hs : 2 * Real.logb 2 X ≤ (s : ℝ))
    (hh : (Real.log 2 / Real.log 3) * (s : ℝ) - 1 ≤ (h : ℝ)) :
    X < (3 : ℝ) ^ h := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hXp : 0 < X := by linarith
  have hlogS : 2 * Real.log X ≤ (s : ℝ) * Real.log 2 := by
    rw [Real.logb] at hs
    have := (div_le_iff₀ hlog2).mp (show 2 * Real.log X / Real.log 2 ≤ (s : ℝ) by
      simpa [mul_div_assoc] using hs)
    linarith
  have hlogH : (s : ℝ) * Real.log 2 ≤ ((h : ℝ) + 1) * Real.log 3 := by
    have := mul_le_mul_of_nonneg_right hh hlog3.le
    field_simp at this
    nlinarith
  have hpow : X ^ 2 ≤ (3 : ℝ) ^ (h + 1) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
    norm_num only [Nat.cast_ofNat]
    linarith
  rw [show (3 : ℝ) ^ (h + 1) = (3 : ℝ) ^ h * 3 by rw [pow_succ]] at hpow
  nlinarith

noncomputable def positiveOccupationExcess {ι : Type*} [DecidableEq ι]
    (U F : Finset ι) (baseline : ι → ℝ) : ℝ :=
  ∑ i ∈ U, max 0 ((if i ∈ F then (1 : ℝ) else 0) - baseline i)

/-- All positive occupation errors are charged together to occupied cells.
This is an upper-error statement; it makes no assertion about absolute error. -/
theorem positiveOccupationExcess_le_card {ι : Type*} [DecidableEq ι]
    (U F : Finset ι) (baseline : ι → ℝ)
    (hb : ∀ i ∈ U, 0 ≤ baseline i) :
    positiveOccupationExcess U F baseline ≤ (F.card : ℝ) := by
  classical
  calc
    positiveOccupationExcess U F baseline ≤
        ∑ i ∈ U, if i ∈ F then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hmem
      · exact max_le (by norm_num) (by linarith [hb i hi])
      · exact max_le le_rfl (by linarith [hb i hi])
    _ = ((U.filter (fun i => i ∈ F)).card : ℝ) := by
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter]
    _ ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (show U.filter (fun i => i ∈ F) ⊆ F by
        intro i hi
        exact (Finset.mem_filter.mp hi).2)

/-- The usual nonnegative lattice baseline is allowed even above one
complete ternary period; every positive rounding contribution is retained. -/
theorem ternary_lattice_positive_excess_le_card
    (U F : Finset (ℕ × List ℕ)) (X : ℝ) (hX : 0 ≤ X) :
    positiveOccupationExcess U F (fun p => X / (3 : ℝ) ^ p.2.length) ≤
      (F.card : ℝ) := by
  apply positiveOccupationExcess_le_card
  intro p _
  positivity

#print axioms critical_modulus_exceeds_height
#print axioms positiveOccupationExcess_le_card
#print axioms ternary_lattice_positive_excess_le_card

end CollatzConjecture.PhysicalWordTransfer

namespace CollatzConjecture.PhysicalWordTransfer

open Function Filter
open scoped BigOperators Topology

def costBand (X : ℕ) (_depth s : ℕ) : Prop :=
  Real.logb 2 X ≤ (s : ℝ) ∧ (s : ℝ) ≤ 3 * Real.logb 2 X

/-- The ENTIRE first-hit word family, finite by its actual source injection. -/
noncomputable def physicalWords (X z : ℕ) : Finset (ℕ × List ℕ) :=
  (FirstHitOddWords.wordFamily_finite z X (costBand X)).toFinset

theorem mem_physicalWords {X z q : ℕ} {w : List ℕ} :
    (q,w) ∈ physicalWords X z ↔
      q ∈ Set.Icc 1 X ∧ FirstHitOddWords.FirstHitWord z q w ∧ costBand X w.length w.sum := by
  simp [physicalWords, FirstHitOddWords.wordFamily]

noncomputable def wordCount (X z : ℕ) : ℝ := (physicalWords X z).card

/-- Source projection is a bijection with the actual odd first-hit sources
in the whole band, including every exceptional word rather than selecting a sample. -/
theorem mem_source_image_iff {X z q : ℕ} (hz : Odd z) :
    q ∈ (physicalWords X z).image Prod.fst ↔
      1 ≤ q ∧ q ≤ X ∧ Odd q ∧ ∃ s : ℕ,
        costBand X 0 s ∧ shortcutStep^[s] q = z ∧
          ∀ j < s, shortcutStep^[j] q ≠ z := by
  classical
  constructor
  · intro hq
    obtain ⟨⟨q',w⟩, hp, he⟩ := Finset.mem_image.mp hq
    dsimp only [Prod.fst] at he
    subst q'
    obtain ⟨hq, hw, hs⟩ := mem_physicalWords.mp hp
    exact ⟨hq.1, hq.2, hw.1, w.sum, hs, hw.hit, hw.2.2.2.2⟩
  · rintro ⟨hqone,hqX,hq,s,hs,hhit,hfirst⟩
    obtain ⟨w,hw,hwcost⟩ := FirstHitOddWords.exists_firstHitWord hq hz hhit hfirst
    apply Finset.mem_image.mpr
    refine ⟨(q,w),mem_physicalWords.mpr ⟨⟨hqone,hqX⟩,hw,?_⟩,rfl⟩
    simpa only [hwcost, costBand] using hs

theorem wordCount_eq_source_image_card (X z : ℕ) :
    wordCount X z = ((physicalWords X z).image Prod.fst).card := by
  classical
  unfold wordCount
  congr 1
  symm
  apply Finset.card_image_of_injOn
  intro p hp p' hp' he
  exact FirstHitOddWords.firstHit_source_injOn z
    (mem_physicalWords.mp hp).2.1 (mem_physicalWords.mp hp').2.1 he

theorem card_physicalWords_le_bandSources (X z : ℕ) :
    (physicalWords X z).card ≤ (InselmannHeightBand.bandSources X z).card := by
  classical
  apply FirstHitOddWords.finite_family_card_le
  · intro p hp
    exact (mem_physicalWords.mp hp).2.1
  · intro p hp
    obtain ⟨hq, hw, hband⟩ := mem_physicalWords.mp hp
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr hq, p.2.sum, hband.1, hband.2, hw.hit⟩

theorem wordCount_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (InselmannHeightBand.badSources X).card ≤
      C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 17 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    wordCount X z ≤ (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D) := by
  exact (Nat.cast_le.mpr (card_physicalWords_le_bandSources X z)).trans
    (InselmannHeightBand.source_count_bound hbad hX hz)

theorem wordCount_simplified_bound {C D : ℝ} (hC : 0 ≤ C)
    (hbad : ∀ X : ℕ, 1 ≤ X → (InselmannHeightBand.badSources X).card ≤
      C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 17 ≤ X) (hz : (X : ℝ) / 2 ≤ z) :
    wordCount X z ≤ (C + 1) * (X : ℝ) ^ (1 - min (1 / 4 : ℝ) D) := by
  exact (Nat.cast_le.mpr (card_physicalWords_le_bandSources X z)).trans
    (InselmannHeightBand.simplified_source_count_bound hC hbad hX hz)

def criticalStrip (w : List ℕ) : Prop :=
  |(w.length : ℝ) - (Real.log 2 / Real.log 3) * (w.sum : ℝ)| ≤ 1

/-- This subfamily lies beyond a complete ternary period of the source interval. -/
noncomputable def supercriticalWords (X z : ℕ) : Finset (ℕ × List ℕ) := by
  classical
  exact (physicalWords X z).filter (fun p =>
    2 * Real.logb 2 X ≤ (p.2.sum : ℝ) ∧ criticalStrip p.2)

theorem supercritical_modulus {X z : ℕ} {p : ℕ × List ℕ}
    (hX : 3 < X) (hp : p ∈ supercriticalWords X z) :
    (X : ℝ) < (3 : ℝ) ^ p.2.length := by
  classical
  obtain ⟨_, hs, hh⟩ := Finset.mem_filter.mp hp
  apply critical_modulus_exceeds_height (by exact_mod_cast hX) hs
  have h := (abs_le.mp hh).1
  linarith

noncomputable def criticalKernelWeight (X z : ℕ) : ℝ :=
  ∑ p ∈ supercriticalWords X z, (3 : ℝ) ^ p.2.length / (2 : ℝ) ^ p.2.sum

theorem criticalKernelWeight_nonneg (X z : ℕ) : 0 ≤ criticalKernelWeight X z := by
  apply Finset.sum_nonneg
  intro p _
  positivity

theorem criticalKernelWeight_le_three_count (X z : ℕ) :
    criticalKernelWeight X z ≤ 3 * wordCount X z := by
  classical
  calc
    criticalKernelWeight X z ≤ 3 * ((supercriticalWords X z).card : ℝ) := by
      apply PhysicalTransferSummability.finite_critical_kernel_sum_le
      intro p hp
      exact (Finset.mem_filter.mp hp).2.2
    _ ≤ 3 * wordCount X z := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change ((supercriticalWords X z).card : ℝ) ≤ ((physicalWords X z).card : ℝ)
      have hc : (supercriticalWords X z).card ≤ (physicalWords X z).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast hc

/-- Positive discrepancies over any finite candidate universe are bounded
without summing one rounding error for every unoccupied candidate. -/
theorem actual_positive_excess_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (InselmannHeightBand.badSources X).card ≤
      C * (X : ℝ) ^ (1 - D))
    {X z : ℕ} (hX : 2 ^ 17 ≤ X) (hz : (X : ℝ) / 2 ≤ z)
    (U : Finset (ℕ × List ℕ)) (baseline : (ℕ × List ℕ) → ℝ)
    (hb : ∀ p ∈ U, 0 ≤ baseline p) :
    positiveOccupationExcess U (physicalWords X z) baseline ≤
      (X : ℝ) ^ (3 / 4 : ℝ) + C * (X : ℝ) ^ (1 - D) :=
  (positiveOccupationExcess_le_card U (physicalWords X z) baseline hb).trans
    (wordCount_bound hbad hX hz)

/-- All analytic dependence is explicit here. The result concerns actual
integer paths and the entire cost union, not a Haar expectation. -/
theorem exists_uniform_word_power_bound
    (hinput : InselmannHeightBand.QuantitativeUpperInput) :
    ∃ A eta : ℝ, 0 < A ∧ 0 < eta ∧ eta ≤ 1 / 4 ∧
      ∀ X : ℕ, 2 ^ 17 ≤ X → ∀ z : ℕ, (X : ℝ) / 2 ≤ z →
        wordCount X z ≤ A * (X : ℝ) ^ (1 - eta) := by
  obtain ⟨A, eta, hA, heta, heta1, hcount⟩ :=
    InselmannHeightBand.exists_power_bound_of_quantitativeUpperInput hinput
  refine ⟨A, eta, hA, heta, heta1, ?_⟩
  intro X hX z hz
  exact (Nat.cast_le.mpr (card_physicalWords_le_bandSources X z)).trans (hcount X hX z hz)

/-- A single pair A,eta works for every sequence of physical high targets.
This is the requested summable dyadic control. -/
theorem exists_uniform_summable_transfer
    (hinput : InselmannHeightBand.QuantitativeUpperInput) :
    ∃ A eta : ℝ, 0 < A ∧ 0 < eta ∧ eta ≤ 1 / 4 ∧
      ∀ z : ℕ → ℕ, (∀ K, ((2 ^ K : ℕ) : ℝ) / 2 ≤ z K) →
        (∀ K, 17 ≤ K → wordCount (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ) ≤
          A * ((2 : ℝ) ^ (-eta)) ^ K) ∧
        Summable (fun K : ℕ => wordCount (2 ^ K) (z K) / ((2 ^ K : ℕ) : ℝ)) ∧
        Summable (fun K : ℕ => criticalKernelWeight (2 ^ K) (z K) /
          ((2 ^ K : ℕ) : ℝ)) := by
  obtain ⟨A, eta, hA, heta, heta1, hcount⟩ := exists_uniform_word_power_bound hinput
  refine ⟨A, eta, hA, heta, heta1, ?_⟩
  intro z hz
  have hc : ∀ K, 17 ≤ K → wordCount (2 ^ K) (z K) ≤
      A * (((2 ^ K : ℕ) : ℝ) ^ (1 - eta)) := by
    intro K hK
    exact hcount _ (Nat.pow_le_pow_right (by norm_num) hK) _ (hz K)
  refine ⟨fun K hK => PhysicalTransferSummability.dyadic_normalized_le (hc K hK), ?_, ?_⟩
  · exact PhysicalTransferSummability.dyadic_summable hA.le heta
      (fun K => Nat.cast_nonneg _) hc
  · exact PhysicalTransferSummability.weighted_dyadic_summable hA.le heta
      (fun K => criticalKernelWeight_nonneg _ _)
      (fun K => criticalKernelWeight_le_three_count _ _) hc

#print axioms wordCount_bound
#print axioms mem_source_image_iff
#print axioms wordCount_eq_source_image_card
#print axioms supercritical_modulus
#print axioms criticalKernelWeight_le_three_count
#print axioms actual_positive_excess_bound
#print axioms exists_uniform_word_power_bound
#print axioms exists_uniform_summable_transfer

end CollatzConjecture.PhysicalWordTransfer
