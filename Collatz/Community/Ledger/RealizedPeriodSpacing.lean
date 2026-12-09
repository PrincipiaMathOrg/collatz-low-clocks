import Collatz.Community.Ledger.PeriodicLocusCounting
import Collatz.Community.Ledger.CycleHarmonic
import Collatz.Community.Ledger.PrimitiveCycleReduction
import Mathlib

namespace CollatzConjecture.CycleShapeSparsity

open scoped BigOperators
open BinaryAlphabet

/-- Compare the shape defect directly with its own positive integral phase heights. -/
theorem defect_lt_reciprocal_sum (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 <
      (1 / 3 : ℝ) * ∑ i : Fin w.length, (phaseHeight w i : ℝ)⁻¹ := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  let : Nonempty (Fin w.length) := ⟨⟨0, List.length_pos_iff.mpr hw⟩⟩
  rw [CycleHarmonic.phase_log_identity w hd hi, Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => CycleHarmonic.log_multiplier_lt _ (phaseHeight_pos w hd i))

/-- The integer spacing above a reduced power of three supplies a lower bound
for the unreduced logarithmic defect. -/
theorem multiplicity_le_defect (p q g : ℕ) (hgap : 3 ^ q < 2 ^ p) :
    (g : ℝ) / ((3 : ℝ) ^ q + 1) ≤
      (g * p : ℕ) * Real.log 2 - (g * q : ℕ) * Real.log 3 := by
  let B : ℝ := 3 ^ q
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 0 < B + 1 := by linarith
  have hBA : B + 1 ≤ (2 : ℝ) ^ p := by
    dsimp [B]
    exact_mod_cast (show 3 ^ q + 1 ≤ 2 ^ p by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hB hB1)
  rw [Real.log_div hB.ne' hB1.ne'] at hlog
  have hf : B / (B + 1) - 1 = -(1 / (B + 1)) := by field_simp; ring
  rw [hf] at hlog
  have hm := Real.log_le_log hB1 hBA
  have hl : 1 / (B + 1) ≤ Real.log ((2 : ℝ) ^ p) - Real.log B := by linarith
  dsimp only [B] at hl
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast
  calc
    _ = (g : ℝ) * (1 / ((3 : ℝ) ^ q + 1)) := by ring
    _ ≤ g * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg g)
    _ = _ := by ring

/-- For the actual shape one may take g to be the gcd or any common divisor. -/
theorem divisor_le_defect (w : List ℕ) (hd : 0 < cycleDenominator w)
    {g : ℕ} (hs : g ∣ w.sum) (hk : g ∣ w.length) :
    (g : ℝ) / ((3 : ℝ) ^ (w.length / g) + 1) ≤
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hs' : g * (w.sum / g) = w.sum := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hs]
  have hk' : g * (w.length / g) = w.length := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hk]
  have hfull : (3 : ℕ) ^ w.length < 2 ^ w.sum := by
    unfold cycleDenominator at hd
    exact_mod_cast (sub_pos.mp hd)
  have hsmall : (3 : ℕ) ^ (w.length / g) < 2 ^ (w.sum / g) := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h g
    rw [← pow_mul, ← pow_mul, Nat.mul_comm _ g, hs', Nat.mul_comm _ g, hk'] at hh
    omega
  simpa only [hs', hk'] using multiplicity_le_defect (w.sum / g) (w.length / g) g hsmall

end CollatzConjecture.CycleShapeSparsity

namespace CollatzConjecture.CycleOrbitCounting

open Function Finset BinaryAlphabet PrimitiveCycleReduction Fin.NatCast

/-- The odd return map divides out the full power of two in 3n+1. -/
def oddReturn (n : ℕ) : ℕ := ordCompl[2] (3*n+1)

theorem oddReturn_phase (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    oddReturn (phaseHeight w i) = phaseHeight w (finRotate w.length i) := by
  have h := phaseHeight_edge w hd i
  rw [hi] at h
  unfold oddReturn
  rw [← h]
  apply Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
  exact fun h => phaseHeight_not_even w ha hd hi _ (even_iff_two_dvd.mpr h)

/-- For every actual primitive word, its length is intrinsically determined by
any phase height, as that label's least odd-return period. -/
theorem odd_period_eq_length (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hp : PrimitiveRotations w) (i : Fin w.length) :
    minimalPeriod oddReturn (phaseHeight w i) = w.length := by
  let : NeZero w.length := i.neZero
  have hiter (k : ℕ) :
      oddReturn^[k] (phaseHeight w i) = phaseHeight w (i + (k : Fin w.length)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, oddReturn_phase w ha hd hi, finRotate_apply, Nat.cast_succ,
        add_assoc]
  have hreturn (k : ℕ) : IsPeriodicPt oddReturn k (phaseHeight w i) ↔ w.length ∣ k := by
    change oddReturn^[k] (phaseHeight w i) = phaseHeight w i ↔ _
    rw [hiter]
    constructor
    · intro he
      have he' := phaseHeight_injective w hd ha hp he
      apply Fin.natCast_eq_zero.mp
      exact add_left_cancel (show i + (k : Fin w.length) = i + 0 by simpa using he')
    · intro hdvd
      simp [Fin.natCast_eq_zero.mpr hdvd]
  apply Nat.dvd_antisymm
  · exact ((hreturn _).mpr (dvd_refl _)).minimalPeriod_dvd
  · exact (hreturn _).mp (isPeriodicPt_minimalPeriod _ _)

/-- Distinct primitive odd periods have disjoint actual phase sets. -/
theorem phase_ne_of_length_ne (v w : List ℕ)
    (hva : ∀ a ∈ v, 0 < a) (hvd : 0 < cycleDenominator v)
    (hvi : (cycleRoot v).den = 1) (hvp : PrimitiveRotations v)
    (hwa : ∀ a ∈ w, 0 < a) (hwd : 0 < cycleDenominator w)
    (hwi : (cycleRoot w).den = 1) (hwp : PrimitiveRotations w)
    (h : v.length ≠ w.length) (i : Fin v.length) (j : Fin w.length) :
    phaseHeight v i ≠ phaseHeight w j := by
  intro he
  exact h ((odd_period_eq_length v hva hvd hvi hvp i).symm.trans
    ((congrArg (minimalPeriod oddReturn) he).trans (odd_period_eq_length w hwa hwd hwi hwp j)))

end CollatzConjecture.CycleOrbitCounting

namespace CollatzConjecture.CycleOrbitCounting

open Function Finset BinaryAlphabet PrimitiveCycleReduction

/-- A finite low-state cutoff gives a single word-length cutoff, independent
of which primitive word uses a phase below that height. -/
theorem long_word_has_high_phases (R : ℕ) :
    ∃ K : ℕ, ∀ (w : List ℕ), (∀ a ∈ w, 0 < a) →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → PrimitiveRotations w →
      K < w.length → ∀ i : Fin w.length, R < phaseHeight w i := by
  classical
  refine ⟨(range (R + 1)).sup (minimalPeriod oddReturn), ?_⟩
  intro w ha hd hi hp hK i
  by_contra! h
  have hmem : phaseHeight w i ∈ range (R + 1) := mem_range.mpr (by omega)
  have hl := odd_period_eq_length w ha hd hi hp i
  have hu := le_sup (f := minimalPeriod oddReturn) hmem
  omega

end CollatzConjecture.CycleOrbitCounting

/-! Integer separation of small positive Collatz shape defects at nearby odd periods. -/

namespace CollatzConjecture.PeriodSpacing

/-- A positive threshold uniformly separating nearby periods. -/
noncomputable def threshold (L : ℕ) : ℝ := Real.log (1 + 1 / (3 : ℝ) ^ L)

theorem threshold_pos (L : ℕ) : 0 < threshold L := by
  apply Real.log_pos
  have h : 0 < 1 / (3 : ℝ) ^ L := by positivity
  linarith

private theorem log_integer_step (L a b : ℕ) (ha : 0 < a)
    (hlt : a < b) (hcap : a ≤ 3 ^ L) :
    threshold L ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (ha.trans hlt)
  have hC : (0 : ℝ) < 3 ^ L := by positivity
  have hcap' : (a : ℝ) ≤ 3 ^ L := by exact_mod_cast hcap
  have hinc : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
  unfold threshold
  rw [← Real.log_div hb'.ne' ha'.ne']
  apply Real.log_le_log (by positivity)
  apply (le_div_iff₀ ha').mpr
  have hfrac : (a : ℝ) / 3 ^ L ≤ 1 := (div_le_one hC).mpr hcap'
  calc
    _ = (a : ℝ) + a / 3 ^ L := by ring
    _ ≤ _ := by linarith

private theorem powers_distinct (a d : ℕ) (hd : 0 < d) :
    (2 : ℕ)^a ≠ 3^d := by
  cases a with
  | zero =>
    have h : (1 : ℕ) < 3 ^ d := one_lt_pow₀ (by decide) hd.ne'
    simpa using h.ne
  | succ a =>
    intro h
    have ho : Odd ((3 : ℕ)^d) := (show Odd (3 : ℕ) by decide).pow
    have he : Even ((2 : ℕ)^(a+1)) := by
      rw [pow_succ, Nat.mul_comm]; exact even_two_mul _
    rw [h] at he
    exact (Nat.not_even_iff_odd.mpr ho) he

/-- Every frequency e log 2 - d log 3 with 1 ≤ d ≤ L stays outside an explicit
interval about zero. No Diophantine approximation estimate is used. -/
theorem abs_log_difference_ge (L e d : ℕ) (hd : 0 < d) (hdL : d ≤ L) :
    threshold L ≤ |(e : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3| := by
  have hcap : (3 : ℕ)^d ≤ 3^L := Nat.pow_le_pow_right (by decide) hdL
  rcases lt_or_gt_of_ne (powers_distinct e d hd) with h | h
  · have hx := log_integer_step L (2^e) (3^d) (by positivity) h (h.le.trans hcap)
    push_cast at hx
    rw [Real.log_pow, Real.log_pow] at hx
    exact hx.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hx := log_integer_step L (3^d) (2^e) (by positivity) h hcap
    push_cast at hx
    rw [Real.log_pow, Real.log_pow] at hx
    exact hx.trans (le_abs_self _)

/-- Two distinct candidate odd periods at distance at most L cannot both have
positive logarithmic defects smaller than threshold L. -/
theorem nearby_period_obstruction (L k s k' s' : ℕ) (hkk : k < k') (hdL : k' ≤ k + L)
    (h0 : 0 < (s : ℝ)*Real.log 2 - (k : ℝ)*Real.log 3)
    (h0' : 0 < (s' : ℝ)*Real.log 2 - (k' : ℝ)*Real.log 3) :
    threshold L ≤ (s : ℝ)*Real.log 2 - (k : ℝ)*Real.log 3 ∨
    threshold L ≤ (s' : ℝ)*Real.log 2 - (k' : ℝ)*Real.log 3 := by
  by_contra! hn
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hss : s ≤ s'
  · have hx := abs_log_difference_ge L (s'-s) (k'-k) (by omega) (by omega)
    rw [Nat.cast_sub hss, Nat.cast_sub hkk.le] at hx
    rcases le_or_gt 0 (((s' : ℝ)-s)*Real.log 2-((k' : ℝ)-k)*Real.log 3) with hh | hh
    · rw [abs_of_nonneg hh] at hx
      linarith
    · rw [abs_of_neg hh] at hx
      linarith
  · have hd := log_integer_step L 1 2 (by decide) (by decide) (Nat.one_le_pow _ _ (by decide))
    norm_num at hd
    have hsN : s' + 1 ≤ s := by omega
    have hGap : (s' : ℝ) + 1 ≤ s := by exact_mod_cast hsN
    have h1 := mul_le_mul_of_nonneg_right hGap h2.le
    have hkR : (k : ℝ) ≤ k' := by exact_mod_cast hkk.le
    have h2' := mul_le_mul_of_nonneg_right hkR h3.le
    linarith

end CollatzConjecture.PeriodSpacing

namespace CollatzConjecture.SpacedPeriodDensity

open Finset

/-- Number of allowed lengths in a translated interval of length N. -/
noncomputable def windowCount (P : ℕ → Prop) (x N : ℕ) : ℕ := by
  classical
  exact ((Ico x (x + N)).filter P).card

/-- The initial exceptional segment costs at most T, independently of the translate. -/
theorem windowCount_le (P : ℕ → Prop) {H T : ℕ} (hH : 0 < H)
    (hgap : ∀ a b, P a → P b → T ≤ a → a < b → a + H ≤ b) (x N : ℕ) :
    windowCount P x N ≤ T + N / H + 1 := by
  classical
  let S := (Ico x (x+N)).filter P
  let A := S.filter (fun n => n < T)
  let B := S.filter (fun n => ¬ n < T)
  have hA : A.card ≤ T := by
    calc
      _ ≤ (range T).card := card_le_card (fun n hn => mem_range.mpr (mem_filter.mp hn).2)
      _ = T := card_range T
  have hbmem {n : ℕ} (hn : n ∈ B) : x ≤ n ∧ n < x+N ∧ P n ∧ T ≤ n := by
    have hn' := mem_filter.mp hn
    obtain ⟨hnI, hp⟩ := mem_filter.mp hn'.1
    exact ⟨(mem_Ico.mp hnI).1, (mem_Ico.mp hnI).2, hp, Nat.le_of_not_gt hn'.2⟩
  let f (n : ℕ) := (n-x) / H
  have hcmp {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : f a < f b := by
    have ea := hbmem ha
    have eb := hbmem hb
    have hsep := hgap a b ea.2.2.1 eb.2.2.1 ea.2.2.2 hab
    have hle : (a-x)+H ≤ b-x := by omega
    have hh : ((a-x)+H) / H ≤ (b-x) / H := Nat.div_le_div_right hle
    simpa [f, Nat.add_div_right _ hH] using hh
  have hB : B.card ≤ N / H + 1 := by
    calc
      _ ≤ (range (N/H+1)).card := by
        apply card_le_card_of_injOn f
        · intro n hn
          apply mem_range.mpr
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (show n-x ≤ N by have := hbmem hn; omega))
        · intro a ha b hb he
          rcases lt_trichotomy a b with h | h | h
          · exact False.elim ((hcmp ha hb h).ne he)
          · exact h
          · exact False.elim ((hcmp hb ha h).ne he.symm)
      _ = N/H+1 := card_range _
  have heq : A.card + B.card = S.card := card_filter_add_card_filter_not _
  change S.card ≤ _
  omega

/-- Eventual separation at every fixed spacing forces zero upper Banach density.
The length threshold works simultaneously for every starting point x. -/
theorem uniform_window_density_zero (P : ℕ → Prop)
    (hsep : ∀ H : ℕ, 0 < H → ∃ T : ℕ, ∀ a b, P a → P b → T ≤ a → a < b → a + H ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ x N : ℕ, N₀ ≤ N → (windowCount P x N : ℝ) ≤ ε * N := by
  obtain ⟨H, hHR⟩ := exists_nat_gt (2 / ε)
  have hHpos : (0 : ℝ) < H := (by positivity : (0 : ℝ) < 2 / ε).trans hHR
  have hH : 0 < H := by exact_mod_cast hHpos
  obtain ⟨T, hT⟩ := hsep H hH
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((T : ℝ) + 1) / ε)
  refine ⟨N₀, ?_⟩
  intro x N hN
  have hquot : ((N / H : ℕ) : ℝ) * H ≤ N := by exact_mod_cast Nat.div_mul_le_self N H
  have hcrit := (div_lt_iff₀ hε).mp hHR
  have hmul := mul_le_mul_of_nonneg_left hcrit.le (Nat.cast_nonneg (N/H) : (0:ℝ) ≤ _)
  have hqquad := mul_le_mul_of_nonneg_right hquot hε.le
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hoff := (div_lt_iff₀ hε).mp (hN₀.trans_le hN')
  have hct : (windowCount P x N : ℝ) ≤ T + ((N/H : ℕ) : ℝ) + 1 := by
    exact_mod_cast windowCount_le P hH hT x N
  nlinarith

end CollatzConjecture.SpacedPeriodDensity

namespace CollatzConjecture.RealizedCyclePeriods

open Finset BinaryAlphabet Filter
open scoped Topology

/-- A realized least odd period, expressed by the project's primitive positive integral words. -/
def Realized (k : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = k ∧ (∀ a ∈ w, 0 < a) ∧
    0 < cycleDenominator w ∧ (cycleRoot w).den = 1 ∧ PrimitiveRotations w

noncomputable def defect (w : List ℕ) : ℝ :=
  (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3

theorem defect_pos (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hp : PrimitiveRotations w) : 0 < defect w :=
  (CycleHarmonic.primitive_harmonic_bound w ha hp hd hi).1

/-- The period does not enter the upper bound. -/
theorem defect_bound (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hp : PrimitiveRotations w) {M : ℕ} (hM : 0 < M)
    (hfloor : ∀ i, M ≤ phaseHeight w i) :
    defect w ≤ (1/3 : ℝ) * (CycleHarmonicTail.tailConstant * (M : ℝ)^(-(1/22) : ℝ)) := by
  have h := CycleHarmonicTail.sum_reciprocal_le univ (phaseHeight w) hM
    (fun i _ => hfloor i) (fun X _ => CycleOrbitCounting.phase_count_from_periodic_count
      PeriodicOrbitSparsity.periodic_set_card_le w ha hd hi hp X)
  exact (CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi).le.trans
    (mul_le_mul_of_nonneg_left (by simpa only [one_div] using h) (by norm_num))

/-- Uniform in all primitive integral words with sufficiently large least odd period. -/
theorem eventually_small_defect {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ w : List ℕ, K < w.length → (∀ a ∈ w, 0 < a) →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → PrimitiveRotations w → defect w < ε := by
  have ht : Tendsto (fun M : ℕ => (1/3 : ℝ) * (CycleHarmonicTail.tailConstant *
      (M : ℝ)^(-(1/22) : ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/22)).comp
      tendsto_natCast_atTop_atTop).const_mul CycleHarmonicTail.tailConstant).const_mul (1/3 : ℝ)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  obtain ⟨K, hK⟩ := CycleOrbitCounting.long_word_has_high_phases (R+1)
  exact ⟨K, fun w hw ha hd hi hp =>
    (defect_bound w ha hd hi hp (by omega : 0 < R+1)
      (fun i => (hK w ha hd hi hp hw i).le)).trans_lt (hR _ (by omega))⟩

/-- Distinct realized least positive odd periods are eventually separated by any prescribed gap. -/
theorem eventually_separated (H : ℕ) : ∃ T : ℕ, ∀ a b, Realized a → Realized b →
    T ≤ a → a < b → a + H < b := by
  obtain ⟨K, hK⟩ := eventually_small_defect (PeriodSpacing.threshold_pos H)
  refine ⟨K+1, ?_⟩
  intro a b h₁ h₂ ha hab
  obtain ⟨w, rfl, wa, wd, wi, wp⟩ := h₁
  obtain ⟨v, rfl, va, vd, vi, vp⟩ := h₂
  by_contra! h
  have hpair := PeriodSpacing.nearby_period_obstruction H w.length w.sum v.length v.sum
    hab h (defect_pos w wa wd wi wp) (defect_pos v va vd vi vp)
  exact hpair.elim (not_le_of_gt (hK w (by omega) wa wd wi wp))
    (not_le_of_gt (hK v (by omega) va vd vi vp))

theorem zero_upper_banach_density {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ x N : ℕ, N₀ ≤ N →
      (SpacedPeriodDensity.windowCount Realized x N : ℝ) ≤ ε * N := by
  apply SpacedPeriodDensity.uniform_window_density_zero _ _ hε
  intro H _
  obtain ⟨T, hT⟩ := eventually_separated H
  exact ⟨T, fun a b ha hb ht h => (hT a b ha hb ht h).le⟩

end CollatzConjecture.RealizedCyclePeriods

namespace CollatzConjecture.CycleShapeSparsity

open Function Finset BinaryAlphabet

/-- The set of all odd phases of the indicated word, in the ledger's normalization. -/
def phaseSet (w : List ℕ) : Finset ℕ := univ.image (phaseHeight w)

/-- One period-independent shape budget applies simultaneously to all disjoint
primitive integral cycles above a single common height floor. -/
theorem total_defect_le {ι : Type*} (I : Finset ι) (w : ι → List ℕ)
    (ha : ∀ j ∈ I, ∀ a ∈ w j, 0 < a)
    (hd : ∀ j ∈ I, 0 < cycleDenominator (w j))
    (hi : ∀ j ∈ I, (cycleRoot (w j)).den = 1)
    (hp : ∀ j ∈ I, PrimitiveRotations (w j))
    (hdisj : Set.PairwiseDisjoint (↑I) (fun j => phaseSet (w j)))
    {M : ℕ} (hM : 0 < M) (hmin : ∀ j ∈ I, ∀ i, M ≤ phaseHeight (w j) i) :
    (∑ j ∈ I, (((w j).sum : ℝ) * Real.log 2 - ((w j).length : ℝ) * Real.log 3)) ≤
      (1 / 3 : ℝ) * (CycleHarmonicTail.tailConstant * (M : ℝ) ^ (-(1/22) : ℝ)) := by
  classical
  let S := I.biUnion (fun j => phaseSet (w j))
  have hex {x : ℕ} (hx : x ∈ S) : ∃ j ∈ I, ∃ i, phaseHeight (w j) i = x := by
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    obtain ⟨i, _, he⟩ := mem_image.mp hx
    exact ⟨j, hj, i, he⟩
  have hSmin (x : ℕ) (hx : x ∈ S) : M ≤ x := by
    obtain ⟨j, hj, i, rfl⟩ := hex hx
    exact hmin j hj i
  have hSper (x : ℕ) (hx : x ∈ S) : ∃ k : ℕ, 0 < k ∧ shortcutStep^[k] x = x := by
    obtain ⟨j, hj, i, rfl⟩ := hex hx
    exact ⟨(w j).sum, CycleOrbitCounting.phase_shortcut_return (w j) (ha j hj)
      (hd j hj) (hi j hj) i⟩
  have hsum := CycleHarmonicTail.sum_reciprocal_le S id hM hSmin
    (fun X _ => PeriodicOrbitSparsity.periodic_set_card_le X (S.filter (fun x => x ≤ X))
      (fun x hx => hM.trans_le (hSmin _ (mem_filter.mp hx).1))
      (fun x hx => hSper x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2))
  have hsingle (j : ι) (hj : j ∈ I) :
      ((w j).sum : ℝ) * Real.log 2 - ((w j).length : ℝ) * Real.log 3 ≤
      (1/3 : ℝ) * ∑ x ∈ phaseSet (w j), 1 / (x : ℝ) := by
    unfold phaseSet
    rw [sum_image (fun i _ k _ h =>
      phaseHeight_injective (w j) (hd j hj) (ha j hj) (hp j hj) h)]
    simpa only [one_div] using (defect_lt_reciprocal_sum (w j) (hd j hj) (hi j hj)).le
  calc
    _ ≤ ∑ j ∈ I, (1/3 : ℝ) * ∑ x ∈ phaseSet (w j), 1 / (x : ℝ) :=
      sum_le_sum hsingle
    _ = (1/3 : ℝ) * ∑ x ∈ S, 1 / (x : ℝ) := by
      rw [← mul_sum, show S = I.biUnion (fun j => phaseSet (w j)) from rfl,
        sum_biUnion hdisj]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- The positive logarithmic defects are summable across any family of disjoint
primitive integral cycles, with the same tail bound on the whole sum. -/
theorem summable_defects {ι : Type*} (w : ι → List ℕ)
    (ha : ∀ j, ∀ a ∈ w j, 0 < a)
    (hd : ∀ j, 0 < cycleDenominator (w j))
    (hi : ∀ j, (cycleRoot (w j)).den = 1)
    (hp : ∀ j, PrimitiveRotations (w j))
    (hdisj : Pairwise (fun j k => Disjoint (phaseSet (w j)) (phaseSet (w k))))
    {M : ℕ} (hM : 0 < M) (hmin : ∀ j i, M ≤ phaseHeight (w j) i) :
    Summable (fun j => ((w j).sum : ℝ) * Real.log 2 - ((w j).length : ℝ) * Real.log 3) ∧
    (∑' j, (((w j).sum : ℝ) * Real.log 2 - ((w j).length : ℝ) * Real.log 3)) ≤
      (1/3 : ℝ) * (CycleHarmonicTail.tailConstant * (M : ℝ) ^ (-(1/22) : ℝ)) := by
  let f (j : ι) : ℝ := ((w j).sum : ℝ) * Real.log 2 - ((w j).length : ℝ) * Real.log 3
  have hf : 0 ≤ f := fun j =>
    (CycleHarmonic.primitive_harmonic_bound (w j) (ha j) (hp j) (hd j) (hi j)).1.le
  have hb (I : Finset ι) : ∑ j ∈ I, f j ≤
      (1/3 : ℝ) * (CycleHarmonicTail.tailConstant * (M : ℝ) ^ (-(1/22) : ℝ)) :=
    total_defect_le I w (fun j _ => ha j) (fun j _ => hd j) (fun j _ => hi j)
      (fun j _ => hp j) (fun _ _ _ _ hj => hdisj hj) hM (fun j _ => hmin j)
  exact ⟨summable_of_sum_le hf hb, Real.tsum_le_of_sum_le hf hb⟩

/-- Every infinite sequence of pairwise phase-disjoint primitive integral cycles
has logarithmic defects tending to zero, without a supplied height floor. -/
theorem defects_tendsto_zero (w : ℕ → List ℕ)
    (ha : ∀ j, ∀ a ∈ w j, 0 < a)
    (hd : ∀ j, 0 < cycleDenominator (w j))
    (hi : ∀ j, (cycleRoot (w j)).den = 1)
    (hp : ∀ j, PrimitiveRotations (w j))
    (hdisj : Pairwise (fun j k => Disjoint (phaseSet (w j)) (phaseSet (w k)))) :
    Filter.Tendsto (fun j => ((w j).sum : ℝ) * Real.log 2 - ((w j).length : ℝ) * Real.log 3)
      Filter.atTop (nhds 0) :=
  (summable_defects w ha hd hi hp hdisj (M := 1) (by decide)
    (fun j i => phaseHeight_pos (w j) (hd j) i)).1.tendsto_atTop_zero

end CollatzConjecture.CycleShapeSparsity
