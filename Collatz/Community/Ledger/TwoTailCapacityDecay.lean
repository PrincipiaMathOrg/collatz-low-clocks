import Mathlib
import Collatz.Community.Ledger.ForwardEditObstruction
import Collatz.Ledger.CycleComparison
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# Quarter-power physical capacity decay for the entire two-tail reset grammar

The actual odd words are `w ++ [2,a]` ending at 13 and `w ++ [1,1]`
ending at 53, with `a >= 4`, arbitrary common word, and all initial dyadic
lifts on the original sources. The common prefix has distinct endpoints,
so its dyadic clock divides a nonzero bounded source difference. This
forces the right odd core to reach 23 by `Nat.log2 N`.

Actual endpoint residue injection and the exact half-weight parity moment
give the full core count. Accounting for every initial dyadic lift and the
two physical marginals yields mass at most
`min 1 (24 * (log2 N + 1)^2 * N^(-1/4))` for every positive cutoff.
The pinned 200-envelope and uniform all-natural-cutoff vanishing follow.
There is no outside analytic input. The support is nonempty.

This is a precise formalization child of HV06, not a resolution of its
unrestricted growing-edit pairing question or of either open global
Collatz obligation. Existing shared affine-word, forward-phase, slope,
translation, and parity-moment results are reused unchanged.
-/

namespace CollatzConjecture.TwoTailShortClock

open Function FirstHitOddWords ForwardWordPhases

/-- The actual two tails force distinct common-prefix endpoints, with the
right endpoint equal to `23`. No affine ratio is supplied as a hypothesis. -/
theorem two_tail_prefix_data {w : List ℕ} {a U V : ℕ}
    (hleft : FirstHitWord 13 U (w ++ [2, a]))
    (hright : FirstHitWord 53 V (w ++ [1, 1])) (ha : 4 ≤ a) :
    ∃ x : ℕ, 23 < x ∧ AffineWord w U x ∧ AffineWord w V 23 ∧ V < U := by
  let x := phase (w ++ [2, a]) U w.length
  let y := phase (w ++ [1, 1]) V w.length
  have hp : AffineWord w U x := by
    simpa only [List.take_append_length] using prefix_affineWord hleft.2.2.2.1 w.length
  have hq : AffineWord w V y := by
    simpa only [List.take_append_length] using prefix_affineWord hright.2.2.2.1 w.length
  have hptail : AffineWord [2, a] x 13 := by
    simpa only [List.drop_append_length] using suffix_affineWord hleft.2.2.2.1 w.length
  have hqtail : AffineWord [1, 1] y 53 := by
    simpa only [List.drop_append_length] using suffix_affineWord hright.2.2.2.1 w.length
  have hy : y = 23 := by
    have hh := affineWord_formula hqtail
    norm_num [wordNumerator] at hh
    omega
  have hx : 23 < x := by
    have hh := affineWord_formula hptail
    norm_num [wordNumerator, pow_add] at hh
    have hpow : 16 ≤ (2 : ℕ) ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
    omega
  rw [hy] at hq
  have hmul : 2 ^ w.sum * 23 < 2 ^ w.sum * x :=
    Nat.mul_lt_mul_of_pos_left hx (by positivity)
  rw [affineWord_formula hq, affineWord_formula hp] at hmul
  have hproducts : 3 ^ w.length * V < 3 ^ w.length * U := Nat.lt_of_add_lt_add_right hmul
  exact ⟨x, hx, hp, hq, Nat.lt_of_mul_lt_mul_left hproducts⟩

/-- A common forward word divides the nonzero source difference. Bounding
both actual sources therefore bounds its complete shortcut clock. -/
theorem two_tail_common_power_le {w : List ℕ} {a U V N : ℕ}
    (hleft : FirstHitWord 13 U (w ++ [2, a]))
    (hright : FirstHitWord 53 V (w ++ [1, 1])) (ha : 4 ≤ a)
    (hUN : U ≤ N) (hVN : V ≤ N) : (2 : ℕ) ^ w.sum ≤ N := by
  obtain ⟨x, _hx, hp, hq, hVU⟩ := two_tail_prefix_data hleft hright ha
  have hdiv := affineWord_start_difference_dvd hp hq
  have hdivNat : (2 : ℕ) ^ w.sum ∣ U - V := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.ofNat_sub hVU.le] using hdiv
  have hpower : (2 : ℕ) ^ w.sum ≤ U - V := Nat.le_of_dvd (by omega) hdivNat
  exact hpower.trans ((Nat.sub_le U V).trans ((le_max_left U V).trans (max_le hUN hVN)))

theorem two_tail_right_clock {w : List ℕ} {a U V N : ℕ}
    (hleft : FirstHitWord 13 U (w ++ [2, a]))
    (hright : FirstHitWord 53 V (w ++ [1, 1])) (ha : 4 ≤ a)
    (hUN : U ≤ N) (hVN : V ≤ N) :
    w.sum ≤ Nat.log2 N ∧ shortcutStep^[w.sum] V = 23 := by
  have hclock : w.sum ≤ Nat.log2 N := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (two_tail_common_power_le hleft hright ha hUN hVN)
  obtain ⟨_x, _hx, _hp, hq, _hVU⟩ := two_tail_prefix_data hleft hright ha
  have hpos : ∀ b ∈ w, 0 < b :=
    fun b hb => hright.2.2.1 b (List.mem_append_left _ hb)
  exact ⟨hclock, InitialSiblingMerger.shortcut_of_affineWord hq hpos⟩

/-- Public actual-path interface for the full two-tail grammar. -/
theorem two_tail_right_short_clock {w : List ℕ} {a U V N : ℕ}
    (hleft : FirstHitWord 13 U (w ++ [2, a]))
    (hright : FirstHitWord 53 V (w ++ [1, 1])) (ha : 4 ≤ a)
    (hUN : U ≤ N) (hVN : V ≤ N) :
    ∃ s ≤ Nat.log2 N, shortcutStep^[s] V = 23 := by
  obtain ⟨hclock, hhit⟩ := two_tail_right_clock hleft hright ha hUN hVN
  exact ⟨w.sum, hclock, hhit⟩

#print axioms two_tail_prefix_data
#print axioms two_tail_common_power_le
#print axioms two_tail_right_short_clock

end CollatzConjecture.TwoTailShortClock

namespace CollatzConjecture.QuarterArithmetic

open Filter

/-- A large physical source limits the odd-count weight of its actual path. -/
theorem odd_count_factor_le {N v h : ℕ} (hN : 1 ≤ N)
    (hv : (N : ℝ) ^ (3 / 4 : ℝ) < v)
    (hbound : 3 ^ h * v ≤ 23 * N) :
    (2 : ℝ) ^ h ≤ 23 * (N : ℝ) ^ (7 / 44 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hvpos : (0 : ℝ) < v := (Real.rpow_pos_of_pos hNpos _).trans hv
  have h3pos : (0 : ℝ) < 3 ^ h := by positivity
  have hboundR : (3 : ℝ) ^ h * v ≤ 23 * N := by exact_mod_cast hbound
  have hlog := Real.log_le_log (mul_pos h3pos hvpos) hboundR
  rw [Real.log_mul h3pos.ne' hvpos.ne', Real.log_pow,
    Real.log_mul (by norm_num : (23 : ℝ) ≠ 0) hNpos.ne'] at hlog
  have hlogv : (3 / 4 : ℝ) * Real.log N < Real.log v := by
    have hh := Real.log_lt_log (Real.rpow_pos_of_pos hNpos _) hv
    rwa [Real.log_rpow hNpos] at hh
  have hoddlog : (h : ℝ) * Real.log 3 ≤ Real.log 23 + (1 / 4 : ℝ) * Real.log N := by
    linarith
  have hnum := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 11)
    (by norm_num : (2 : ℝ) ^ 11 < 3 ^ 7)
  rw [Real.log_pow, Real.log_pow] at hnum
  norm_num only [Nat.cast_ofNat] at hnum
  have hratio : Real.log 2 ≤ (7 / 11 : ℝ) * Real.log 3 := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hoddlog (by norm_num : (0 : ℝ) ≤ 7 / 11)
  have hcount := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg h)
  have hlog23 : 0 ≤ Real.log 23 := Real.log_nonneg (by norm_num)
  have hfinal : (h : ℝ) * Real.log 2 ≤ Real.log 23 + (7 / 44 : ℝ) * Real.log N := by
    nlinarith
  apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < 2 ^ h)
    (by positivity : (0 : ℝ) < 23 * (N : ℝ) ^ (7 / 44 : ℝ))).mp
  rw [Real.log_pow, Real.log_mul (by norm_num : (23 : ℝ) ≠ 0)
    (Real.rpow_pos_of_pos hNpos _).ne', Real.log_rpow hNpos]
  exact hfinal

/-- A dyadic clock ceiling controls the complete half-weight parity moment. -/
theorem clock_factor_le {N s : ℕ} (hN : 1 ≤ N) (hs : 2 ^ s ≤ N) :
    (3 / 2 : ℝ) ^ s ≤ (N : ℝ) ^ (10 / 17 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hclock := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ s)
    (by exact_mod_cast hs : (2 : ℝ) ^ s ≤ N)
  rw [Real.log_pow] at hclock
  have hnum := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 17)
    (by norm_num : (3 : ℝ) ^ 17 < 2 ^ 27)
  rw [Real.log_pow, Real.log_pow] at hnum
  norm_num only [Nat.cast_ofNat] at hnum
  have hratio : Real.log (3 / 2) ≤ (10 / 17 : ℝ) * Real.log 2 := by
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num)]
    linarith
  have hcount := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg s)
  have hscaled := mul_le_mul_of_nonneg_left hclock (by norm_num : (0 : ℝ) ≤ 10 / 17)
  apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ s)
    (Real.rpow_pos_of_pos hNpos _)).mp
  rw [Real.log_pow, Real.log_rpow hNpos]
  nlinarith

/-- The two exact rational exponent budgets sum to less than three quarters. -/
theorem combined_exponent_bound (N : ℕ) (hN : 1 ≤ N) :
    23 * (N : ℝ) ^ (7 / 44 : ℝ) * (N : ℝ) ^ (10 / 17 : ℝ) ≤
      23 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ = 23 * (N : ℝ) ^ ((7 / 44 : ℝ) + 10 / 17) := by
      rw [Real.rpow_add hNpos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num)) (by norm_num)

theorem enlarge_prefactor (L : ℕ) :
    24 * ((L : ℝ) + 1) ^ 2 ≤ 200 * ((L : ℝ) + 4) ^ 2 := by
  nlinarith [Nat.cast_nonneg (α := ℝ) L, sq_nonneg (L : ℝ)]

theorem log_squared_mul_quarter_tendsto :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ))
      atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 / 4 : ℝ))
      atTop (nhds 0) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (s := (1 / 4 : ℝ)) 2 (by norm_num)).tendsto_div_nhds_zero
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  convert hnat using 1
  ext N
  simp only [Function.comp_apply, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring,
    Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]

theorem log2_add_four_le {N : ℕ} (hN : 2 ≤ N) :
    (Nat.log2 N : ℝ) + 4 ≤ (5 / Real.log 2) * Real.log N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogb : (Nat.log2 N : ℝ) ≤ Real.log N / Real.log 2 := Real.log2_le_logb N
  have hnatlog := (le_div_iff₀ hlog2).mp hlogb
  have hscaled : ((Nat.log2 N : ℝ) + 4) * Real.log 2 ≤ 5 * Real.log N := by nlinarith
  have hh := (le_div_iff₀ hlog2).mpr hscaled
  convert hh using 1; ring

/-- The polynomial-logarithmic capacity envelope vanishes along ALL natural
cutoffs, not only along a selected dyadic sequence. -/
theorem quarter_mass_bound_tendsto :
    Tendsto (fun N : ℕ =>
      200 * ((Nat.log2 N : ℝ) + 4) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ))
      atTop (nhds 0) := by
  let A : ℝ := 200 * (5 / Real.log 2) ^ 2
  have hmajor : Tendsto (fun N : ℕ =>
      A * ((Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ)))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul log_squared_mul_quarter_tendsto)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun N => by positivity)) ?_ hmajor
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (Nat.log2 N : ℝ) + 4)
    (log2_add_four_le hN) 2
  have hm := mul_le_mul_of_nonneg_right hs
    (Real.rpow_nonneg (Nat.cast_nonneg N) (-1 / 4 : ℝ))
  have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 200)
  dsimp only [A]
  convert hh using 1 <;> ring

#print axioms odd_count_factor_le
#print axioms clock_factor_le
#print axioms combined_exponent_bound
#print axioms quarter_mass_bound_tendsto

end CollatzConjecture.QuarterArithmetic

namespace CollatzConjecture.FixedTarget23Counts

open Function Finset
open scoped BigOperators

/-- At a fixed clock and endpoint, the initial parity residue determines the source.
This is a consequence of the actual affine translation law. -/
theorem residue_injective_on_hit {s z x y : ℕ}
    (hx : shortcutStep^[s] x = z) (hy : shortcutStep^[s] y = z)
    (hr : x % 2 ^ s = y % 2 ^ s) : x = y := by
  have rep (V : ℕ) : shortcutStep^[s] V =
      shortcutStep^[s] (V % 2 ^ s) +
        shortcutSlope s (V % 2 ^ s) * (V / 2 ^ s) := by
    conv_lhs => rw [← Nat.mod_add_div V (2 ^ s)]
    rw [shortcutIterate_add_pow]
  have hxx := rep x
  have hyy := rep y
  rw [hx] at hxx
  rw [hy, ← hr] at hyy
  have hmul : shortcutSlope s (x % 2 ^ s) * (x / 2 ^ s) =
      shortcutSlope s (x % 2 ^ s) * (y / 2 ^ s) := by omega
  have hquot := Nat.eq_of_mul_eq_mul_left (shortcutSlope_pos s (x % 2 ^ s)) hmul
  calc
    x = x % 2 ^ s + 2 ^ s * (x / 2 ^ s) := (Nat.mod_add_div _ _).symm
    _ = y % 2 ^ s + 2 ^ s * (y / 2 ^ s) := by rw [hr, hquot]
    _ = y := Nat.mod_add_div _ _

/-- Sources above the three-quarter power cutoff hitting the actual endpoint 23. -/
noncomputable def clockLargeSources (N s : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun V => shortcutStep^[s] V = 23 ∧
    (N : ℝ) ^ (3 / 4 : ℝ) < (V : ℝ))

/-- The actual source fibre embeds in one parity period, and its weighted
cardinality is bounded by the exact fair-binary moment. -/
theorem clock_weight_sum_le (N s : ℕ) :
    (∑ V ∈ clockLargeSources N s, (1 / 2 : ℝ) ^ shortcutOddCount s V) ≤
      (3 / 2 : ℝ) ^ s := by
  classical
  let S := clockLargeSources N s
  let I := S.image (fun V => V % 2 ^ s)
  have hinj : Set.InjOn (fun V => V % 2 ^ s) (S : Set ℕ) := by
    intro x hx y hy hr
    have hxx := (mem_filter.mp hx).2.1
    have hyy := (mem_filter.mp hy).2.1
    exact residue_injective_on_hit hxx hyy hr
  have hsum : (∑ V ∈ S, (1 / 2 : ℝ) ^ shortcutOddCount s V) =
      ∑ r ∈ I, (1 / 2 : ℝ) ^ shortcutOddCount s r := by
    dsimp only [I]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro V _
    rw [shortcutOddCount_mod_pow]
  have hsub : I ⊆ range (2 ^ s) := by
    intro r hr
    obtain ⟨V, _, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  calc
    _ = ∑ r ∈ I, (1 / 2 : ℝ) ^ shortcutOddCount s r := hsum
    _ ≤ ∑ r ∈ range (2 ^ s), (1 / 2 : ℝ) ^ shortcutOddCount s r :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (3 / 2 : ℝ) ^ s := by
      have h := sum_shortcutOddCount_pow_dyadic (1 / 2 : ℝ) s 1
      simpa only [Nat.mul_one, one_nsmul,
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h

/-- The endpoint equation itself bounds the odd count for a large source.
Neither a count estimate nor a trajectory height bound is supplied. -/
theorem large_source_odd_factor {N s V : ℕ} (hN : 1 ≤ N)
    (hs : 2 ^ s ≤ N) (hV : V ∈ clockLargeSources N s) :
    (2 : ℝ) ^ shortcutOddCount s V ≤ 23 * (N : ℝ) ^ (7 / 44 : ℝ) := by
  classical
  obtain ⟨_, hhit, hlarge⟩ := mem_filter.mp hV
  have hh := shortcutSlope_mul_le_shortcutIterate s V
  rw [shortcutSlope_eq_three_pow, hhit] at hh
  have hbound : 3 ^ shortcutOddCount s V * V ≤ 23 * N :=
    hh.trans (by nlinarith)
  exact QuarterArithmetic.odd_count_factor_le hN hlarge hbound

/-- The full actual fixed-endpoint fibre at one short clock is power sparse. -/
theorem clockLargeSources_card_le {N s : ℕ} (hN : 1 ≤ N) (hs : 2 ^ s ≤ N) :
    ((clockLargeSources N s).card : ℝ) ≤ 23 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  let P : ℝ := 23 * (N : ℝ) ^ (7 / 44 : ℝ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hone (V : ℕ) (hV : V ∈ clockLargeSources N s) :
      1 ≤ P * (1 / 2 : ℝ) ^ shortcutOddCount s V := by
    have hh := large_source_odd_factor hN hs hV
    rw [div_pow, one_pow, mul_one_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ shortcutOddCount s V)).mpr
    simpa only [one_mul] using hh
  calc
    ((clockLargeSources N s).card : ℝ) =
        ∑ _V ∈ clockLargeSources N s, (1 : ℝ) := by simp
    _ ≤ ∑ V ∈ clockLargeSources N s,
        P * (1 / 2 : ℝ) ^ shortcutOddCount s V := sum_le_sum hone
    _ = P * ∑ V ∈ clockLargeSources N s,
        (1 / 2 : ℝ) ^ shortcutOddCount s V := (mul_sum _ _ _).symm
    _ ≤ P * (3 / 2 : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left (clock_weight_sum_le N s) hP
    _ ≤ P * (N : ℝ) ^ (10 / 17 : ℝ) :=
      mul_le_mul_of_nonneg_left (QuarterArithmetic.clock_factor_le hN hs) hP
    _ ≤ 23 * (N : ℝ) ^ (3 / 4 : ℝ) :=
      QuarterArithmetic.combined_exponent_bound N hN

/-- All positive sources up to N reaching 23 by its binary-size clock. -/
noncomputable def shortSources (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun V => ∃ s ≤ Nat.log2 N, shortcutStep^[s] V = 23)

@[simp] theorem mem_shortSources {N V : ℕ} :
    V ∈ shortSources N ↔ 1 ≤ V ∧ V ≤ N ∧
      ∃ s ≤ Nat.log2 N, shortcutStep^[s] V = 23 := by
  classical
  simp only [shortSources, mem_filter, mem_Icc, and_assoc]

/-- Aggregate over the entire short-clock range, including clock zero.
The estimate applies to all positive starts, with no oddness restriction. -/
theorem shortSources_card_le {N : ℕ} (hN : 1 ≤ N) :
    ((shortSources N).card : ℝ) ≤
      24 * ((Nat.log2 N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  let low : Finset ℕ := (Icc 1 N).filter (fun V => (V : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ))
  let clocks := range (Nat.log2 N + 1)
  have hlow : (low.card : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hsub : low ⊆ Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by
      intro V hV
      obtain ⟨hVrange, hVsmall⟩ := mem_filter.mp hV
      exact mem_Icc.mpr ⟨(mem_Icc.mp hVrange).1, Nat.le_floor hVsmall⟩
    calc
      (low.card : ℝ) ≤ ((Icc 1 ⌊(N : ℝ) ^ (3 / 4 : ℝ)⌋₊).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      _ = (⌊(N : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) := by simp
      _ ≤ _ := Nat.floor_le (by positivity)
  have hcover : shortSources N ⊆ low ∪ clocks.biUnion (clockLargeSources N) := by
    intro V hV
    obtain ⟨hVrange, s, hs, hhit⟩ := mem_filter.mp hV
    by_cases hsmall : (V : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hVrange, hsmall⟩)
    · apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨s, mem_range.mpr (by omega),
        mem_filter.mpr ⟨hVrange, hhit, lt_of_not_ge hsmall⟩⟩
  have hcards : (shortSources N).card ≤ low.card +
      ∑ s ∈ clocks, (clockLargeSources N s).card := by
    calc
      _ ≤ (low ∪ clocks.biUnion (clockLargeSources N)).card := card_le_card hcover
      _ ≤ low.card + (clocks.biUnion (clockLargeSources N)).card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left card_biUnion_le _
  have hN0 : N ≠ 0 := by omega
  have hclock (s : ℕ) (hs : s ∈ clocks) :
      ((clockLargeSources N s).card : ℝ) ≤ 23 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hsN : 2 ^ s ≤ N := (Nat.le_log2 hN0).mp (by
      have h := mem_range.mp hs
      omega)
    exact clockLargeSources_card_le hN hsN
  have hL : (1 : ℝ) ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Nat.log2 N + 1)
  have hR : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  calc
    ((shortSources N).card : ℝ) ≤ (low.card : ℝ) +
        ∑ s ∈ clocks, ((clockLargeSources N s).card : ℝ) := by exact_mod_cast hcards
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) +
        ∑ _s ∈ clocks, 23 * (N : ℝ) ^ (3 / 4 : ℝ) :=
      add_le_add hlow (sum_le_sum hclock)
    _ = (N : ℝ) ^ (3 / 4 : ℝ) +
        ((Nat.log2 N + 1 : ℕ) : ℝ) * (23 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]
      simp only [clocks, card_range]
    _ ≤ 24 * ((Nat.log2 N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hL hR
      nlinarith only [hh]

#print axioms residue_injective_on_hit
#print axioms clock_weight_sum_le
#print axioms large_source_odd_factor
#print axioms clockLargeSources_card_le
#print axioms mem_shortSources
#print axioms shortSources_card_le

end CollatzConjecture.FixedTarget23Counts

/-!
Finite dyadic lift counts and finite coupling capacities.  The lift count
uses the actual exponent forced by the source cutoff.  The mass estimate
uses the two normalized marginals and the actual positive-mass support.
-/

namespace CollatzConjecture.DyadicSourceCapacity

open Finset

/-- All dyadic lifts of the supplied finite core set with exponents at most
`log₂ N`.  Elements exceeding `N` are harmless for this upper-counting set. -/
def liftSet (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (Nat.log2 N + 1)).biUnion fun e => S.image fun V => 2 ^ e * V

/-- A positive core whose dyadic lift is at most `N` has exponent at most
`log₂ N`; the proof does not impose an exponent bound independently. -/
theorem exponent_le_log2 {N e V : ℕ} (hV : 0 < V) (hbound : 2 ^ e * V ≤ N) :
    e ≤ Nat.log2 N := by
  have hpow : 2 ^ e ≤ 2 ^ e * V := by
    simpa using Nat.mul_le_mul_left (2 ^ e) (Nat.succ_le_of_lt hV)
  have hN : 0 < N := (by positivity : 0 < (2 : ℕ) ^ e).trans_le (hpow.trans hbound)
  exact (Nat.le_log2 hN.ne').mpr (hpow.trans hbound)

/-- Every actual positive-core lift below the cutoff belongs to the finite
lift set.  No bound on the size or alphabet of the cores is assumed. -/
theorem mem_liftSet_of_dyadic {N e V : ℕ} {S : Finset ℕ}
    (hV : 0 < V) (hVS : V ∈ S) (hbound : 2 ^ e * V ≤ N) :
    2 ^ e * V ∈ liftSet N S := by
  have he := exponent_le_log2 hV hbound
  exact mem_biUnion.mpr ⟨e, mem_range.mpr (by omega), mem_image.mpr ⟨V, hVS, rfl⟩⟩

/-- The membership form for a named source `n`. -/
theorem mem_liftSet_of_eq {N n e V : ℕ} {S : Finset ℕ}
    (hV : 0 < V) (hVS : V ∈ S) (hn : n = 2 ^ e * V) (hbound : n ≤ N) :
    n ∈ liftSet N S := by
  subst n
  exact mem_liftSet_of_dyadic hV hVS hbound

/-- Each exponent contributes at most one image of the core set. -/
theorem liftSet_card_le (N : ℕ) (S : Finset ℕ) :
    (liftSet N S).card ≤ (Nat.log2 N + 1) * S.card := by
  simpa only [liftSet, card_range] using
    card_biUnion_le_card_mul (range (Nat.log2 N + 1))
      (fun e => S.image fun V => 2 ^ e * V) S.card (fun _ _ => card_image_le)

/-- Total physical coupling mass on the actual finite source box. -/
def couplingMass (N : ℕ) (rho : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, rho n m

theorem couplingMass_nonneg {N : ℕ} {rho : ℕ → ℕ → ℝ}
    (hnonneg : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ rho n m) :
    0 ≤ couplingMass N rho :=
  sum_nonneg fun n hn => sum_nonneg fun m hm => hnonneg n hn m hm

/-- One normalized marginal already bounds the total mass by one. -/
theorem couplingMass_le_one {N : ℕ} {rho : ℕ → ℕ → ℝ} (hN : 0 < N)
    (hleft : ∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, rho n m) ≤ 1 / (N : ℝ)) :
    couplingMass N rho ≤ 1 := by
  have hcard : (Icc 1 N).card = N := by simp
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  calc
    couplingMass N rho ≤ ∑ _n ∈ Icc 1 N, (1 / (N : ℝ)) := sum_le_sum hleft
    _ = (N : ℝ) * (1 / (N : ℝ)) := by simp [hcard]
    _ = 1 := by rw [mul_one_div, div_self hNR]

/-- A right marginal of capacity `1/N` at each target bounds the total mass
by the size of every finite set containing all positive-mass targets. -/
theorem couplingMass_le_target_capacity {N : ℕ} {rho : ℕ → ℕ → ℝ}
    (F : Finset ℕ) (hN : 0 < N)
    (hnonneg : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ rho n m)
    (hright : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, rho n m) ≤ 1 / (N : ℝ))
    (hsupport : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 < rho n m → m ∈ F) :
    couplingMass N rho ≤ (F.card : ℝ) / (N : ℝ) := by
  let T : Finset ℕ := Icc 1 N ∩ F
  have hrestrict : (∑ m ∈ T, ∑ n ∈ Icc 1 N, rho n m) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, rho n m := by
    apply sum_subset inter_subset_left
    intro m hm hnot
    have hmF : m ∉ F := fun hf => hnot (mem_inter.mpr ⟨hm, hf⟩)
    apply sum_eq_zero
    intro n hn
    exact le_antisymm (le_of_not_gt fun hp => hmF (hsupport n hn m hm hp))
      (hnonneg n hn m hm)
  have hcard : T.card ≤ F.card := card_le_card inter_subset_right
  have hcardR : (T.card : ℝ) ≤ F.card := by exact_mod_cast hcard
  calc
    couplingMass N rho = ∑ m ∈ T, ∑ n ∈ Icc 1 N, rho n m := by
      rw [couplingMass, sum_comm, hrestrict]
    _ ≤ ∑ _m ∈ T, (1 / (N : ℝ)) := by
      apply sum_le_sum
      intro m hm
      exact hright m (mem_inter.mp hm).1
    _ = (T.card : ℝ) * (1 / (N : ℝ)) := by simp
    _ ≤ (F.card : ℝ) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (F.card : ℝ) / (N : ℝ) := by rw [mul_one_div]

/-- Combined finite physical capacity; no assumed graph-count estimate
appears in the coupling hypotheses. -/
theorem couplingMass_le_min_capacity {N : ℕ} {rho : ℕ → ℕ → ℝ}
    (F : Finset ℕ) (hN : 0 < N)
    (hnonneg : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ rho n m)
    (hleft : ∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, rho n m) ≤ 1 / (N : ℝ))
    (hright : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, rho n m) ≤ 1 / (N : ℝ))
    (hsupport : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 < rho n m → m ∈ F) :
    couplingMass N rho ≤ min 1 ((F.card : ℝ) / (N : ℝ)) :=
  le_min (couplingMass_le_one hN hleft)
    (couplingMass_le_target_capacity F hN hnonneg hright hsupport)

end CollatzConjecture.DyadicSourceCapacity

namespace CollatzConjecture.TwoTailNonvacuity

open Function FirstHitOddWords

/-- The actual odd-node path is `369 -> 277 -> 13`. -/
theorem three_sixty_nine_to_thirteen : FirstHitWord 13 369 [2, 6] := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    omega
  · exact .cons (y := 277) (by decide) (.cons (by decide) (.nil _))
  · intro j hj
    norm_num only [List.sum_cons, List.sum_nil] at hj
    interval_cases j <;> decide

/-- The actual odd-node path is `23 -> 35 -> 53`. -/
theorem twenty_three_to_fifty_three : FirstHitWord 53 23 [1, 1] := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    omega
  · exact .cons (y := 35) (by decide) (.cons (by decide) (.nil _))
  · intro j hj
    norm_num only [List.sum_cons, List.sum_nil] at hj
    interval_cases j <;> decide

theorem actual_two_tail_pair :
    ∃ (w : List ℕ) (a : ℕ), 4 ≤ a ∧
      FirstHitWord 13 369 (w ++ [2, a]) ∧ FirstHitWord 53 23 (w ++ [1, 1]) := by
  exact ⟨[], 6, by decide, three_sixty_nine_to_thirteen, twenty_three_to_fifty_three⟩

#print axioms three_sixty_nine_to_thirteen
#print axioms twenty_three_to_fifty_three
#print axioms actual_two_tail_pair

end CollatzConjecture.TwoTailNonvacuity

namespace CollatzConjecture.TwoTailCapacity

open Function Finset Filter
open scoped BigOperators
open FirstHitOddWords TwoTailShortClock FixedTarget23Counts DyadicSourceCapacity

/-- The entire two-tail grammar on the original positive sources, including
every initial dyadic lift, common positive-gap word, and edited gap at least four. -/
def OriginalTwoTail (n m : ℕ) : Prop :=
  ∃ d e U V : ℕ, ∃ w : List ℕ, ∃ a : ℕ,
    n = 2 ^ d * U ∧ m = 2 ^ e * V ∧ 4 ≤ a ∧
    FirstHitWord 13 U (w ++ [2, a]) ∧ FirstHitWord 53 V (w ++ [1, 1])

/-- The powers of two in the support definition are actual initial halving
steps of the shortcut map. -/
theorem shortcut_initial_dyadic (e V : ℕ) : shortcutStep^[e] (2 ^ e * V) = V := by
  have half (q : ℕ) : shortcutStep (2 * q) = q := by
    have heven : Even (2 * q) := ⟨q, by omega⟩
    simp [shortcutStep, heven]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 ^ (e + 1) * V = 2 * (2 ^ e * V) by ring,
      Function.iterate_succ_apply, half, ih]

/-- A physical finite pairing, normalized on the original source integers.
Both capacities and support are properties of the actual supplied weights. -/
structure Pairing (N : ℕ) where
  weight : ℕ → ℕ → ℝ
  nonneg : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ weight n m
  row_le : ∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, weight n m) ≤ 1 / (N : ℝ)
  col_le : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, weight n m) ≤ 1 / (N : ℝ)
  supported : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N,
    0 < weight n m → OriginalTwoTail n m

noncomputable def Pairing.mass {N : ℕ} (P : Pairing N) : ℝ :=
  couplingMass N P.weight

/-- The actual words, rather than a supplied clock restriction, force every
participating right original source into the short-clock dyadic lift set. -/
theorem original_right_mem_lift {N n m : ℕ} (hn : n ∈ Icc 1 N)
    (hm : m ∈ Icc 1 N) (hpair : OriginalTwoTail n m) :
    m ∈ liftSet N (shortSources N) := by
  classical
  obtain ⟨d, e, U, V, w, a, hnU, hmV, ha, hleft, hright⟩ := hpair
  have hU : 0 < U := by obtain ⟨k, hk⟩ := hleft.1; omega
  have hV : 0 < V := by obtain ⟨k, hk⟩ := hright.1; omega
  have hpU : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_pow d 2 (by decide)
  have hpV : 1 ≤ (2 : ℕ) ^ e := Nat.one_le_pow e 2 (by decide)
  have hUN : U ≤ N := by
    have h := (mem_Icc.mp hn).2
    rw [hnU] at h
    nlinarith
  have hVN : V ≤ N := by
    have h := (mem_Icc.mp hm).2
    rw [hmV] at h
    nlinarith
  have hshort : V ∈ shortSources N := by
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨hV, hVN⟩,
      two_tail_right_short_clock hleft hright ha hUN hVN⟩
  rw [hmV]
  exact mem_liftSet_of_dyadic hV hshort (by simpa only [← hmV] using (mem_Icc.mp hm).2)

/-- The original-source right support is power sparse, with the full initial
halving multiplicity accounted for. -/
theorem original_lift_card_le {N : ℕ} (hN : 1 ≤ N) :
    ((liftSet N (shortSources N)).card : ℝ) ≤
      24 * ((Nat.log2 N : ℝ) + 1) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hcard := liftSet_card_le N (shortSources N)
  have hcore := shortSources_card_le hN
  have hL : 0 ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) * ((shortSources N).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ((Nat.log2 N + 1 : ℕ) : ℝ) *
        (24 * ((Nat.log2 N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcore hL
    _ = _ := by push_cast; ring

theorem Pairing.mass_nonneg {N : ℕ} (P : Pairing N) : 0 ≤ P.mass := by
  exact sum_nonneg (fun n hn => sum_nonneg (fun m hm => P.nonneg n hn m hm))

/-- The exact three-quarter source-count saving gives a quarter-power mass
saving after division by the physical source normalization. -/
theorem Pairing.mass_le_quarter_strong {N : ℕ} (P : Pairing N) (hN : 1 ≤ N) :
    P.mass ≤ min 1
      (24 * ((Nat.log2 N : ℝ) + 1) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsupport : ∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N,
      0 < P.weight n m → m ∈ liftSet N (shortSources N) := by
    intro n hn m hm hp
    exact original_right_mem_lift hn hm (P.supported n hn m hm hp)
  have hone := couplingMass_le_one (show 0 < N by omega) P.row_le
  have hmass := couplingMass_le_target_capacity (liftSet N (shortSources N))
    (show 0 < N by omega) P.nonneg P.col_le hsupport
  have hratio : (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) =
      (N : ℝ) ^ (-1 / 4 : ℝ) := by
    calc
      _ = (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((3 / 4 : ℝ) - 1) := (Real.rpow_sub hNpos _ _).symm
      _ = _ := by norm_num
  apply le_min hone
  calc
    P.mass ≤ ((liftSet N (shortSources N)).card : ℝ) / (N : ℝ) := hmass
    _ ≤ (24 * ((Nat.log2 N : ℝ) + 1) ^ 2 * (N : ℝ) ^ (3 / 4 : ℝ)) /
        (N : ℝ) := div_le_div_of_nonneg_right (original_lift_card_le hN) hNpos.le
    _ = _ := by rw [mul_div_assoc, hratio]

/-- Pinned task envelope. It holds for every positive cutoff, stronger than
the requested cutoff `N ≥ 2^40`, for every actual finite supported pairing. -/
theorem Pairing.mass_le_quarter {N : ℕ} (P : Pairing N) (hN : 1 ≤ N) :
    P.mass ≤ min 1
      (200 * ((Nat.log2 N : ℝ) + 4) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ)) := by
  have hs := P.mass_le_quarter_strong hN
  apply le_min (hs.trans (min_le_left _ _))
  exact (hs.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_right (QuarterArithmetic.enlarge_prefactor (Nat.log2 N))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))

theorem Pairing.mass_le_pinned_envelope {N : ℕ} (P : Pairing N) (hN : 2 ^ 40 ≤ N) :
    P.mass ≤ min 1
      (200 * ((Nat.log2 N : ℝ) + 4) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ)) :=
  P.mass_le_quarter (by omega)

/-- Uniform vanishing for ANY cutoff-dependent family of actual pairings.
The pairings and common words may change arbitrarily with the cutoff. -/
theorem all_pairings_mass_tendsto_zero (P : ∀ N : ℕ, Pairing N) :
    Tendsto (fun N => (P N).mass) atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun N => (P N).mass_nonneg))
    ?_ QuarterArithmetic.quarter_mass_bound_tendsto
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact ((P N).mass_le_quarter hN).trans (min_le_right _ _)

/-- A single cutoff works simultaneously for all permitted pairings. -/
theorem uniform_mass_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ P : Pairing N, P.mass < ε := by
  have hev : ∀ᶠ N : ℕ in atTop,
      200 * ((Nat.log2 N : ℝ) + 4) ^ 2 * (N : ℝ) ^ (-1 / 4 : ℝ) < ε :=
    (tendsto_order.mp QuarterArithmetic.quarter_mass_bound_tendsto).2 ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max N0 1, ?_⟩
  intro N hN P
  have hNpos : 1 ≤ N := (le_max_right N0 1).trans hN
  exact (((P.mass_le_quarter hNpos).trans (min_le_right _ _))).trans_lt
    (hN0 N ((le_max_left N0 1).trans hN))

/-- The exact support is nonempty, and all initial dyadic lifts are allowed. -/
theorem actual_pair_all_dyadic (d e : ℕ) :
    OriginalTwoTail (2 ^ d * 369) (2 ^ e * 23) := by
  refine ⟨d, e, 369, 23, [], 6, rfl, rfl, by decide, ?_, ?_⟩
  · exact TwoTailNonvacuity.three_sixty_nine_to_thirteen
  · exact TwoTailNonvacuity.twenty_three_to_fifty_three

#print axioms original_right_mem_lift
#print axioms original_lift_card_le
#print axioms Pairing.mass_le_quarter_strong
#print axioms Pairing.mass_le_quarter
#print axioms Pairing.mass_le_pinned_envelope
#print axioms all_pairings_mass_tendsto_zero
#print axioms uniform_mass_vanishing
#print axioms shortcut_initial_dyadic
#print axioms actual_pair_all_dyadic

end CollatzConjecture.TwoTailCapacity
