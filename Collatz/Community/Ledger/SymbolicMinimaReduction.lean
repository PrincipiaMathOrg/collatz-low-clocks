import Collatz.Community.Ledger.Minimum169Population

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-!
Algebraic support for replacing the shape census in the source-conditional
170-minimum argument. The unimodular gap lemma is standard rational
approximation; the contribution is its five-stage application and marked-gap
consumer. Published rise and run-growth inputs remain external.

The final section verifies elementary parts of a proposed simple growth
potential. It does NOT claim its remaining Diophantine corner.
-/
namespace CollatzConjecture.SymbolicMinimaReduction

open Finset

/-- Every integer numerator is covered, with no convergent-only premise. -/
theorem unimodular_upper_gap
    (pu qu pl ql p K : ℤ) (l2 l3 : ℝ)
    (hqu : 0 < qu) (hql : 0 < ql)
    (hdet : pu * ql - pl * qu = 1)
    (hu : 0 < (pu : ℝ) * l2 - (qu : ℝ) * l3)
    (hl : (pl : ℝ) * l2 - (ql : ℝ) * l3 < 0)
    (hK : 0 < K) (hshort : K < qu + ql)
    (hgap : 0 < (p : ℝ) * l2 - (K : ℝ) * l3) :
    (pu : ℝ) * l2 - (qu : ℝ) * l3 ≤
      (p : ℝ) * l2 - (K : ℝ) * l3 := by
  let a : ℤ := p * ql - pl * K
  let b : ℤ := pu * K - p * qu
  have eqK : a * qu + b * ql = K := by
    dsimp [a, b]
    calc
      _ = K * (pu * ql - pl * qu) := by ring
      _ = K := by rw [hdet]; ring
  have eqp : a * pu + b * pl = p := by
    dsimp [a, b]
    calc
      _ = p * (pu * ql - pl * qu) := by ring
      _ = p := by rw [hdet]; ring
  have erK : (K : ℝ) = (a : ℝ) * qu + (b : ℝ) * ql := by
    exact_mod_cast eqK.symm
  have erp : (p : ℝ) = (a : ℝ) * pu + (b : ℝ) * pl := by
    exact_mod_cast eqp.symm
  have eg : (p : ℝ) * l2 - (K : ℝ) * l3 =
      (a : ℝ) * ((pu : ℝ) * l2 - (qu : ℝ) * l3) +
      (b : ℝ) * ((pl : ℝ) * l2 - (ql : ℝ) * l3) := by
    rw [erp, erK]
    ring
  have ha : 0 < a := by
    by_contra hna
    have ha0 : a ≤ 0 := le_of_not_gt hna
    have hb : 0 < b := by
      by_contra hnb
      have hb0 : b ≤ 0 := le_of_not_gt hnb
      have hnonpos : a * qu + b * ql ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha0 hqu.le)
          (mul_nonpos_of_nonpos_of_nonneg hb0 hql.le)
      omega
    have har : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have hneg : (a : ℝ) * ((pu : ℝ) * l2 - (qu : ℝ) * l3) +
        (b : ℝ) * ((pl : ℝ) * l2 - (ql : ℝ) * l3) < 0 :=
      add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg har hu.le)
        (mul_neg_of_pos_of_neg hbr hl)
    linarith
  by_contra hbad
  have hlt : (p : ℝ) * l2 - (K : ℝ) * l3 <
      (pu : ℝ) * l2 - (qu : ℝ) * l3 := lt_of_not_ge hbad
  have hb : 0 < b := by
    by_contra hnb
    have hb0 : b ≤ 0 := le_of_not_gt hnb
    have har : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hbr : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
    have hau := mul_le_mul_of_nonneg_right har hu.le
    have hbl := mul_nonneg_of_nonpos_of_nonpos hbr hl.le
    linarith
  have haq : qu ≤ a * qu := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hqu.le
  have hbq : ql ≤ b * ql := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) hql.le
  omega

theorem prefix_superadditive (f : ℕ → ℝ) (hf : Monotone f) (a b : ℕ) :
    (∑ j ∈ range a, f (j + 1)) + (∑ j ∈ range b, f (j + 1)) ≤
      ∑ j ∈ range (a + b), f (j + 1) := by
  rw [sum_range_add]
  exact add_le_add le_rfl
    (sum_le_sum (fun j _ => hf (show j + 1 ≤ a + j + 1 by omega)))

theorem collapse_marked_gaps (f : ℕ → ℝ) (hf : Monotone f) (gaps : List ℕ) :
    (gaps.map (fun g => ∑ j ∈ range g, f (j + 1))).sum ≤
      ∑ j ∈ range gaps.sum, f (j + 1) := by
  induction gaps with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (add_le_add le_rfl ih).trans (prefix_superadditive f hf a rest.sum)

theorem prefix_monotone (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ range a, f (j + 1)) ≤ ∑ j ∈ range b, f (j + 1) := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
  intro j _ _
  exact hf (j + 1)

theorem at_least_twenty_four_marks (m s : ℕ) (L : ℝ)
    (hm : m ≤ 169) (hs : s ≤ m)
    (hL : (23 : ℝ) + 146 / 512 < L)
    (hmass : L < (s : ℝ) + ((m - s : ℕ) : ℝ) / 512) : 24 ≤ s := by
  by_contra hbad
  have hs23 : s ≤ 23 := by omega
  have hmr : (m : ℝ) ≤ 169 := by exact_mod_cast hm
  have hsr : (s : ℝ) ≤ 23 := by exact_mod_cast hs23
  rw [Nat.cast_sub hs] at hmass
  linarith

noncomputable def markedEnvelope (j : ℕ) : ℝ :=
  if j < 114 then 50000000000
  else 100000000000 * ((13 : ℝ) / 9) ^ (j - 114)

theorem markedEnvelope_nonneg (j : ℕ) : 0 ≤ markedEnvelope j := by
  unfold markedEnvelope
  split_ifs <;> positivity

theorem markedEnvelope_monotone : Monotone markedEnvelope := by
  intro a b hab
  unfold markedEnvelope
  split_ifs with ha hb hb
  · rfl
  · have hp : (1 : ℝ) ≤ ((13 : ℝ) / 9) ^ (b - 114) :=
      one_le_pow₀ (by norm_num)
    linarith
  · omega
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem markedEnvelope_sum_145 :
    (∑ j ∈ range 145, markedEnvelope (j + 1)) =
      (113 : ℝ) * 50000000000 +
      225000000000 * (((13 : ℝ) / 9) ^ 32 - 1) := by
  have hs := sum_range_add (fun j => markedEnvelope (j + 1)) 113 32
  have hl : (∑ j ∈ range 113, markedEnvelope (j + 1)) =
      (113 : ℝ) * 50000000000 := by
    calc
      _ = ∑ j ∈ range 113, (50000000000 : ℝ) := by
        apply sum_congr rfl
        intro j hj
        unfold markedEnvelope
        rw [ite_eq_left (by have := mem_range.mp hj; omega)]
      _ = _ := by simp
  have hh : (∑ j ∈ range 32, markedEnvelope (113 + j + 1)) =
      100000000000 * ∑ j ∈ range 32, ((13 : ℝ) / 9) ^ j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold markedEnvelope
    rw [ite_eq_right (by omega)]
    congr 2
    omega
  have hg := geom_sum_mul ((13 : ℝ) / 9) 32
  rw [hl, hh] at hs
  norm_num only at hs
  linarith

theorem marked_gap_population_bound (s : ℕ) (gaps : List ℕ) (K : ℝ)
    (hs : s ≤ 169) (hgaps : gaps.sum ≤ 145)
    (hpopulation : K ≤ (80 : ℝ) * s +
      (gaps.map (fun g => ∑ j ∈ range g, markedEnvelope (j + 1))).sum) :
    K < 29019550808866289 := by
  have hc := collapse_marked_gaps markedEnvelope markedEnvelope_monotone gaps
  have hp := prefix_monotone markedEnvelope markedEnvelope_nonneg hgaps
  have hsr : (s : ℝ) ≤ 169 := by exact_mod_cast hs
  rw [markedEnvelope_sum_145] at hp
  have hn : (13520 : ℝ) + 113 * 50000000000 +
      225000000000 * (((13 : ℝ) / 9) ^ 32 - 1) < 29019550808866289 := by
    norm_num
  linarith

theorem five_determinants :
    (272519130235098249773351391 : ℤ) * 3473229337418774934657366 -
      5504938256213345873657899 * 171940427682738454384974395 = 1 ∧
    (325919355854421968365 : ℤ) * 7736332199829210068325 -
      12261796429850908150604 * 205632218873398596256 = 1 ∧
    (123139092617126647266 : ℤ) * 127940101513462006853 -
      202780263237295321099 * 77692117359936589403 = 1 ∧
    (43497921996957973433 : ℤ) * 50247984153525417450 -
      79641170620168673833 * 27444133206411171953 = 1 ∧
    (630118245525664765 : ℤ) * 4242721909926539673 -
      6724555128221608268 * 397560349370386783 = 1 := by norm_num

theorem five_budget_links :
    Minimum169Population.budget 83 <
      (171940427682738454384974395 + 3473229337418774934657366 : ℝ) ∧
    Minimum169Population.budget 111 <
      (205632218873398596256 + 7736332199829210068325 : ℝ) ∧
    Minimum169Population.budget 114 <
      (77692117359936589403 + 127940101513462006853 : ℝ) ∧
    Minimum169Population.budget 116 <
      (27444133206411171953 + 50247984153525417450 : ℝ) ∧
    (13520 : ℝ) + 113 * 50000000000 +
      225000000000 * (((13 : ℝ) / 9) ^ 32 - 1) <
      (397560349370386783 + 4242721909926539673 : ℝ) := by
  norm_num [Minimum169Population.budget]

noncomputable def rhinTail (G K : ℝ) : ℝ :=
  (K / G - 2) * Real.log 2 - Real.log 169 -
    (133 / 10 : ℝ) * ((46057 / 100000 : ℝ) + Real.log K)

/-- One global tail comparison, proved with log(x)<=x-1 rather than intervals. -/
theorem rhinTail_monotone_from (G K0 K : ℝ)
    (hG : 0 < G) (hK0 : 0 < K0) (hK : K0 ≤ K)
    (hslope : (133 / 10 : ℝ) * G ≤ K0 * Real.log 2) :
    rhinTail G K0 ≤ rhinTail G K := by
  have hKpos : 0 < K := lt_of_lt_of_le hK0 hK
  have hlog : Real.log K - Real.log K0 ≤ (K - K0) / K0 := by
    rw [← Real.log_div hKpos.ne' hK0.ne']
    calc
      Real.log (K / K0) ≤ K / K0 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hKpos hK0)
      _ = (K - K0) / K0 := by field_simp
  have hr : (133 / 10 : ℝ) / K0 ≤ Real.log 2 / G := by
    apply (div_le_div_iff₀ hK0 hG).mpr
    nlinarith
  have hp := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hK)
  have hl := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 133 / 10)
  have heq : rhinTail G K - rhinTail G K0 =
      Real.log 2 / G * (K - K0) -
        (133 / 10 : ℝ) * (Real.log K - Real.log K0) := by
    unfold rhinTail
    ring
  have hprod : (133 / 10 : ℝ) * ((K - K0) / K0) ≤
      Real.log 2 / G * (K - K0) := by
    calc
      _ = ((133 / 10 : ℝ) / K0) * (K - K0) := by ring
      _ ≤ _ := hp
  have hnonneg : 0 ≤ Real.log 2 / G * (K - K0) -
      (133 / 10 : ℝ) * (Real.log K - Real.log K0) :=
    sub_nonneg.mpr (hl.trans hprod)
  linarith

noncomputable def coarseGeometric : ℝ :=
  (5 / 3 : ℝ) * (((8 : ℝ) / 5) ^ 169 - 1)

theorem global_tail_numbers :
    0 < coarseGeometric ∧
    2 < (2 : ℝ) ^ 128 / coarseGeometric ∧
    (3288 : ℝ) < ((2 : ℝ) ^ 128 / coarseGeometric - 2) * (69 / 100) - 6 -
      (133 / 10) * (46057 / 100000 + 128 * (7 / 10)) ∧
    (133 / 10 : ℝ) * coarseGeometric < (2 : ℝ) ^ 128 * (69 / 100) := by
  norm_num [coarseGeometric]

noncomputable def potential (h k : ℝ) : ℝ := max h ((35 * h + 9 * k) / 40)

theorem potential_bounds (h k : ℝ) (hh : 0 ≤ h) (hk : k ≤ h) :
    h ≤ potential h k ∧ potential h k ≤ (11 / 10 : ℝ) * h := by
  constructor
  · exact le_max_left _ _
  · unfold potential
    apply max_le
    · linarith
    · linarith

theorem elementary_target_height (h k h' : ℝ)
    (hk : k ≤ h) (hstep : h' ≤ h + (3 / 5 : ℝ) * k) :
    h' ≤ (16 / 11 : ℝ) * potential h k := by
  have hc : (35 * h + 9 * k) / 40 ≤ potential h k := le_max_right _ _
  linarith

theorem potential_growth_of_target_rise_small (h k h' k' : ℝ)
    (hh : 0 ≤ h) (hk : k ≤ h) (hstep : h' ≤ h + (3 / 5 : ℝ) * k)
    (hsmall : k' ≤ (5 / 9 : ℝ) * h') :
    potential h' k' ≤ (291 / 200 : ℝ) * potential h k := by
  have heq : potential h' k' = h' := by
    unfold potential
    apply max_eq_left
    linarith
  rw [heq]
  have hg := elementary_target_height h k h' hk hstep
  have hp := (potential_bounds h k hh hk).1
  linarith

theorem potential_growth_of_source_rise_small (h k h' k' : ℝ)
    (hh' : 0 ≤ h') (hk' : k' ≤ h')
    (hstep : h' ≤ h + (3 / 5 : ℝ) * k)
    (hsmall : k ≤ (71 / 132 : ℝ) * h) :
    potential h' k' ≤ (291 / 200 : ℝ) * potential h k := by
  have htarget := (potential_bounds h' k' hh' hk').2
  have hsource : h ≤ potential h k := le_max_left _ _
  linarith

#print axioms unimodular_upper_gap
#print axioms prefix_superadditive
#print axioms collapse_marked_gaps
#print axioms prefix_monotone
#print axioms at_least_twenty_four_marks
#print axioms markedEnvelope_nonneg
#print axioms markedEnvelope_monotone
#print axioms markedEnvelope_sum_145
#print axioms marked_gap_population_bound
#print axioms five_determinants
#print axioms five_budget_links
#print axioms rhinTail_monotone_from
#print axioms global_tail_numbers
#print axioms potential_bounds
#print axioms elementary_target_height
#print axioms potential_growth_of_target_rise_small
#print axioms potential_growth_of_source_rise_small

end CollatzConjecture.SymbolicMinimaReduction
