import Mathlib
import Collatz.Community.Ledger.ForwardEditObstruction

/-!
# Unconditional source flux for all shallow odd histories

Every finite set of distinct ORIGINAL-source/high-target pairs, certified
by actual first-hit odd words of depth at most K after any initial dyadic
factor, has inverse-three-halves source mass at most
  16 (K+1) sqrt((3/2)^K / R),
where every target is at least R>=1. No source or target upper cutoff,
gap bound, initial halving bound, escape or analytic input is assumed.

The proof derives the unique odd core, the actual at-most-K+1 endpoint
multiplicity, shifted-height growth, and the positive-cutoff finite
p-series tail. At K<=floor(3 log2 R/2), the mass is at most
  32 (log2 R+1) R^(-1/20),
which vanishes uniformly over all supported finite sets and all source
coefficients in [0,1], along ALL natural cutoffs.

This proves a new source-tail estimate inspired by the written shallow
history flux discussion. It is not the different two-term word-pressure
formula, nor the unresolved deep-history signed-flux estimate or a proof
of either global Collatz obligation. Existing actual first-hit word APIs
and a small nonempty example are imported unchanged.
-/

namespace CollatzConjecture.ShallowWordGrowth

/-- Every positive division exponent bounds the shifted height multiplier
by `3/2`; this uses the actual affine relation. -/
theorem affine_step_shifted_growth {a U y : ℕ} (ha : 0 < a)
    (hstep : 2 ^ a * y = 3 * U + 1) :
    (y : ℝ) + 1 ≤ (3 / 2 : ℝ) * ((U : ℝ) + 1) := by
  have hpower : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hmul : 2 * y ≤ 3 * U + 1 := by
    simpa only [hstep] using Nat.mul_le_mul_right y hpower
  have hmulR : 2 * (y : ℝ) ≤ 3 * (U : ℝ) + 1 := by exact_mod_cast hmul
  linarith

/-- A complete actual word has at most the `3/2` shifted growth per odd step. -/
theorem affineWord_shifted_growth {w : List ℕ} {U y : ℕ}
    (hw : AffineWord w U y) (hpos : ∀ a ∈ w, 0 < a) :
    (y : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ w.length * ((U : ℝ) + 1) := by
  induction hw with
  | nil => simp
  | @cons a w U mid y hstep _ ih =>
    have htail := ih (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
    have hhead := affine_step_shifted_growth (hpos a (by simp)) hstep
    calc
      _ ≤ (3 / 2 : ℝ) ^ w.length * ((mid : ℝ) + 1) := htail
      _ ≤ (3 / 2 : ℝ) ^ w.length * ((3 / 2 : ℝ) * ((U : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hhead (by positivity)
      _ = (3 / 2 : ℝ) ^ (a :: w).length * ((U : ℝ) + 1) := by
        rw [List.length_cons, pow_succ]
        ring

/-- Initial halvings can only enlarge the original source relative to its
odd part, so the same depth bound applies to every dyadic lift. -/
theorem initial_dyadic_shifted_growth {w : List ℕ} {U y n d K : ℕ}
    (hw : AffineWord w U y) (hpos : ∀ a ∈ w, 0 < a)
    (hn : n = 2 ^ d * U) (hK : w.length ≤ K) :
    (y : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ K * ((n : ℝ) + 1) := by
  have hUn : U ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left U (by positivity)
  have hUnR : (U : ℝ) ≤ n := by exact_mod_cast hUn
  calc
    _ ≤ (3 / 2 : ℝ) ^ w.length * ((U : ℝ) + 1) := affineWord_shifted_growth hw hpos
    _ ≤ (3 / 2 : ℝ) ^ K * ((U : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hK)
        (by positivity)
    _ ≤ (3 / 2 : ℝ) ^ K * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Every source reaching a target at least `R` in at most `K` odd steps
lies above the stated physical cutoff. No escape or survival input is used. -/
theorem source_lower_bound {w : List ℕ} {U y n d K R : ℕ}
    (hw : AffineWord w U y) (hpos : ∀ a ∈ w, 0 < a)
    (hn : n = 2 ^ d * U) (hK : w.length ≤ K)
    (hRy : R ≤ y) (hU : 1 ≤ U) :
    (R : ℝ) / (2 * (3 / 2 : ℝ) ^ K) ≤ n := by
  have hgrowth := initial_dyadic_shifted_growth hw hpos hn hK
  have hRyR : (R : ℝ) ≤ y := by exact_mod_cast hRy
  have hUn : U ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left U (by positivity)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hU.trans hUn
  have hfinal : (y : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ K * (2 * (n : ℝ)) :=
    hgrowth.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (3 / 2 : ℝ) ^ K)).mpr
  nlinarith

theorem firstHitWord_source_lower_bound {w : List ℕ} {U y n d K R : ℕ}
    (hw : FirstHitOddWords.FirstHitWord y U w)
    (hn : n = 2 ^ d * U) (hK : w.length ≤ K) (hRy : R ≤ y) :
    (R : ℝ) / (2 * (3 / 2 : ℝ) ^ K) ≤ n :=
  source_lower_bound hw.2.2.2.1 hw.2.2.1 hn hK hRy hw.1.pos

#print axioms affineWord_shifted_growth
#print axioms initial_dyadic_shifted_growth
#print axioms source_lower_bound
#print axioms firstHitWord_source_lower_bound

end CollatzConjecture.ShallowWordGrowth

namespace CollatzConjecture.ShallowEndpointMultiplicity

open FirstHitOddWords

/-- Positive odd-step words from one source have the same endpoint at the same
odd depth. No common clock or prescribed endpoint is assumed. -/
theorem positive_affineWord_endpoint_unique_of_length
    {w v : List ℕ} {U y z : ℕ}
    (hw : AffineWord w U y) (hv : AffineWord v U z)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    (hy : Odd y) (hz : Odd z) (hlen : w.length = v.length) : y = z := by
  induction w generalizing U v with
  | nil =>
    have hvnil : v = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst v
    cases hw
    cases hv
    rfl
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      cases hw with
      | @cons _ _ _ next _ hstep htail =>
        cases hv with
        | @cons _ _ _ next' _ hstep' htail' =>
          have hwp' : ∀ c ∈ w, 0 < c := fun c hc => hwp c (List.mem_cons_of_mem _ hc)
          have hvp' : ∀ c ∈ v, 0 < c := fun c hc => hvp c (List.mem_cons_of_mem _ hc)
          obtain ⟨hab, hnext⟩ := odd_affine_step_unique
            (positive_affineWord_source_odd htail hwp' hy)
            (positive_affineWord_source_odd htail' hvp' hz) hstep hstep'
          subst b
          subst next'
          have hlen' : w.length = v.length := by
            simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
          exact ih htail htail' hwp' hvp' hlen'

/-- The odd core and its initial halving count are unique. -/
theorem dyadic_odd_factor_unique {d e U V : ℕ}
    (hU : Odd U) (hV : Odd V) (heq : 2 ^ d * U = 2 ^ e * V) :
    d = e ∧ U = V := by
  induction d generalizing e with
  | zero =>
    cases e with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ e =>
      simp only [pow_zero, one_mul] at heq
      have hEven : Even U := by
        refine ⟨2 ^ e * V, ?_⟩
        rw [heq, pow_succ]
        ring
      exact ((Nat.not_even_iff_odd.mpr hU) hEven).elim
  | succ d ih =>
    cases e with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      have hEven : Even V := by
        refine ⟨2 ^ d * U, ?_⟩
        rw [← heq, pow_succ]
        ring
      exact ((Nat.not_even_iff_odd.mpr hV) hEven).elim
    | succ e =>
      have hmul : 2 * (2 ^ d * U) = 2 * (2 ^ e * V) := by
        simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using heq
      have hrest := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2 : ℕ)) hmul
      obtain ⟨hde, hUV⟩ := ih hrest
      exact ⟨congrArg Nat.succ hde, hUV⟩

/-- Actual shallow history from the odd core of the ORIGINAL positive source. -/
def ShallowPair (K n y : ℕ) : Prop :=
  ∃ d U w, n = 2 ^ d * U ∧ FirstHitWord y U w ∧ w.length ≤ K

theorem source_pos {K n y : ℕ} (h : ShallowPair K n y) : 0 < n := by
  obtain ⟨d, U, w, hn, hw, _⟩ := h
  rw [hn]
  exact Nat.mul_pos (by positivity) hw.1.pos

theorem target_pos {K n y : ℕ} (h : ShallowPair K n y) : 0 < y := by
  obtain ⟨_, _, _, _, hw, _⟩ := h
  exact hw.2.1.pos

/-- For a fixed original source, actual shallow endpoints inject into their
odd depth. The initial dyadic lift and all positive gap sizes are unrestricted. -/
theorem targets_card_le (Y : Finset ℕ) (n K : ℕ)
    (hY : ∀ y ∈ Y, ShallowPair K n y) : Y.card ≤ K + 1 := by
  classical
  have witnesses (y : Y) :
      ∃ d U w, n = 2 ^ d * U ∧ FirstHitWord (y : ℕ) U w ∧ w.length ≤ K :=
    hY y y.property
  choose d U word hn hw hlen using witnesses
  let depth : Y → Fin (K + 1) := fun y => ⟨(word y).length, by have := hlen y; omega⟩
  have hinj : Function.Injective depth := by
    intro y z he
    have hcore : U y = U z :=
      (dyadic_odd_factor_unique (hw y).1 (hw z).1 ((hn y).symm.trans (hn z))).2
    have hzword : AffineWord (word z) (U y) (z : ℕ) := by
      rw [hcore]
      exact (hw z).2.2.2.1
    have hlength : (word y).length = (word z).length := congrArg Fin.val he
    have htarget : (y : ℕ) = (z : ℕ) :=
      positive_affineWord_endpoint_unique_of_length (hw y).2.2.2.1 hzword
        (hw y).2.2.1 (hw z).2.2.1 (hw y).2.1 (hw z).2.1 hlength
    exact Subtype.ext htarget
  have hcard := Fintype.card_le_of_injective depth hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

#print axioms positive_affineWord_endpoint_unique_of_length
#print axioms dyadic_odd_factor_unique
#print axioms source_pos
#print axioms target_pos
#print axioms targets_card_le

end CollatzConjecture.ShallowEndpointMultiplicity

namespace CollatzConjecture.ShallowWordTail

open scoped BigOperators

theorem interval_tail_le {A M : ℕ} (hA : 1 ≤ A) (hAM : A ≤ M) :
    (∑ n ∈ Finset.Icc A M, (n : ℝ) ^ (-3 / 2 : ℝ)) ≤
      3 * (A : ℝ) ^ (-1 / 2 : ℝ) := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAone : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAMreal : (A : ℝ) ≤ M := by exact_mod_cast hAM
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Set.Icc (A : ℝ) M) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hApos.trans_le hx.1) hxy (by norm_num)
  have hsum := hanti.sum_le_integral_Ico hAM
  have hzero : (0 : ℝ) ∉ Set.uIcc (A : ℝ) M := by
    rw [Set.uIcc_of_le hAMreal]
    simp only [Set.mem_Icc, not_and]
    intro hh
    linarith
  have heval : (∫ x in (A : ℝ)..(M : ℝ), x ^ (-3 / 2 : ℝ)) =
      2 * ((A : ℝ) ^ (-1 / 2 : ℝ) - (M : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    norm_num
    ring
  have hset : Finset.Icc A M = insert A (Finset.Icc (A + 1) M) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplit : (∑ n ∈ Finset.Icc A M, (n : ℝ) ^ (-3 / 2 : ℝ)) =
      (A : ℝ) ^ (-3 / 2 : ℝ) +
        ∑ n ∈ Finset.Ico A M, ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [hset, Finset.sum_insert (by simp)]
    congr 1
    symm
    simpa only [Finset.Ico_add_one_right_eq_Icc] using
      (Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (-3 / 2 : ℝ)) A M 1)
  have hfirst : (A : ℝ) ^ (-3 / 2 : ℝ) ≤ (A : ℝ) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hAone (by norm_num)
  have hlast : 0 ≤ (M : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  rw [hsplit]
  rw [heval] at hsum
  nlinarith

/-- A uniform finite p-series tail bound, with no interval or density
assumption on the selected natural sources. -/
theorem finite_tail_le (S : Finset ℕ) {A : ℕ} (hA : 1 ≤ A)
    (hS : ∀ n ∈ S, A ≤ n) :
    (∑ n ∈ S, (n : ℝ) ^ (-3 / 2 : ℝ)) ≤
      3 * (A : ℝ) ^ (-1 / 2 : ℝ) := by
  let M := max A (S.sup id)
  have hsub : S ⊆ Finset.Icc A M := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hS n hn,
      (Finset.le_sup (f := id) hn).trans (le_max_right A (S.sup id))⟩
  calc
    _ ≤ ∑ n ∈ Finset.Icc A M, (n : ℝ) ^ (-3 / 2 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    _ ≤ _ := interval_tail_le hA (le_max_left A (S.sup id))

/-- The same bound at a real lower cutoff, useful for height-ratio cutoffs. -/
theorem finite_tail_real_le (S : Finset ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hS : ∀ n ∈ S, A ≤ n) :
    (∑ n ∈ S, (n : ℝ) ^ (-3 / 2 : ℝ)) ≤ 3 * A ^ (-1 / 2 : ℝ) := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hceil : 1 ≤ ⌈A⌉₊ := by have := Nat.ceil_pos.mpr hApos; omega
  have hSc : ∀ n ∈ S, ⌈A⌉₊ ≤ n := by
    intro n hn
    exact Nat.ceil_le.mpr (hS n hn)
  have hp := Real.rpow_le_rpow_of_nonpos hApos (Nat.le_ceil A)
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  exact (finite_tail_le S hceil hSc).trans (mul_le_mul_of_nonneg_left hp (by norm_num))

#print axioms finite_tail_le
#print axioms finite_tail_real_le

end CollatzConjecture.ShallowWordTail

namespace CollatzConjecture.ShallowDepthEnvelope

open Filter

/-- Maximal odd-step growth remains a strict subpower of the cutoff in the
full growing-depth range. -/
theorem growth_le {R K : ℕ} (hR : 1 ≤ R)
    (hK : K ≤ (3 * Nat.log2 R) / 2) :
    (3 / 2 : ℝ) ^ K ≤ (R : ℝ) ^ (9 / 10 : ℝ) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum := Real.log_lt_log (by norm_num : (0 : ℝ) < (3 / 2 : ℝ) ^ 5)
    (by norm_num : (3 / 2 : ℝ) ^ 5 < 2 ^ 3)
  rw [Real.log_pow, Real.log_pow] at hnum
  norm_num only [Nat.cast_ofNat] at hnum
  have hratio : Real.log (3 / 2) ≤ (3 / 5 : ℝ) * Real.log 2 := by linarith
  have hL : (Nat.log2 R : ℝ) * Real.log 2 ≤ Real.log R := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log2 R)
      (by exact_mod_cast Nat.log2_self_le (show R ≠ 0 by omega) :
        (2 : ℝ) ^ Nat.log2 R ≤ R)
    rwa [Real.log_pow] at hh
  have hKreal : (K : ℝ) ≤ (3 / 2 : ℝ) * (Nat.log2 R : ℝ) := by
    have hh : 2 * K ≤ 3 * Nat.log2 R := by omega
    have hhR : 2 * (K : ℝ) ≤ 3 * (Nat.log2 R : ℝ) := by exact_mod_cast hh
    linarith
  have hKa := mul_le_mul_of_nonneg_right hKreal hlog2.le
  have hKb := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hKlog : (K : ℝ) * Real.log 2 ≤ (3 / 2 : ℝ) * Real.log R := by nlinarith
  have hr := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg K)
  have hk := mul_le_mul_of_nonneg_left hKlog (by norm_num : (0 : ℝ) ≤ 3 / 5)
  apply (Real.log_le_log_iff (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ K)
    (Real.rpow_pos_of_pos hRpos _)).mp
  rw [Real.log_pow, Real.log_rpow hRpos]
  nlinarith

theorem normalized_growth_sqrt_le {R K : ℕ} (hR : 1 ≤ R)
    (hK : K ≤ (3 * Nat.log2 R) / 2) :
    (((3 / 2 : ℝ) ^ K / (R : ℝ)) ^ (1 / 2 : ℝ)) ≤
      (R : ℝ) ^ (-1 / 20 : ℝ) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hg := growth_le hR hK
  have hratio : (3 / 2 : ℝ) ^ K / (R : ℝ) ≤ (R : ℝ) ^ (-1 / 10 : ℝ) := by
    calc
      _ ≤ (R : ℝ) ^ (9 / 10 : ℝ) / (R : ℝ) := div_le_div_of_nonneg_right hg hRpos.le
      _ = _ := by
        rw [show (-1 / 10 : ℝ) = 9 / 10 - 1 by ring,
          Real.rpow_sub hRpos, Real.rpow_one]
  have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ K / R)
    hratio (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul hRpos.le] at hh
  norm_num at hh
  simpa only [neg_div] using hh

theorem envelope_le_const {R K : ℕ} {C : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hK : K ≤ (3 * Nat.log2 R) / 2) :
    C * ((K : ℝ) + 1) * (((3 / 2 : ℝ) ^ K / (R : ℝ)) ^ (1 / 2 : ℝ)) ≤
      (2 * C) * ((Nat.log2 R : ℝ) + 1) * (R : ℝ) ^ (-1 / 20 : ℝ) := by
  have hdepthNat : K + 1 ≤ 2 * (Nat.log2 R + 1) := by omega
  have hdepth : (K : ℝ) + 1 ≤ 2 * ((Nat.log2 R : ℝ) + 1) := by exact_mod_cast hdepthNat
  have hh := mul_le_mul hdepth (normalized_growth_sqrt_le hR hK)
    (by positivity : (0 : ℝ) ≤ ((3 / 2 : ℝ) ^ K / (R : ℝ)) ^ (1 / 2 : ℝ))
    (by positivity : (0 : ℝ) ≤ 2 * ((Nat.log2 R : ℝ) + 1))
  have hm := mul_le_mul_of_nonneg_left hh hC
  convert hm using 1 <;> ring

theorem envelope_le {R K : ℕ} (hR : 1 ≤ R)
    (hK : K ≤ (3 * Nat.log2 R) / 2) :
    16 * ((K : ℝ) + 1) * (((3 / 2 : ℝ) ^ K / (R : ℝ)) ^ (1 / 2 : ℝ)) ≤
      32 * ((Nat.log2 R : ℝ) + 1) * (R : ℝ) ^ (-1 / 20 : ℝ) := by
  simpa only [show (2 * (16 : ℝ)) = 32 from by norm_num] using
    envelope_le_const (by norm_num : (0 : ℝ) ≤ 16) hR hK

theorem log_mul_decay_tendsto :
    Tendsto (fun R : ℕ => Real.log (R : ℝ) * (R : ℝ) ^ (-1 / 20 : ℝ))
      atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 20 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero
  have hnat := hreal.comp tendsto_natCast_atTop_atTop
  convert hnat using 1
  ext R
  simp only [Function.comp_apply, show (-1 / 20 : ℝ) = -(1 / 20 : ℝ) by ring,
    Real.rpow_neg (Nat.cast_nonneg R), div_eq_mul_inv]

theorem log2_add_one_le {R : ℕ} (hR : 2 ≤ R) :
    (Nat.log2 R : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log R := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log 2 ≤ Real.log R :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hR)
  have hlogb : (Nat.log2 R : ℝ) ≤ Real.log R / Real.log 2 := Real.log2_le_logb R
  have hn := (le_div_iff₀ hlog2).mp hlogb
  have hh := (le_div_iff₀ hlog2).mpr
    (show ((Nat.log2 R : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log R by nlinarith)
  convert hh using 1; ring

/-- The final envelope tends to zero along all natural cutoffs. -/
theorem envelope_tendsto :
    Tendsto (fun R : ℕ =>
      32 * ((Nat.log2 R : ℝ) + 1) * (R : ℝ) ^ (-1 / 20 : ℝ))
      atTop (nhds 0) := by
  have hm : Tendsto (fun R : ℕ =>
      (64 / Real.log 2) * (Real.log (R : ℝ) * (R : ℝ) ^ (-1 / 20 : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul log_mul_decay_tendsto
  apply squeeze_zero' (Filter.Eventually.of_forall (fun R => by positivity)) ?_ hm
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with R hR
  have hh := mul_le_mul_of_nonneg_right (log2_add_one_le hR)
    (Real.rpow_nonneg (Nat.cast_nonneg R) (-1 / 20 : ℝ))
  have hc := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 32)
  convert hc using 1 <;> ring

#print axioms growth_le
#print axioms envelope_le
#print axioms envelope_tendsto

end CollatzConjecture.ShallowDepthEnvelope

namespace CollatzConjecture.ShallowPhysicalFlux

open Finset Filter ShallowEndpointMultiplicity ShallowWordGrowth
open scoped BigOperators

/-- A finite set of ORIGINAL-source/high-target pairs. There is no source
cutoff, target upper cutoff, gap bound, or initial halving bound. -/
def Supported (R K : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ F, ShallowPair K p.1 p.2 ∧ R ≤ p.2

noncomputable def flux (F : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ F, (p.1 : ℝ) ^ (-3 / 2 : ℝ)

/-- The proved natural-tail estimate applies at every POSITIVE real cutoff,
even below one, by taking its positive natural ceiling. -/
theorem finite_tail_positive (S : Finset ℕ) {A : ℝ} (hA : 0 < A)
    (hS : ∀ n ∈ S, A ≤ n) :
    (∑ n ∈ S, (n : ℝ) ^ (-3 / 2 : ℝ)) ≤ 3 * A ^ (-1 / 2 : ℝ) := by
  have hceil : 1 ≤ ⌈A⌉₊ := Nat.ceil_pos.mpr hA
  have hSc : ∀ n ∈ S, ⌈A⌉₊ ≤ n := fun n hn => Nat.ceil_le.mpr (hS n hn)
  have hp := Real.rpow_le_rpow_of_nonpos hA (Nat.le_ceil A)
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  exact (ShallowWordTail.finite_tail_le S hceil hSc).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))

/-- The physical pair sum is charged to original sources with the actual
endpoint multiplicity, rather than a multiplicity assumed as an input. -/
theorem flux_le_source_tail {R K : ℕ} {F : Finset (ℕ × ℕ)}
    (hF : Supported R K F) :
    flux F ≤ ((K : ℝ) + 1) * ∑ n ∈ F.image Prod.fst, (n : ℝ) ^ (-3 / 2 : ℝ) := by
  classical
  let S := F.image Prod.fst
  have hmap : ∀ p ∈ F, p.1 ∈ S := fun p hp => mem_image_of_mem Prod.fst hp
  have hfibre (n : ℕ) : (F.filter (fun p => p.1 = n)).card ≤ K + 1 := by
    let Q := F.filter (fun p => p.1 = n)
    let Y := Q.image Prod.snd
    have hY : ∀ y ∈ Y, ShallowPair K n y := by
      intro y hy
      obtain ⟨p, hp, hpy⟩ := mem_image.mp hy
      obtain ⟨hpF, hpn⟩ := mem_filter.mp hp
      simpa only [hpn, hpy] using (hF p hpF).1
    have hinj : Set.InjOn Prod.snd (Q : Set (ℕ × ℕ)) := by
      intro p hp q hq hy
      have hpn := (mem_filter.mp hp).2
      have hqn := (mem_filter.mp hq).2
      exact Prod.ext (hpn.trans hqn.symm) hy
    calc
      Q.card = Y.card := (card_image_iff.mpr hinj).symm
      _ ≤ K + 1 := targets_card_le Y n K hY
  have hsum (n : ℕ) :
      (∑ p ∈ F.filter (fun p => p.1 = n), (p.1 : ℝ) ^ (-3 / 2 : ℝ)) =
        ((F.filter (fun p => p.1 = n)).card : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    calc
      _ = ∑ _p ∈ F.filter (fun p => p.1 = n), (n : ℝ) ^ (-3 / 2 : ℝ) := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = _ := by simp
  calc
    flux F = ∑ n ∈ S, ∑ p ∈ F.filter (fun p => p.1 = n),
        (p.1 : ℝ) ^ (-3 / 2 : ℝ) := (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ n ∈ S, ((F.filter (fun p => p.1 = n)).card : ℝ) *
        (n : ℝ) ^ (-3 / 2 : ℝ) := sum_congr rfl (fun n _ => hsum n)
    _ ≤ ∑ n ∈ S, ((K : ℝ) + 1) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfibre n) (by positivity)
    _ = _ := (mul_sum _ _ _).symm

/-- The complete physical estimate, uniform over every finite set of actual
source/target pairs. Its only restrictions are target height and odd depth. -/
theorem flux_le {R K : ℕ} {F : Finset (ℕ × ℕ)} (hR : 1 ≤ R)
    (hF : Supported R K F) :
    flux F ≤ 16 * ((K : ℝ) + 1) *
      ((3 / 2 : ℝ) ^ K / (R : ℝ)) ^ (1 / 2 : ℝ) := by
  classical
  let A : ℝ := (3 / 2 : ℝ) ^ K
  let cutoff : ℝ := (R : ℝ) / (2 * A)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < cutoff := div_pos hRpos (by positivity)
  have hsource : ∀ n ∈ F.image Prod.fst, cutoff ≤ n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    obtain ⟨d, U, w, hnU, hw, hK⟩ := (hF p hp).1
    exact firstHitWord_source_lower_bound hw hnU hK (hF p hp).2
  have htail := finite_tail_positive (F.image Prod.fst) hc hsource
  have hratio : cutoff ^ (-1 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (A / (R : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hc.le]
    rw [← Real.inv_rpow hc.le]
    have hi : cutoff⁻¹ = 2 * (A / (R : ℝ)) := by dsimp [cutoff]; field_simp
    rw [hi, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hA.le hRpos.le)]
  have hroot2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcoef : 3 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 16 := by linarith
  calc
    flux F ≤ ((K : ℝ) + 1) * ∑ n ∈ F.image Prod.fst,
        (n : ℝ) ^ (-3 / 2 : ℝ) := flux_le_source_tail hF
    _ ≤ ((K : ℝ) + 1) * (3 * cutoff ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (3 * (2 : ℝ) ^ (1 / 2 : ℝ)) * ((K : ℝ) + 1) *
        (A / (R : ℝ)) ^ (1 / 2 : ℝ) := by rw [hratio]; ring
    _ ≤ 16 * ((K : ℝ) + 1) * (A / (R : ℝ)) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)

/-- Any survival, pruning, or other coefficient between zero and one can be
inserted into the actual source sum without changing the upper bound. -/
theorem weighted_flux_le {R K : ℕ} {F : Finset (ℕ × ℕ)} (hR : 1 ≤ R)
    (hF : Supported R K F) (b : ℕ × ℕ → ℝ)
    (hb : ∀ p ∈ F, 0 ≤ b p ∧ b p ≤ 1) :
    (∑ p ∈ F, b p * (p.1 : ℝ) ^ (-3 / 2 : ℝ)) ≤
      16 * ((K : ℝ) + 1) * ((3 / 2 : ℝ) ^ K / (R : ℝ)) ^ (1 / 2 : ℝ) := by
  apply le_trans _ (flux_le hR hF)
  exact sum_le_sum (fun p hp => mul_le_of_le_one_left (by positivity) (hb p hp).2)

theorem actual_example_all_dyadic (d : ℕ) : ShallowPair 1 (2 ^ d * 3) 5 :=
  ⟨d, 3, [1], rfl, ForwardEditExamples.three_to_five, by simp⟩

/-- The complete actual-source estimate at a growing depth of one and a
half binary ranks, with no target or source upper bound. -/
theorem flux_le_growing_envelope {R K : ℕ} {F : Finset (ℕ × ℕ)} (hR : 1 ≤ R)
    (hK : K ≤ (3 * Nat.log2 R) / 2) (hF : Supported R K F) :
    flux F ≤ 32 * ((Nat.log2 R : ℝ) + 1) * (R : ℝ) ^ (-1 / 20 : ℝ) :=
  (flux_le hR hF).trans (ShallowDepthEnvelope.envelope_le hR hK)

/-- A common cutoff works for every depth budget and every finite set of
actual physical pairs in the full permitted growing-depth range. -/
theorem uniform_growing_flux_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ R0 : ℕ, ∀ R ≥ R0, ∀ K ≤ (3 * Nat.log2 R) / 2,
      ∀ F : Finset (ℕ × ℕ), Supported R K F → flux F < ε := by
  have hev : ∀ᶠ R : ℕ in atTop,
      32 * ((Nat.log2 R : ℝ) + 1) * (R : ℝ) ^ (-1 / 20 : ℝ) < ε :=
    (tendsto_order.mp ShallowDepthEnvelope.envelope_tendsto).2 ε hε
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp hev
  refine ⟨max R0 1, ?_⟩
  intro R hR K hK F hF
  have hRpos : 1 ≤ R := (le_max_right R0 1).trans hR
  exact (flux_le_growing_envelope hRpos hK hF).trans_lt
    (hR0 R ((le_max_left R0 1).trans hR))

theorem weighted_growing_flux_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ R0 : ℕ, ∀ R ≥ R0, ∀ K ≤ (3 * Nat.log2 R) / 2,
      ∀ F : Finset (ℕ × ℕ), Supported R K F →
      ∀ b : ℕ × ℕ → ℝ, (∀ p ∈ F, 0 ≤ b p ∧ b p ≤ 1) →
        (∑ p ∈ F, b p * (p.1 : ℝ) ^ (-3 / 2 : ℝ)) < ε := by
  obtain ⟨R0, hR0⟩ := uniform_growing_flux_vanishing hε
  refine ⟨R0, ?_⟩
  intro R hR K hK F hF b hb
  have hsum : (∑ p ∈ F, b p * (p.1 : ℝ) ^ (-3 / 2 : ℝ)) ≤ flux F :=
    sum_le_sum (fun p hp => mul_le_of_le_one_left (by positivity) (hb p hp).2)
  exact hsum.trans_lt (hR0 R hR K hK F hF)

#print axioms finite_tail_positive
#print axioms flux_le_source_tail
#print axioms flux_le
#print axioms weighted_flux_le
#print axioms actual_example_all_dyadic
#print axioms flux_le_growing_envelope
#print axioms uniform_growing_flux_vanishing
#print axioms weighted_growing_flux_vanishing

end CollatzConjecture.ShallowPhysicalFlux
