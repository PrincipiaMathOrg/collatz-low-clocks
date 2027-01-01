import Collatz.Community.Ledger.PacketDiagonal

/-!
# No loss at the real place (anton, n-0cc5c6763d §3, equation (5))

Mathematics: anton (n-0cc5c6763d, §3 "No loss at the real place"), checked by
joshuaalsalihi (n-e761b10615). Lean: lean-183.

Along an ultrafilter `F` on `ℕ` and a scale `L n → ∞`, let `U i n = 2^{α i n} 3^{β i n}`
(`i ∈ ι`, finite) be `{2,3}`-units with exponents `O(L)` which are **linearly independent as
germs** along `F` (no fixed nontrivial rational relation holds eventually). Then a fixed
combination `∑ c_i U_i` with nonzero integer coefficients loses no exponential factor at
the real place: for every `δ > 0` and every `i₀`, eventually
`|∑ c_i U_i(n)| > e^{-δ L n} |c_{i₀} U_{i₀}(n)|`.

Proof: one application of `SubspaceHyp` (Schlickewei's Subspace Theorem over `ℚ`, an
explicit hypothesis, NOT an axiom). Keep all coordinates `x_i = c_i U_i`; at the real place
replace the coordinate `i₀` by the sum. The product over `{∞,2,3}` of the forms is
`(|∑|/|x_{i₀}|) ∏_i |x_i|_∞ |x_i|_2 |x_i|_3 ≤ e^{-δL} ∏|c_i|` (product formula for the
units), while `Hbig(x) ≤ e^{O(L)}`. Subspace gives finitely many hyperplanes; one of them
holds eventually along the ultrafilter, contradicting independence.

This replaces anton's two-step proof (minimal exact relation, then loss) in our setting: the
germ families to which it is applied are chosen linearly independent in advance, so the
exact-relation step is not needed.

Imports only `PacketDiagonal` (for `SubspaceHyp`, `Hbig`, `u23`, `pn2`, `pn3`, `pnq`,
`ht_u23`). No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter Topology
open scoped BigOperators

namespace PacketWindow
namespace Price

open Setup

theorem abs_u23_mul_pn (a b : ℤ) :
    |((u23 a b : ℚ) : ℝ)| * (((padicNorm 2 (u23 a b)) : ℚ) : ℝ) *
      (((padicNorm 3 (u23 a b)) : ℚ) : ℝ) = 1 := by
  rw [pn2, pn3, u23_cast, abs_of_pos (by positivity)]
  push_cast
  rw [zpow_neg, zpow_neg]
  field_simp

theorem pn_int_le (p : ℕ) [Fact p.Prime] (z : ℤ) : (((padicNorm p (z : ℚ)) : ℚ) : ℝ) ≤ 1 := by
  exact_mod_cast padicNorm.of_int z

theorem pn_nonneg' (p : ℕ) (q : ℚ) : (0 : ℝ) ≤ (((padicNorm p q) : ℚ) : ℝ) := by
  exact_mod_cast padicNorm.nonneg q

/-- `max 1 |x| ≤ max 1 |c| · e^{|a| + 2|b|}` for `x = c · 2^a 3^b`. -/
theorem max_abs_le (c : ℤ) (a b : ℤ) :
    max 1 |(((c : ℚ) * u23 a b : ℚ) : ℝ)| ≤
      max 1 |(c : ℝ)| * Real.exp (|(a : ℝ)| + 2 * |(b : ℝ)|) := by
  have hu : |((u23 a b : ℚ) : ℝ)| ≤ Real.exp (|(a : ℝ)| + 2 * |(b : ℝ)|) :=
    (abs_le_ht _).trans (ht_u23 a b)
  have h1 : 1 ≤ Real.exp (|(a : ℝ)| + 2 * |(b : ℝ)|) := Real.one_le_exp (by positivity)
  have hc : (1 : ℝ) ≤ max 1 |(c : ℝ)| := le_max_left _ _
  apply max_le
  · nlinarith
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) hu (abs_nonneg _) (by positivity)

theorem two_zpow_neg_le (a : ℤ) : (2 : ℝ) ^ (-a) ≤ Real.exp |(a : ℝ)| := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  push_cast
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have := neg_abs_le (a : ℝ)
  nlinarith [abs_nonneg (a : ℝ), le_abs_self (a : ℝ), neg_le_abs (a : ℝ)]

theorem three_zpow_neg_le (b : ℤ) : (3 : ℝ) ^ (-b) ≤ Real.exp (2 * |(b : ℝ)|) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  push_cast
  have h2 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith [abs_nonneg (b : ℝ), le_abs_self (b : ℝ), neg_le_abs (b : ℝ)]

/-- From a finite set of candidate relations holding pointwise eventually, one relation
holds eventually (ultrafilter). -/
theorem exists_eventually_of_finset {α β : Type} (F : Ultrafilter α) (Λ : Finset β)
    (P : β → α → Prop) (h : ∀ᶠ n in (F : Filter α), ∃ l ∈ Λ, P l n) :
    ∃ l ∈ Λ, ∀ᶠ n in (F : Filter α), P l n := by
  by_contra hcon
  push_neg at hcon
  have : ∀ᶠ n in (F : Filter α), ∀ l ∈ Λ, ¬ P l n :=
    (Finset.eventually_all Λ).mpr fun l hl => hcon l hl
  obtain ⟨n, hn1, hn2⟩ := (h.and this).exists
  obtain ⟨l, hl, hP⟩ := hn1
  exact hn2 l hl hP

/-- **No loss at the real place** (anton's (5), for germ-independent `{2,3}`-units).
Relative to `SubspaceHyp`. -/
theorem noLoss (hsub : SubspaceHyp) (F : Ultrafilter ℕ) {L : ℕ → ℝ}
    (hL : Tendsto L (F : Filter ℕ) atTop)
    {ι : Type} [Fintype ι] [DecidableEq ι] (α β : ι → ℕ → ℤ) (K : ℝ)
    (hK : ∀ᶠ n in (F : Filter ℕ), ∀ i, |(α i n : ℝ)| ≤ K * L n ∧ |(β i n : ℝ)| ≤ K * L n)
    (hind : ∀ c : ι → ℚ,
      (∀ᶠ n in (F : Filter ℕ), ∑ i, c i * u23 (α i n) (β i n) = 0) → c = 0)
    (c : ι → ℤ) (hc : ∀ i, c i ≠ 0) (i₀ : ι) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in (F : Filter ℕ),
      Real.exp (-(δ * L n)) * |(((c i₀ : ℚ) * u23 (α i₀ n) (β i₀ n) : ℚ) : ℝ)| <
        |((∑ i, (c i : ℚ) * u23 (α i n) (β i n) : ℚ) : ℝ)| := by
  classical
  by_contra hcon
  have hbad := Ultrafilter.eventually_not.mpr hcon
  simp only [not_lt] at hbad
  set x : ℕ → ι → ℚ := fun n i => (c i : ℚ) * u23 (α i n) (β i n) with hx
  have hL0 : ∀ᶠ n in (F : Filter ℕ), 0 ≤ L n := hL.eventually (eventually_ge_atTop 0)
  have hxne : ∀ n i, x n i ≠ 0 := fun n i =>
    mul_ne_zero (by exact_mod_cast hc i) (u23_ne _ _)
  by_cases hcard : Fintype.card ι < 2
  · -- one coordinate: the sum is the single term
    have hsub1 : Subsingleton ι := by
      rw [← Fintype.card_le_one_iff_subsingleton]; omega
    have hsum : ∀ n, ∑ i, x n i = x n i₀ := fun n => by
      rw [Fintype.sum_eq_single i₀ (fun i hi => absurd (Subsingleton.elim i i₀) hi)]
    have hev : ∀ᶠ n in (F : Filter ℕ), Real.exp (-(δ * L n)) < 1 := by
      filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
      exact (Real.exp_lt_exp.mpr (by nlinarith)).trans_eq Real.exp_zero
    obtain ⟨n, h1, h2⟩ := (hbad.and hev).exists
    have hs : ∑ i, (c i : ℚ) * u23 (α i n) (β i n) = (c i₀ : ℚ) * u23 (α i₀ n) (β i₀ n) :=
      hsum n
    rw [hs] at h1
    have h1' : |((x n i₀ : ℚ) : ℝ)| ≤ Real.exp (-(δ * L n)) * |((x n i₀ : ℚ) : ℝ)| := h1
    have hpos : 0 < |((x n i₀ : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hxne n i₀)
    nlinarith
  push_neg at hcard
  -- the forms
  let Linf : ι → ι → ℚ := fun κ => if κ = i₀ then (fun _ => 1) else Pi.single κ 1
  let Lp : ℕ → ι → ι → ℚ := fun _ κ => Pi.single κ 1
  have hLinf : LinearIndependent ℚ Linf := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoord : ∀ j, ∑ κ, g κ * Linf κ j = 0 := fun j => by
      have := congrFun hg j
      simpa [Finset.sum_apply] using this
    have hi0 : g i₀ = 0 := by
      have := hcoord i₀
      rw [Finset.sum_eq_single i₀] at this
      · simpa [Linf] using this
      · intro κ _ hκ; simp [Linf, hκ, Pi.single_apply, Ne.symm hκ]
      · simp
    intro j
    by_cases hj : j = i₀
    · rw [hj]; exact hi0
    · have := hcoord j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_eq_single j] at this
      · simpa [Linf, hj, hi0] using this
      · intro κ hκ hκj
        have hκ0 : κ ≠ i₀ := (Finset.mem_erase.mp hκ).1
        simp [Linf, hκ0, Pi.single_apply, Ne.symm hκj]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h
  have hLp : ∀ p ∈ ({2, 3} : Finset ℕ), LinearIndependent ℚ (Lp p) := by
    intro p _
    convert (Pi.basisFun ℚ ι).linearIndependent using 1
    funext κ; simp [Lp, Pi.basisFun_apply]
  -- the height exponent
  set C1 : ℝ := ∏ κ, max 1 |((c κ : ℤ) : ℝ)| with hC1def
  have hC1 : 1 ≤ C1 := Finset.one_le_prod₀ fun κ _ => le_max_left _ _
  set Kh : ℝ := 3 * Fintype.card ι * (3 * |K|) + 1 with hKh
  have hKh0 : 0 < Kh := by positivity
  set ε : ℝ := δ / (4 * (Kh + δ)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨Λ, hΛ0, hΛ⟩ := hsub ι hcard {2, 3}
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num) Linf Lp hLinf hLp ε hε
  have hbigL : ∀ᶠ n in (F : Filter ℕ), C1 * Real.exp (-(δ * L n)) ≤
      Real.exp (-(δ / 2 * L n)) := by
    have : Tendsto (fun n => δ / 2 * L n) (F : Filter ℕ) atTop :=
      hL.const_mul_atTop (by positivity)
    filter_upwards [this.eventually (eventually_ge_atTop (Real.log C1))] with n hn
    have : C1 ≤ Real.exp (δ / 2 * L n) := by
      calc C1 = Real.exp (Real.log C1) := (Real.exp_log (by linarith)).symm
        _ ≤ _ := Real.exp_le_exp.mpr hn
    calc C1 * Real.exp (-(δ * L n)) ≤ Real.exp (δ / 2 * L n) * Real.exp (-(δ * L n)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hev : ∀ᶠ n in (F : Filter ℕ), ∃ l ∈ Λ, ∑ i, l i * x n i = 0 := by
    filter_upwards [hbad, hK, hL0, hbigL] with n hbn hKn hl hbign
    apply hΛ (x n)
    · intro κ q hq hqS
      have hq2 : q ≠ 2 := fun h => hqS (by simp [h])
      have hq3 : q ≠ 3 := fun h => hqS (by simp [h])
      haveI := Fact.mk hq
      simp only [hx, padicNorm.mul, pnq hq hq2 hq3, mul_one]
      exact padicNorm.of_int _
    · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      -- product of the forms
      have hdot1 : ∀ κ, ∑ i, Linf κ i * x n i = if κ = i₀ then ∑ i, x n i else x n κ := by
        intro κ
        by_cases h : κ = i₀
        · simp [Linf, h]
        · simp [Linf, h, Pi.single_apply]
      have hdotp : ∀ p κ, ∑ i, Lp p κ i * x n i = x n κ := by
        intro p κ; simp [Lp, Pi.single_apply]
      have hP1 : (∏ κ, |((∑ i, Linf κ i * x n i : ℚ) : ℝ)|) ≤
          Real.exp (-(δ * L n)) * ∏ κ, |((x n κ : ℚ) : ℝ)| := by
        have : ∀ κ, |((∑ i, Linf κ i * x n i : ℚ) : ℝ)| ≤
            (if κ = i₀ then Real.exp (-(δ * L n)) else 1) * |((x n κ : ℚ) : ℝ)| := by
          intro κ
          rw [hdot1 κ]
          by_cases h : κ = i₀
          · subst h; simp only [if_true]; simpa [hx] using hbn
          · simp [h]
        calc _ ≤ ∏ κ, ((if κ = i₀ then Real.exp (-(δ * L n)) else 1) *
              |((x n κ : ℚ) : ℝ)|) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun κ _ => this κ
          _ = _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i₀]
              simp
      have hunit : ∀ κ, |((x n κ : ℚ) : ℝ)| * (((padicNorm 2 (x n κ)) : ℚ) : ℝ) *
          (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤ max 1 |((c κ : ℤ) : ℝ)| := by
        intro κ
        have hu := abs_u23_mul_pn (α κ n) (β κ n)
        simp only [hx, padicNorm.mul, Rat.cast_mul, abs_mul]
        have h2 := pn_int_le 2 (c κ)
        have h3 := pn_int_le 3 (c κ)
        have h2' := pn_nonneg' 2 (c κ : ℚ)
        have h3' := pn_nonneg' 3 (c κ : ℚ)
        calc _ = (|((c κ : ℚ) : ℝ)| * ((((padicNorm 2 (c κ : ℚ)) : ℚ) : ℝ) *
              (((padicNorm 3 (c κ : ℚ)) : ℚ) : ℝ))) *
              (|((u23 (α κ n) (β κ n) : ℚ) : ℝ)| *
                (((padicNorm 2 (u23 (α κ n) (β κ n))) : ℚ) : ℝ) *
                (((padicNorm 3 (u23 (α κ n) (β κ n))) : ℚ) : ℝ)) := by ring
          _ ≤ (max 1 |((c κ : ℤ) : ℝ)| * (1 * 1)) * 1 := by
              rw [hu]
              apply mul_le_mul_of_nonneg_right _ zero_le_one
              apply mul_le_mul _ (mul_le_mul h2 h3 h3' zero_le_one) (by positivity)
                (by positivity)
              push_cast; exact le_max_right _ _
          _ = _ := by ring
      have hprod : (∏ κ, |((∑ i, Linf κ i * x n i : ℚ) : ℝ)|) *
          ∏ p ∈ ({2, 3} : Finset ℕ), ∏ κ, (((padicNorm p (∑ i, Lp p κ i * x n i)) : ℚ) : ℝ)
            ≤ Real.exp (-(δ / 2 * L n)) := by
        rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
        simp only [hdotp]
        have hpn : 0 ≤ (∏ κ, (((padicNorm 2 (x n κ)) : ℚ) : ℝ)) *
            ∏ κ, (((padicNorm 3 (x n κ)) : ℚ) : ℝ) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => pn_nonneg' _ _)
            (Finset.prod_nonneg fun _ _ => pn_nonneg' _ _)
        calc _ ≤ (Real.exp (-(δ * L n)) * ∏ κ, |((x n κ : ℚ) : ℝ)|) *
              ((∏ κ, (((padicNorm 2 (x n κ)) : ℚ) : ℝ)) *
                ∏ κ, (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hP1 hpn
          _ = Real.exp (-(δ * L n)) * ∏ κ, (|((x n κ : ℚ) : ℝ)| *
              (((padicNorm 2 (x n κ)) : ℚ) : ℝ) * (((padicNorm 3 (x n κ)) : ℚ) : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
          _ ≤ Real.exp (-(δ * L n)) * C1 :=
              mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
                (fun κ _ => mul_nonneg (mul_nonneg (abs_nonneg _) (pn_nonneg' _ _))
                  (pn_nonneg' _ _)) fun κ _ => hunit κ) (Real.exp_pos _).le
          _ ≤ _ := by rw [mul_comm]; exact hbign
      -- height bound
      have hE : ∀ κ, Real.exp (|((α κ n : ℤ) : ℝ)| + 2 * |((β κ n : ℤ) : ℝ)|) ≤
          Real.exp (3 * |K| * L n) := by
        intro κ
        apply Real.exp_le_exp.mpr
        obtain ⟨ha, hb⟩ := hKn κ
        have : K * L n ≤ |K| * L n := mul_le_mul_of_nonneg_right (le_abs_self K) hl
        linarith
      have hH : Hbig {2, 3} (x n) ≤ C1 * Real.exp (Kh * L n) := by
        unfold Hbig
        rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
        have hA : ∏ κ, max 1 |((x n κ : ℚ) : ℝ)| ≤ C1 * Real.exp (Fintype.card ι * (3 * |K|) * L n) := by
          calc _ ≤ ∏ κ, (max 1 |((c κ : ℤ) : ℝ)| * Real.exp (3 * |K| * L n)) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun κ _ =>
                  (max_abs_le (c κ) _ _).trans
                    (mul_le_mul_of_nonneg_left (hE κ) (by positivity))
            _ = _ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul,
                  Finset.card_univ, hC1def]; ring_nf
        have hp2 : ∀ κ, max 1 (((padicNorm 2 (x n κ)) : ℚ) : ℝ) ≤ Real.exp (3 * |K| * L n) := by
          intro κ
          refine max_le (Real.one_le_exp (by positivity)) ?_
          simp only [hx, padicNorm.mul, Rat.cast_mul, pn2]
          refine (mul_le_of_le_one_left (by positivity) (pn_int_le 2 _)).trans ?_
          push_cast
          refine (two_zpow_neg_le _).trans ((Real.exp_le_exp.mpr ?_).trans (hE κ))
          have := abs_nonneg ((β κ n : ℤ) : ℝ); linarith
        have hp3 : ∀ κ, max 1 (((padicNorm 3 (x n κ)) : ℚ) : ℝ) ≤ Real.exp (3 * |K| * L n) := by
          intro κ
          refine max_le (Real.one_le_exp (by positivity)) ?_
          simp only [hx, padicNorm.mul, Rat.cast_mul, pn3]
          refine (mul_le_of_le_one_left (by positivity) (pn_int_le 3 _)).trans ?_
          push_cast
          refine (three_zpow_neg_le _).trans ((Real.exp_le_exp.mpr ?_).trans (hE κ))
          have := abs_nonneg ((α κ n : ℤ) : ℝ); linarith
        have hB : ∀ (f : ι → ℝ), (∀ κ, 1 ≤ f κ) → (∀ κ, f κ ≤ Real.exp (3 * |K| * L n)) →
            ∏ κ, f κ ≤ Real.exp (Fintype.card ι * (3 * |K|) * L n) := by
          intro f h1 h2
          calc ∏ κ, f κ ≤ ∏ _κ : ι, Real.exp (3 * |K| * L n) :=
                Finset.prod_le_prod₀ (fun κ _ => by linarith [h1 κ]) fun κ _ => h2 κ
            _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul, Finset.card_univ]; ring_nf
        have h2b := hB _ (fun κ => le_max_left _ _) hp2
        have h3b := hB _ (fun κ => le_max_left _ _) hp3
        have hpos2 : 0 ≤ ∏ κ, max 1 (((padicNorm 2 (x n κ)) : ℚ) : ℝ) :=
          Finset.prod_nonneg fun _ _ => by positivity
        have hpos3 : 0 ≤ ∏ κ, max 1 (((padicNorm 3 (x n κ)) : ℚ) : ℝ) :=
          Finset.prod_nonneg fun _ _ => by positivity
        calc _ ≤ (C1 * Real.exp (Fintype.card ι * (3 * |K|) * L n)) *
              (Real.exp (Fintype.card ι * (3 * |K|) * L n) *
                Real.exp (Fintype.card ι * (3 * |K|) * L n)) :=
              mul_le_mul hA (mul_le_mul h2b h3b hpos3 (Real.exp_pos _).le)
                (mul_nonneg hpos2 hpos3) (by positivity)
          _ = C1 * Real.exp (3 * Fintype.card ι * (3 * |K|) * L n) := by
              rw [← Real.exp_add, ← mul_assoc, mul_assoc C1, ← Real.exp_add]; ring_nf
          _ ≤ C1 * Real.exp (Kh * L n) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              apply Real.exp_le_exp.mpr
              apply mul_le_mul_of_nonneg_right _ hl
              linarith
      have hH1 : 1 ≤ Hbig {2, 3} (x n) := by
        unfold Hbig
        apply one_le_mul_of_one_le_of_one_le
        · exact Finset.one_le_prod₀ fun _ _ => le_max_left _ _
        · exact Finset.one_le_prod₀ fun _ _ => Finset.one_le_prod₀ fun _ _ => le_max_left _ _
      refine hprod.trans ?_
      -- e^{-δL/2} ≤ (C1 e^{Kh L})^{-ε} ≤ Hbig^{-ε}, using C1 ≤ e^{δ L /2}·... : absorb C1
      have hC1L : C1 ≤ Real.exp (δ / 2 * L n) := by
        have := mul_le_mul_of_nonneg_right hbign (Real.exp_pos (δ * L n)).le
        rwa [mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          mul_one, show -(δ / 2 * L n) + δ * L n = δ / 2 * L n by ring] at this
      have hH2 : Hbig {2, 3} (x n) ≤ Real.exp ((δ / 2 + Kh) * L n) := by
        refine hH.trans ?_
        calc C1 * Real.exp (Kh * L n) ≤ Real.exp (δ / 2 * L n) * Real.exp (Kh * L n) :=
              mul_le_mul_of_nonneg_right hC1L (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; ring_nf
      have hr : Real.exp ((δ / 2 + Kh) * L n) ^ (-ε) ≤ Hbig {2, 3} (x n) ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hH2 (by linarith)
      refine le_trans ?_ hr
      rw [← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      have hεb : ε * (δ / 2 + Kh) ≤ δ / 4 := by
        rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hεb hl]
  obtain ⟨l, hl, hlev⟩ := exists_eventually_of_finset F Λ _ hev
  have hzero := hind (fun i => l i * c i) (by
    filter_upwards [hlev] with n hn
    rw [← hn]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hx]; ring)
  apply hΛ0 l hl
  funext i
  have := congrFun hzero i
  simp only [Pi.zero_apply, mul_eq_zero] at this ⊢
  rcases this with h | h
  · exact h
  · exact absurd (by exact_mod_cast h) (hc i)

end Price
end PacketWindow

end
