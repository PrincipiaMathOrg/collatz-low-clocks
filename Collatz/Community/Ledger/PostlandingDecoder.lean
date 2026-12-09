import Collatz.Community.Ledger.PostlandingShellCounts

namespace CollatzConjecture.PostlandingPhaseRetention

open Finset Function Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

theorem phaseLabel_eq_fractional_bin (M q n : ℕ) :
    phaseLabel M q n = (⌊(M : ℝ)*Int.fract (phase q n)⌋ : ℤ) := by
  have hf : ⌊(M : ℝ)*Int.fract (phase q n)⌋ =
      ⌊(M : ℝ)*phase q n⌋-(M : ℤ)*⌊phase q n⌋ := by
    unfold Int.fract
    rw [mul_sub]
    norm_cast
    rw [Int.floor_sub_intCast]
  have hz := congrArg (fun a : ℤ => (a : ZMod M)) hf
  simpa [phaseLabel] using hz.symm

theorem weighted_card_bound (S : Finset ℕ) (w : ℕ → ℝ) {B : ℝ}
    (hw : ∀ n ∈ S, w n ≤ B) : (∑ n ∈ S, w n) ≤ (S.card : ℝ)*B := by
  calc
    _ ≤ ∑ _n ∈ S, B := sum_le_sum hw
    _ = _ := by simp

theorem source_cell_mass (S : Finset ℕ) (w : ℕ → ℝ) (M q : ℕ) (a : ZMod M) :
    FiniteCellReweighting.cellMass (fun n : S => phaseLabel M q n)
      (fun n : S => w n) a =
        ∑ n ∈ S.filter (fun n => phaseLabel M q n = a), w n := by
  classical
  unfold FiniteCellReweighting.cellMass
  simp only [sum_filter]
  exact Finset.sum_coe_sort S (fun n : ℕ => if phaseLabel M q n = a then w n else 0)

theorem source_atom_bound {X q M : ℕ} (hX : 0 < X) (hq : 0 < q) (hM : 0 < M)
    (S : Finset ℕ) (w : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X)
    (hw : ∀ n ∈ S, w n ≤ D/X) (a : ZMod M) :
    FiniteCellReweighting.cellMass (fun n : S => phaseLabel M q n)
      (fun n : S => w n) a ≤ D*(8/(M : ℝ)+((q : ℝ)+3)/X) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  let A := S.filter (fun n => phaseLabel M q n = a)
  have hc : (A.card : ℝ) ≤ 8*(X : ℝ)/M+q+3 := by
    apply label_cell_count_simple hX hq hM (a.val : ℤ) (by omega)
      (by exact_mod_cast ZMod.val_lt a) A
    intro n hn
    have hn' := mem_filter.mp hn
    refine ⟨(hS n hn'.1).1, (hS n hn'.1).2, ?_⟩
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hn'.2
  rw [source_cell_mass]
  calc
    _ ≤ (A.card : ℝ)*(D/X) := weighted_card_bound A w (fun n hn => hw n (mem_filter.mp hn).1)
    _ ≤ (8*(X : ℝ)/M+q+3)*(D/X) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp; ring

def PassageFailure (R K n : ℕ) : Prop := ¬∃ h ≤ K, FirstLow R n h

theorem stopped_label_error {X q M R K s : ℕ} {r : ℤ} {eta E D rho : ℝ}
    (hX : 0 < X) (hq : 0 < q) (hM : 0 < M) (hR : 0 < R) (hRX : R < X)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hME : (M : ℝ)*E ≤ 1)
    (heta : |(q : ℝ)*Real.log 3/Real.log 2-r| ≤ eta)
    (herr : phaseError q K R s eta ≤ E) (S : Finset ℕ) (w : ℕ → ℝ)
    (stop : ℕ → ℕ) (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X)
    (hw0 : ∀ n ∈ S, 0 ≤ w n) (hw : ∀ n ∈ S, w n ≤ D/X)
    (ht : ∀ n ∈ S, ∀ h ≤ K, FirstLow R n h → stop n ≤ h+s)
    (hfail : (∑ n ∈ S, if PassageFailure R K n then w n else 0) ≤ rho) :
    ConditionalLabelSeparation.mismatchMass (fun n : S => w n)
      (fun n : S => phaseLabel M q n)
      (fun n : S => phaseLabel M q (shortcutStep^[stop n] n)) ≤
        rho+D*(20*(M : ℝ)*E+((M : ℝ)*q+4)/X) := by
  classical
  let B := S.filter (fun n => ¬Away M E (phase q n))
  have hcount : (B.card : ℝ) ≤ 20*X*M*E+(M : ℝ)*q+4 :=
    bad_boundary_count_simple hX hq hM hE hME B (fun n hn =>
      let hn' := mem_filter.mp hn
      ⟨(hS n hn'.1).1, (hS n hn'.1).2, hn'.2⟩)
  have hmass : (∑ n ∈ B, w n) ≤ D*(20*(M : ℝ)*E+((M : ℝ)*q+4)/X) := by
    calc
      _ ≤ (B.card : ℝ)*(D/X) := weighted_card_bound B w (fun n hn => hw n (mem_filter.mp hn).1)
      _ ≤ (20*X*M*E+(M : ℝ)*q+4)*(D/X) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by field_simp; ring
  have hpoint (n : ℕ) (hn : n ∈ S) :
      (if phaseLabel M q (shortcutStep^[stop n] n) ≠ phaseLabel M q n then w n else 0) ≤
        (if PassageFailure R K n then w n else 0) +
        (if ¬Away M E (phase q n) then w n else 0) := by
    by_cases hf : PassageFailure R K n
    · simp only [ite_eq_left hf]
      split_ifs <;> linarith [hw0 n hn]
    · by_cases hb : Away M E (phase q n)
      · have ⟨h, hK, hh⟩ : ∃ h ≤ K, FirstLow R n h := not_not.mp hf
        have hRn : R < n := lt_of_lt_of_le hRX (hS n hn).1
        obtain ⟨z, hz⟩ := simultaneous_phase hR hRn hh hK heta (ht n hn h hK hh)
        have he := label_stable (hz.trans herr) hb
        simp [hf, hb, he]
      · simp only [ite_eq_right hf, ite_eq_left hb]
        split_ifs <;> linarith [hw0 n hn]
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib] at hs
  have heq : ConditionalLabelSeparation.mismatchMass (fun n : S => w n)
      (fun n : S => phaseLabel M q n)
      (fun n : S => phaseLabel M q (shortcutStep^[stop n] n)) = ∑ n ∈ S,
        if phaseLabel M q (shortcutStep^[stop n] n) ≠ phaseLabel M q n then w n else 0 := by
    unfold ConditionalLabelSeparation.mismatchMass
    rw [← Finset.sum_coe_sort S (fun n : ℕ =>
      if phaseLabel M q (shortcutStep^[stop n] n) ≠ phaseLabel M q n then w n else 0)]
    apply sum_congr rfl
    intro n _
    by_cases hn : phaseLabel M q (shortcutStep^[stop n] n) = phaseLabel M q n <;> simp [hn]
  rw [heq]
  have hbmass : (∑ n ∈ S, if ¬Away M E (phase q n) then w n else 0) = ∑ n ∈ B, w n := by
    simp only [B, sum_filter]
  rw [hbmass] at hs
  linarith

theorem stopped_endpoint_separation {X q M R K s : ℕ} [NeZero M] {r : ℤ} {eta E D rho : ℝ}
    (hX : 0 < X) (hq : 0 < q) (hM : 0 < M) (hR : 0 < R) (hRX : R < X)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hME : (M : ℝ)*E ≤ 1) (hrho : 0 ≤ rho)
    (heta : |(q : ℝ)*Real.log 3/Real.log 2-r| ≤ eta)
    (herr : phaseError q K R s eta ≤ E) (S : Finset ℕ) (w : ℕ → ℝ)
    (stop0 stop1 : ℕ → ℕ) (hS : ∀ n ∈ S, X ≤ n ∧ n ≤ 2*X)
    (hw0 : ∀ n ∈ S, 0 ≤ w n) (hw : ∀ n ∈ S, w n ≤ D/X)
    (hnorm : ∑ n ∈ S, w n = 1)
    (ht0 : ∀ n ∈ S, ∀ h ≤ K, FirstLow R n h → stop0 n ≤ h+s)
    (ht1 : ∀ n ∈ S, ∀ h ≤ K, FirstLow R n h → stop1 n ≤ h+s)
    (hfail : (∑ n ∈ S, if PassageFailure R K n then w n else 0) ≤ rho)
    {Ω : Type*} [Fintype Ω] (value : Ω → ℕ) (Y0 Y1 : S → Ω)
    (hY0 : ∀ n, value (Y0 n) = shortcutStep^[stop0 n] n)
    (hY1 : ∀ n, value (Y1 n) = shortcutStep^[stop1 n] n)
    (hsmall : D*(8/(M : ℝ)+((q : ℝ)+3)/X) < 1/2) :
    ∃ A : Finset (ZMod M),
      (1/2 : ℝ) ≤ SmallAtomBalance.sourceMass (fun n : S => phaseLabel M q n)
        (fun n : S => w n) A ∧
      SmallAtomBalance.sourceMass (fun n : S => phaseLabel M q n)
        (fun n : S => w n) A ≤ 1/2+D*(8/(M : ℝ)+((q : ℝ)+3)/X) ∧
      1/2-D*(8/(M : ℝ)+((q : ℝ)+3)/X) ≤
        SmallAtomBalance.sourceMass (fun n : S => phaseLabel M q n)
          (fun n : S => w n) Aᶜ ∧
      SmallAtomBalance.sourceMass (fun n : S => phaseLabel M q n)
        (fun n : S => w n) Aᶜ ≤ 1/2 ∧
      1-2*(rho+D*(20*(M : ℝ)*E+((M : ℝ)*q+4)/X))/
          (1/2-D*(8/(M : ℝ)+((q : ℝ)+3)/X)) ≤
        FiniteDecoderSeparation.totalVariation
          (FiniteDecoderSeparation.pushforward
            (ConditionalLabelSeparation.conditioned (fun n : S => w n)
              (fun n : S => ConditionalLabelSeparation.memberBit A (phaseLabel M q n)) false) Y0)
          (FiniteDecoderSeparation.pushforward
            (ConditionalLabelSeparation.conditioned (fun n : S => w n)
              (fun n : S => ConditionalLabelSeparation.memberBit A (phaseLabel M q n)) true) Y1) ∧
      FiniteDecoderSeparation.totalVariation
          (FiniteDecoderSeparation.pushforward
            (ConditionalLabelSeparation.conditioned (fun n : S => w n)
              (fun n : S => ConditionalLabelSeparation.memberBit A (phaseLabel M q n)) false) Y0)
          (FiniteDecoderSeparation.pushforward
            (ConditionalLabelSeparation.conditioned (fun n : S => w n)
              (fun n : S => ConditionalLabelSeparation.memberBit A (phaseLabel M q n)) true) Y1) ≤ 1 := by
  classical
  have herr0 := stopped_label_error hX hq hM hR hRX hD hE hME heta herr S w stop0 hS hw0 hw ht0 hfail
  have herr1 := stopped_label_error hX hq hM hR hRX hD hE hME heta herr S w stop1 hS hw0 hw ht1 hfail
  have hdecode0 : (fun n : S => phaseLabel M q (value (Y0 n))) =
      (fun n : S => phaseLabel M q (shortcutStep^[stop0 n] n)) := by
    funext n; rw [hY0]
  have hdecode1 : (fun n : S => phaseLabel M q (value (Y1 n))) =
      (fun n : S => phaseLabel M q (shortcutStep^[stop1 n] n)) := by
    funext n; rw [hY1]
  have hwtotal : (∑ n : S, w n) = 1 := by
    rw [Finset.sum_coe_sort S w]; exact hnorm
  apply ConditionalLabelSeparation.balanced_endpoint_separation
    (fun n : S => w n) (fun n : S => phaseLabel M q n)
    (fun y => phaseLabel M q (value y)) Y0 Y1
    (D*(8/(M : ℝ)+((q : ℝ)+3)/X))
    (rho+D*(20*(M : ℝ)*E+((M : ℝ)*q+4)/X))
    (fun n => hw0 n n.property) hwtotal (by positivity) hsmall (by positivity)
  · intro a; exact source_atom_bound hX hq hM S w hD hS hw a
  · rw [hdecode0]; exact herr0
  · rw [hdecode1]; exact herr1

#print axioms source_atom_bound
#print axioms stopped_endpoint_separation

end CollatzConjecture.PostlandingPhaseRetention


namespace CollatzConjecture.PostlandingPhaseRetention

open Finset Function Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

theorem exists_phase_frequency {Q : ℕ} (hQ : 0 < Q) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ q ≤ Q ∧
      |(q : ℝ)*Real.log 3/Real.log 2-r| ≤ 1/(Q : ℝ) := by
  obtain ⟨q, hq, hqQ, happrox⟩ :=
    Real.exists_nat_abs_mul_sub_round_le (Real.log 3/Real.log 2) hQ
  refine ⟨q, round ((q : ℝ)*(Real.log 3/Real.log 2)), hq, hqQ, ?_⟩
  calc
    _ = |(q : ℝ)*(Real.log 3/Real.log 2)-round ((q : ℝ)*(Real.log 3/Real.log 2))| := by ring_nf
    _ ≤ 1/((Q : ℝ)+1) := happrox
    _ ≤ 1/(Q : ℝ) := by
      have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
      exact one_div_le_one_div_of_le hQr (by linarith)

noncomputable def passageFailureFraction (R K X : ℕ) : ℝ :=
  ((Ico X (2*X)).filter (PassageFailure R K)).card / (X : ℝ)

theorem passageFailureFraction_nonneg (R K X : ℕ) :
    0 ≤ passageFailureFraction R K X := by unfold passageFailureFraction; positivity

theorem weighted_failure_bound {X R K : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hS : S ⊆ Ico X (2*X))
    (hw : ∀ n ∈ S, w n ≤ D/X) :
    (∑ n ∈ S, if PassageFailure R K n then w n else 0) ≤
      D*passageFailureFraction R K X := by
  classical
  let B := S.filter (PassageFailure R K)
  have hsub : B ⊆ (Ico X (2*X)).filter (PassageFailure R K) :=
    filter_subset_filter _ hS
  have hc : (B.card : ℝ) ≤ ((Ico X (2*X)).filter (PassageFailure R K)).card := by
    exact_mod_cast card_le_card hsub
  rw [← sum_filter]
  calc
    _ ≤ (B.card : ℝ)*(D/X) := weighted_card_bound B w (fun n hn => hw n (mem_filter.mp hn).1)
    _ ≤ (((Ico X (2*X)).filter (PassageFailure R K)).card : ℝ)*(D/X) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold passageFailureFraction; ring

/-- Finite actual-source data, with no distribution assumption about the landing label. -/
structure Frame (D : ℝ) where
  X : ℕ
  R : ℕ
  K : ℕ
  s : ℕ
  q : ℕ
  M : ℕ
  r : ℤ
  eta : ℝ
  E : ℝ
  S : Finset ℕ
  w : ℕ → ℝ
  stop0 : ℕ → ℕ
  stop1 : ℕ → ℕ
  X_pos : 0 < X
  q_pos : 0 < q
  M_pos : 0 < M
  R_pos : 0 < R
  R_lt_X : R < X
  E_nonneg : 0 ≤ E
  ME_le_one : (M : ℝ)*E ≤ 1
  approx : |(q : ℝ)*Real.log 3/Real.log 2-r| ≤ eta
  error : phaseError q K R s eta ≤ E
  source_subset : S ⊆ Ico X (2*X)
  weight_nonneg : ∀ n ∈ S, 0 ≤ w n
  weight_cap : ∀ n ∈ S, w n ≤ D/X
  weight_total : ∑ n ∈ S, w n = 1
  stop0_bound : ∀ n ∈ S, ∀ h ≤ K, FirstLow R n h → stop0 n ≤ h+s
  stop1_bound : ∀ n ∈ S, ∀ h ≤ K, FirstLow R n h → stop1 n ≤ h+s

namespace Frame

variable {D : ℝ}

noncomputable def atomBudget (F : Frame D) : ℝ :=
  D*(8/(F.M : ℝ)+((F.q : ℝ)+3)/F.X)

noncomputable def errorBudget (F : Frame D) : ℝ :=
  D*passageFailureFraction F.R F.K F.X +
    D*(20*(F.M : ℝ)*F.E+((F.M : ℝ)*F.q+4)/F.X)

def support (F : Frame D) : Finset ℕ :=
  F.S.image (fun n => shortcutStep^[F.stop0 n] n) ∪
    F.S.image (fun n => shortcutStep^[F.stop1 n] n)

def endpoint0 (F : Frame D) (n : F.S) : F.support :=
  ⟨shortcutStep^[F.stop0 n] n,
    mem_union.mpr (.inl (mem_image.mpr ⟨n, n.property, rfl⟩))⟩

def endpoint1 (F : Frame D) (n : F.S) : F.support :=
  ⟨shortcutStep^[F.stop1 n] n,
    mem_union.mpr (.inr (mem_image.mpr ⟨n, n.property, rfl⟩))⟩

noncomputable def separation (F : Frame D) (A : Finset (ZMod F.M)) : ℝ :=
  FiniteDecoderSeparation.totalVariation
    (FiniteDecoderSeparation.pushforward
      (ConditionalLabelSeparation.conditioned (fun n : F.S => F.w n)
        (fun n : F.S => ConditionalLabelSeparation.memberBit A (phaseLabel F.M F.q n)) false)
      F.endpoint0)
    (FiniteDecoderSeparation.pushforward
      (ConditionalLabelSeparation.conditioned (fun n : F.S => F.w n)
        (fun n : F.S => ConditionalLabelSeparation.memberBit A (phaseLabel F.M F.q n)) true)
      F.endpoint1)

theorem exists_separated (F : Frame D) (hD : 0 ≤ D) (hsmall : F.atomBudget < 1/2) :
    ∃ A : Finset (ZMod F.M),
      (1/2 : ℝ) ≤ SmallAtomBalance.sourceMass (fun n : F.S => phaseLabel F.M F.q n)
        (fun n : F.S => F.w n) A ∧
      SmallAtomBalance.sourceMass (fun n : F.S => phaseLabel F.M F.q n)
        (fun n : F.S => F.w n) A ≤ 1/2+F.atomBudget ∧
      1-2*F.errorBudget/(1/2-F.atomBudget) ≤ F.separation A ∧ F.separation A ≤ 1 := by
  classical
  have : NeZero F.M := ⟨F.M_pos.ne'⟩
  have hsource (n : ℕ) (hn : n ∈ F.S) : F.X ≤ n ∧ n ≤ 2*F.X :=
    let hh := mem_Ico.mp (F.source_subset hn)
    ⟨hh.1, hh.2.le⟩
  have hf := weighted_failure_bound (R := F.R) (K := F.K) F.S F.w hD F.source_subset F.weight_cap
  obtain ⟨A, h1, h2, _, _, h5, h6⟩ := stopped_endpoint_separation
    F.X_pos F.q_pos F.M_pos F.R_pos F.R_lt_X hD F.E_nonneg F.ME_le_one
    (mul_nonneg hD (passageFailureFraction_nonneg _ _ _)) F.approx F.error
    F.S F.w F.stop0 F.stop1 hsource F.weight_nonneg F.weight_cap F.weight_total
    F.stop0_bound F.stop1_bound hf Subtype.val F.endpoint0 F.endpoint1
    (fun _ => rfl) (fun _ => rfl) hsmall
  exact ⟨A, h1, h2, h5, h6⟩

/-- The sole analytic timing input; a shell formulation of density-one first passage.
Shaik's result is not asserted or introduced as an axiom by this file. -/
def FirstPassageInput (F : ℕ → Frame D) : Prop :=
  Tendsto (fun k => passageFailureFraction (F k).R (F k).K (F k).X) atTop (𝓝 0)

theorem budgets_tendsto_zero (F : ℕ → Frame D) (hFP : FirstPassageInput F)
    (hX : Tendsto (fun k => ((F k).X : ℝ)) atTop atTop)
    (hM : Tendsto (fun k => ((F k).M : ℝ)) atTop atTop)
    (hME : Tendsto (fun k => ((F k).M : ℝ)*(F k).E) atTop (𝓝 0))
    (hqM : Tendsto (fun k => ((F k).M : ℝ)*(F k).q/(F k).X) atTop (𝓝 0)) :
    Tendsto (fun k => (F k).atomBudget) atTop (𝓝 0) ∧
      Tendsto (fun k => (F k).errorBudget) atTop (𝓝 0) := by
  have hinvX : Tendsto (fun k => (1 : ℝ)/(F k).X) atTop (𝓝 0) := hX.const_div_atTop 1
  have hinvM : Tendsto (fun k => (1 : ℝ)/(F k).M) atTop (𝓝 0) := hM.const_div_atTop 1
  have hqX : Tendsto (fun k => ((F k).q : ℝ)/(F k).X) atTop (𝓝 0) := by
    apply squeeze_zero (fun k => by positivity) _ hqM
    intro k
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hMr : (1 : ℝ) ≤ (F k).M := by exact_mod_cast (F k).M_pos
    nlinarith [show (0 : ℝ) ≤ (F k).q by positivity]
  constructor
  · have hh := ((hinvM.const_mul 8).add (hqX.add (hinvX.const_mul 3))).const_mul D
    have hh' : Tendsto (fun k => D*(8*(1/((F k).M : ℝ))+
        (((F k).q : ℝ)/(F k).X+3*(1/((F k).X : ℝ))))) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add, add_zero] using hh
    apply hh'.congr'
    exact Eventually.of_forall fun k => by unfold atomBudget; ring
  · have hh := ((show Tendsto (fun k => passageFailureFraction (F k).R (F k).K (F k).X)
        atTop (𝓝 0) from hFP).const_mul D).add
      (((hME.const_mul 20).add (hqM.add (hinvX.const_mul 4))).const_mul D)
    have hh' : Tendsto (fun k => D*passageFailureFraction (F k).R (F k).K (F k).X+
        D*(20*(((F k).M : ℝ)*(F k).E)+
          (((F k).M : ℝ)*(F k).q/(F k).X+4*(1/((F k).X : ℝ))))) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_add, add_zero] using hh
    apply hh'.congr'
    exact Eventually.of_forall fun k => by unfold errorBudget; ring

theorem asymptotic_separation (F : ℕ → Frame D) (hD : 0 ≤ D)
    (hFP : FirstPassageInput F)
    (hX : Tendsto (fun k => ((F k).X : ℝ)) atTop atTop)
    (hM : Tendsto (fun k => ((F k).M : ℝ)) atTop atTop)
    (hME : Tendsto (fun k => ((F k).M : ℝ)*(F k).E) atTop (𝓝 0))
    (hqM : Tendsto (fun k => ((F k).M : ℝ)*(F k).q/(F k).X) atTop (𝓝 0)) :
    ∀ tau : ℝ, 0 < tau → ∀ᶠ k in atTop,
      ∃ A : Finset (ZMod (F k).M),
        (1/2 : ℝ) ≤ SmallAtomBalance.sourceMass (fun n : (F k).S => phaseLabel (F k).M (F k).q n)
          (fun n : (F k).S => (F k).w n) A ∧
        SmallAtomBalance.sourceMass (fun n : (F k).S => phaseLabel (F k).M (F k).q n)
          (fun n : (F k).S => (F k).w n) A ≤ 1/2+tau ∧
        1-tau ≤ (F k).separation A ∧ (F k).separation A ≤ 1 := by
  have hb := budgets_tendsto_zero F hFP hX hM hME hqM
  have hlow : Tendsto (fun k => 1-2*(F k).errorBudget/(1/2-(F k).atomBudget)) atTop (𝓝 1) := by
    have hone : Tendsto (fun _k : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hhalf : Tendsto (fun _k : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2)) := tendsto_const_nhds
    have hh := hone.sub ((hb.2.const_mul 2).div (hhalf.sub hb.1) (by norm_num : (1/2 : ℝ)-0 ≠ 0))
    simpa only [mul_zero, zero_div, sub_zero, Pi.div_apply] using hh
  intro tau htau
  filter_upwards [hb.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    hb.1.eventually (gt_mem_nhds htau), hlow.eventually (lt_mem_nhds (by linarith : 1-tau < (1 : ℝ)))]
    with k hk hkt hklow
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_separated (F k) hD hk
  exact ⟨A, h1, by linarith, by linarith, h4⟩

noncomputable def decodingError (F : Frame D) (b : Bool) : ℝ :=
  ConditionalLabelSeparation.mismatchMass (fun n : F.S => F.w n)
    (fun n : F.S => phaseLabel F.M F.q n)
    (fun n : F.S => phaseLabel F.M F.q
      (shortcutStep^[if b then F.stop1 n else F.stop0 n] n))

theorem decodingError_bound (F : Frame D) (hD : 0 ≤ D) (b : Bool) :
    0 ≤ F.decodingError b ∧ F.decodingError b ≤ F.errorBudget := by
  constructor
  · unfold decodingError ConditionalLabelSeparation.mismatchMass
    apply Finset.sum_nonneg
    intro n _
    split_ifs <;> first | exact F.weight_nonneg n n.property | exact le_rfl
  · have hsource (n : ℕ) (hn : n ∈ F.S) : F.X ≤ n ∧ n ≤ 2*F.X :=
      let hh := mem_Ico.mp (F.source_subset hn)
      ⟨hh.1, hh.2.le⟩
    have hf := weighted_failure_bound (R := F.R) (K := F.K) F.S F.w hD F.source_subset F.weight_cap
    have ht : ∀ n ∈ F.S, ∀ h ≤ F.K, FirstLow F.R n h →
        (if b then F.stop1 n else F.stop0 n) ≤ h+F.s := by
      cases b
      · exact F.stop0_bound
      · exact F.stop1_bound
    exact stopped_label_error F.X_pos F.q_pos F.M_pos F.R_pos F.R_lt_X hD
      F.E_nonneg F.ME_le_one F.approx F.error F.S F.w
      (fun n => if b then F.stop1 n else F.stop0 n)
      hsource F.weight_nonneg F.weight_cap ht hf

theorem growing_decoding (F : ℕ → Frame D) (hD : 0 ≤ D) (hFP : FirstPassageInput F)
    (hX : Tendsto (fun k => ((F k).X : ℝ)) atTop atTop)
    (hM : Tendsto (fun k => ((F k).M : ℝ)) atTop atTop)
    (hME : Tendsto (fun k => ((F k).M : ℝ)*(F k).E) atTop (𝓝 0))
    (hqM : Tendsto (fun k => ((F k).M : ℝ)*(F k).q/(F k).X) atTop (𝓝 0)) :
    ∀ b : Bool, Tendsto (fun k => (F k).decodingError b) atTop (𝓝 0) := by
  intro b
  exact squeeze_zero (fun k => ((F k).decodingError_bound hD b).1)
    (fun k => ((F k).decodingError_bound hD b).2)
    (budgets_tendsto_zero F hFP hX hM hME hqM).2

end Frame

#print axioms exists_phase_frequency
#print axioms weighted_failure_bound
#print axioms Frame.exists_separated
#print axioms Frame.budgets_tendsto_zero
#print axioms Frame.asymptotic_separation
#print axioms Frame.growing_decoding

end CollatzConjecture.PostlandingPhaseRetention


namespace CollatzConjecture.PostlandingPhaseRetention

open Filter Function
open scoped Topology

theorem phase_error_power_bound {L A d C : ℝ} {q Q K R s : ℕ}
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hQ : 0 < Q) (hR : 0 < R)
    (hq : q ≤ Q) (hQlo : L^((A+1-d)/2)/2 ≤ (Q : ℝ))
    (hQhi : (Q : ℝ) ≤ L^((A+1-d)/2))
    (hRlo : L^A ≤ (R : ℝ))
    (hclock : (K : ℝ)+s ≤ C*L)
    (hcorr : (K : ℝ)+2*((2 : ℝ)^s-1) ≤ C*L^d) :
    phaseError q K R s (1/(Q : ℝ)) ≤
      (2*C+C/(3*Real.log 2))*L^((1-A+d)/2) := by
  have hLp : 0 < L := by linarith
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let u : ℝ := (A+1-d)/2
  have hqu : (q : ℝ) ≤ L^u := le_trans (by exact_mod_cast hq) hQhi
  have hnum0 : 0 ≤ (K : ℝ)+2*((2 : ℝ)^s-1) := by
    have hp : (1 : ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
    positivity
  have hfirst : ((K : ℝ)+s)/(Q : ℝ) ≤ C*L/(L^u/2) := by
    apply (div_le_div_of_nonneg_right hclock hQr.le).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hQlo
  have hsecond : (q : ℝ)*((K : ℝ)+2*((2 : ℝ)^s-1))/(3*R*Real.log 2) ≤
      L^u*(C*L^d)/(3*L^A*Real.log 2) := by
    gcongr
  have hp1 : L/L^u = L^(1-u) := by rw [Real.rpow_sub hLp, Real.rpow_one]
  have hp2 : L^u*L^d/L^A = L^(u+d-A) := by
    rw [Real.rpow_sub hLp, Real.rpow_add hLp]
  have he : u+d-A = 1-u := by dsimp [u]; ring
  have he' : 1-u = (1-A+d)/2 := by dsimp [u]; ring
  calc
    _ = ((K : ℝ)+s)/Q+(q : ℝ)*((K : ℝ)+2*((2 : ℝ)^s-1))/(3*R*Real.log 2) := by
      unfold phaseError; ring
    _ ≤ C*L/(L^u/2)+L^u*(C*L^d)/(3*L^A*Real.log 2) := add_le_add hfirst hsecond
    _ = 2*C*(L/L^u)+(C/(3*Real.log 2))*(L^u*L^d/L^A) := by ring
    _ = _ := by rw [hp1, hp2, he, he']; ring

theorem rpow_over_two_pow_tendsto_zero (v : ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ)^v/(2 : ℝ)^k) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero v (Real.log 2)
    (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  apply hh.congr'
  exact Eventually.of_forall fun k => by
    dsimp only [Function.comp_apply]
    rw [neg_mul, Real.exp_neg, mul_comm (Real.log 2) (k : ℝ), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring

theorem growing_power_budgets {D b w u C : ℝ} (F : ℕ → Frame D)
    (hb : 0 < b) (hbw : b+w < 0) (_hC : 0 ≤ C)
    (hX : ∀ᶠ k in atTop, (F k).X = 2^k)
    (hMlo : ∀ᶠ (k : ℕ) in atTop, (k : ℝ)^b-1 ≤ (F k).M)
    (hMhi : ∀ᶠ k in atTop, ((F k).M : ℝ) ≤ (k : ℝ)^b)
    (hE : ∀ᶠ k in atTop, (F k).E ≤ C*(k : ℝ)^w)
    (hq : ∀ᶠ k in atTop, ((F k).q : ℝ) ≤ (k : ℝ)^u) :
    Tendsto (fun k => ((F k).X : ℝ)) atTop atTop ∧
    Tendsto (fun k => ((F k).M : ℝ)) atTop atTop ∧
    Tendsto (fun k => ((F k).M : ℝ)*(F k).E) atTop (𝓝 0) ∧
    Tendsto (fun k => ((F k).M : ℝ)*(F k).q/(F k).X) atTop (𝓝 0) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpowM := (tendsto_rpow_atTop hb).comp hnat
  have hMt : Tendsto (fun k => ((F k).M : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [hpowM.eventually (eventually_ge_atTop (B+1)), hMlo] with k hk hlo
    dsimp only [Function.comp_apply] at hk
    linarith
  have hXt : Tendsto (fun k => ((F k).X : ℝ)) atTop atTop := by
    have hh : Tendsto (fun k : ℕ => (2 : ℝ)^k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    apply hh.congr'
    filter_upwards [hX] with k hk
    simp [hk]
  have hdecay : Tendsto (fun k : ℕ => C*(k : ℝ)^(b+w)) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (by linarith : 0 < -(b+w))).comp hnat).const_mul C
    simpa only [neg_neg, mul_zero, Function.comp_apply] using hh
  have hME : Tendsto (fun k => ((F k).M : ℝ)*(F k).E) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (Nat.cast_nonneg _) (F k).E_nonneg) _ hdecay
    filter_upwards [hMhi, hE, eventually_ge_atTop 1] with k hkM hkE hk
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk
    calc
      _ ≤ (k : ℝ)^b*(C*(k : ℝ)^w) :=
        mul_le_mul hkM hkE (F k).E_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = C*(k : ℝ)^(b+w) := by rw [Real.rpow_add hkp]; ring
  have hqM : Tendsto (fun k => ((F k).M : ℝ)*(F k).q/(F k).X) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
      (rpow_over_two_pow_tendsto_zero (b+u))
    filter_upwards [hMhi, hq, hX, eventually_ge_atTop 1] with k hkM hkq hkX hk
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk
    have hprod : ((F k).M : ℝ)*(F k).q ≤ (k : ℝ)^(b+u) := by
      rw [Real.rpow_add hkp]
      exact mul_le_mul hkM hkq (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hkX, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right hprod (by positivity)
  exact ⟨hXt, hMt, hME, hqM⟩

#print axioms growing_power_budgets

theorem floor_power_budgets {D A d b C : ℝ} (F : ℕ → Frame D)
    (hb : 0 < b) (hbUpper : b < (A-1-d)/2) (hC : 0 ≤ C)
    (hX : ∀ᶠ k in atTop, (F k).X = 2^k)
    (hM : ∀ᶠ k in atTop, (F k).M = ⌊(k : ℝ)^b⌋₊)
    (hE : ∀ᶠ k in atTop, (F k).E ≤ C*(k : ℝ)^((1-A+d)/2))
    (hq : ∀ᶠ k in atTop, ((F k).q : ℝ) ≤ (k : ℝ)^((A+1-d)/2)) :
    Tendsto (fun k => ((F k).X : ℝ)) atTop atTop ∧
    Tendsto (fun k => ((F k).M : ℝ)) atTop atTop ∧
    Tendsto (fun k => ((F k).M : ℝ)*(F k).E) atTop (𝓝 0) ∧
    Tendsto (fun k => ((F k).M : ℝ)*(F k).q/(F k).X) atTop (𝓝 0) := by
  apply growing_power_budgets F hb (by linarith : b+(1-A+d)/2 < 0) hC hX _ _ hE hq
  · filter_upwards [hM] with k hk
    rw [hk]
    have hf := Nat.lt_floor_add_one ((k : ℝ)^b)
    linarith
  · filter_upwards [hM] with k hk
    rw [hk]
    exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms floor_power_budgets

end CollatzConjecture.PostlandingPhaseRetention
