import Collatz.Community.Ledger.ShallowMergerProduct
import Collatz.Community.Ledger.OctaveMergerLaw

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Summable variation for merger heights after depth truncation

For starts through N consider every ordered pair newly joined at
some m=H+1 in (N,2N]. Keep the pair if its incoming member exits
the H-box within the first tweedStop H shortcut steps, with all
ordinary peaks restored. Keep the entire old receiving side. Read
the fraction of surviving pairs whose new component misses 1.

* holland_compare. Deleting the other pairs from both counts changes
  every share with weights between zero and one by at most
  8*hollandFee N divided by a lower bound for the full denominator
  on the N^2 scale. This denominator stays uniformly positive.
* holland_vanish, holland_variation. The error vanishes and has a
  finite sum on disjoint doublings, even with arbitrary new marks
  in each doubling. The bound is uniform over these marks.
* holland_limit, holland_test. The truncated fraction converges to
  the same conditional probability as in OctaveMergerLaw. A zero
  limit is equivalent to Collatz and remains open.
-/

namespace CollatzConjecture.Ceiling.ShallowAgreementCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw OpenComponentPotential SummableLateMergers ShallowMergerProduct
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Only the incoming factor is truncated. The first ordinary exit
to H+1 has to occur within tweedStop H shortcut steps. -/
noncomputable def hollandJump (N H : ℕ) :=
  if SwaleActive H then 2*((swaleBox N H).filter (fun x =>
    ¬UnderCrest (tweedStop H) H x)).card*(swaleBase N H).card else 0

noncomputable def hollandAway (N H : ℕ) :=
  if Inside (H+1) (H+1) 1 then 0 else hollandJump N H

lemma holland_jump (N H : ℕ) : hollandJump N H ≤ swaleJump N H := by
  unfold hollandJump swaleJump
  split
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_filter_le ..))
  exact le_rfl

lemma holland_count (u : N ≤ H) :
    swaleJump N H - hollandJump N H ≤ 2*tweedLeft H (tweedStop H)*tweedRight H := by
  unfold swaleJump hollandJump
  by_cases a : SwaleActive H
  case neg => simp [a]
  rw [ite_eq_left a,ite_eq_left a,tweedLeft,ite_eq_left a.1]
  have z : ((swaleBox N H).filter (UnderCrest (tweedStop H) H)).card ≤
      nankeenSize H (tweedStop H) ((H+1)/3) := by
    apply card_le_card
    intro x g
    obtain ⟨e,b⟩ := mem_filter.mp g
    obtain ⟨w,j⟩ := mem_piece.mp e
    obtain ⟨l,r⟩ := mem_Icc.mp w
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r.trans u⟩,b⟩,j⟩
  have v : (swaleBase N H).card ≤ tweedRight H := by
    apply card_le_card
    intro x g
    obtain ⟨w,j⟩ := mem_piece.mp g
    obtain ⟨l,r⟩ := mem_Icc.mp w
    exact mem_piece.mpr ⟨mem_Icc.mpr ⟨l,r.trans u⟩,j⟩
  rw [← Nat.sub_mul,← Nat.mul_sub]
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans ?_ z)) v
  have t := card_filter_add_card_filter_not (s:=swaleBox N H) (UnderCrest (tweedStop H) H)
  omega

end CollatzConjecture.Ceiling.ShallowAgreementCriterion

namespace CollatzConjecture.Ceiling.ShallowAgreementCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw OpenComponentPotential SummableLateMergers ShallowMergerProduct
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def hollandFee (N : ℕ) :=
  ∑ H ∈ Ico N (2*N), tweedProduct H (tweedStop H)

lemma holland_nn (N : ℕ) : 0 ≤ hollandFee N := sum_nonneg fun _ _ => tweed_product_nn ..

lemma holland_loss (u : H ∈ Ico N (2*N)) :
    ((swaleJump N H:ℝ)-hollandJump N H)/(N:ℝ)^2 ≤
      8*tweedProduct H (tweedStop H) := by
  obtain ⟨l,r⟩ := mem_Ico.mp u
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have t : ((H+1:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show H+1≤2*N by omega)
  have b := pow_le_pow_left₀ (by positivity) t 2
  rw [← Nat.cast_sub (holland_jump ..)]
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (holland_count l)) (sq_nonneg _)).trans ?_
  unfold tweedProduct
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
  push_cast
  ring

lemma holland_budget (N : ℕ) :
    (((∑ H ∈ Ico N (2*N), swaleJump N H:ℕ):ℝ) -
      ((∑ H ∈ Ico N (2*N), hollandJump N H:ℕ):ℝ))/(N:ℝ)^2 ≤ 8*hollandFee N := by
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,sum_div,hollandFee,mul_sum]
  exact sum_le_sum fun _ m => holland_loss m

lemma holland_small : Tendsto hollandFee atTop (𝓝 0) := by
  have e := tweed_shallow.hasSum.tendsto_sum_nat
  have a : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have t := (e.comp a).sub e
  rw [sub_self] at t
  exact t.congr (fun n => (sum_Ico_eq_sub (fun h => tweedProduct h (tweedStop h))
    (show n ≤ 2*n by omega)).symm)

end CollatzConjecture.Ceiling.ShallowAgreementCriterion

namespace CollatzConjecture.Ceiling.ShallowAgreementCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw OpenComponentPotential SummableLateMergers ShallowMergerProduct
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma holland_series (u : ℕ → ℕ) (l : ∀ i, 2 * u i ≤ u (i+1)) :
    Summable fun i => hollandFee (u i) := by
  let f := fun H => tweedProduct H (tweedStop H)
  let F := fun i => ∑ H ∈ range (u i), f H
  apply summable_of_sum_range_le (c := ∑' H, f H) (fun _ => holland_nn _)
  intro n
  have b : ∀ i, hollandFee (u i) ≤ F (i+1) - F i := by
    intro i
    have t : u i ≤ u (i+1) := by have := l i; omega
    unfold F
    rw [← sum_Ico_eq_sub f t]
    apply sum_le_sum_of_subset_of_nonneg
    · exact Ico_subset_Ico_right (l i)
    exact fun _ _ _ => tweed_product_nn ..
  refine (sum_le_sum (s:=range n) (fun i _ => b i)).trans ?_
  rw [sum_range_sub]
  exact (sub_le_self _ (sum_nonneg fun _ _ => tweed_product_nn ..)).trans
    (tweed_shallow.sum_le_tsum (range (u n)) (fun _ _ => tweed_product_nn ..))

lemma holland_ratio (a : 0 ≤ X) (b : X ≤ Y) (c : 0 < Z)
    (d : Y ≤ Z) (e : X ≤ W) (f : W-X ≤ Z-Y) :
    |X/Y-W/Z| ≤ (Z-Y)/Z := by
  have q : 0 ≤ X/Y := div_nonneg a (a.trans b)
  have t : X/Y ≤ 1 := by
    rcases (a.trans b).eq_or_lt with h|h
    · simp [← h]
    exact (div_le_iff₀ h).mpr (by simpa using b)
  have u : X/Y*Y = X := by
    rcases (a.trans b).eq_or_lt with h|h
    · have r := a.antisymm (b.trans h.ge)
      simp [← r]
    exact div_mul_cancel₀ _ h.ne'
  rw [sub_div' c.ne',abs_div,abs_of_pos c,div_le_div_iff_of_pos_right c]
  apply abs_le.mpr
  constructor
  · have := mul_nonneg q (sub_nonneg.mpr d)
    nlinarith
  have := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr d)
  nlinarith

end CollatzConjecture.Ceiling.ShallowAgreementCriterion

namespace CollatzConjecture.Ceiling.ShallowAgreementCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw OpenComponentPotential SummableLateMergers ShallowMergerProduct
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The expected value of a height statistic on the newly joined pairs. -/
noncomputable def hollandShare (J : ℕ → ℕ → ℕ) (N : ℕ) (w : ℕ → ℝ) :=
  (∑ H ∈ Ico N (2*N), w H*(J N H:ℝ)) /
    ((∑ H ∈ Ico N (2*N), J N H:ℕ):ℝ)

/-- The same error works for every statistic bounded between zero
and one. It bounds total variation of the two height samples. -/
lemma holland_compare (p : ∀ i, 0 ≤ w i) (q : ∀ i, w i ≤ 1) (u : 0 < N)
    (a : 0 < C) (b : C ≤ heathBase N (2*N) - heathBase N N) :
    |hollandShare hollandJump N w - hollandShare swaleJump N w| ≤
      8*hollandFee N/C := by
  let S := Ico N (2*N)
  let A := ((∑ H ∈ S, swaleJump N H:ℕ):ℝ)
  let B := ((∑ H ∈ S, hollandJump N H:ℕ):ℝ)
  have f : 0 < (N:ℝ)^2 := by positivity
  have t : C ≤ A/(N:ℝ)^2 := by rwa [← swale_new_sum (show N ≤ 2*N by omega)] at b
  have g : 0 < A := (mul_pos a f).trans_le ((le_div_iff₀ f).mp t)
  have z : B ≤ A := Nat.cast_le.mpr (sum_le_sum fun H _ => holland_jump N H)
  have j : ∀ H, (hollandJump N H:ℝ) ≤ swaleJump N H := fun H => Nat.cast_le.mpr (holland_jump ..)
  have m : (A-B)/A ≤ 8*hollandFee N/C := by
    rw [← div_div_div_cancel_right₀ f.ne' (A-B) A]
    exact div_le_div₀ (mul_nonneg (by norm_num) (holland_nn N)) (holland_budget N) a t
  unfold hollandShare
  refine (holland_ratio ?_ ?_ g z ?_ ?_).trans m
  · exact sum_nonneg fun H _ => mul_nonneg (p H) (by positivity)
  · unfold B
    rw [Nat.cast_sum]
    exact sum_le_sum fun H _ => mul_le_of_le_one_left (by positivity) (q H)
  · exact sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (j H) (p H)
  · unfold A B
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro H _
    rw [← mul_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (j H)) (q H)

end CollatzConjecture.Ceiling.ShallowAgreementCriterion

namespace CollatzConjecture.Ceiling.ShallowAgreementCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw OpenComponentPotential SummableLateMergers ShallowMergerProduct
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

theorem holland_vanish (p : ∀ i j, 0 ≤ g i j) (q : ∀ i j, g i j ≤ 1) :
    Tendsto (fun N => hollandShare hollandJump N (g N) -
      hollandShare swaleJump N (g N)) atTop (𝓝 0) := by
  obtain ⟨c,h,t⟩ := swale_positive
  have v := (holland_small.const_mul 8).div_const c
  rw [mul_zero,zero_div] at v
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [t,eventually_gt_atTop 0] with N w a
  exact holland_compare (p N) (q N) a h w

/-- All marked shares, with the mark allowed to change in every
octave. The total error stays finite on disjoint doublings. -/
theorem holland_variation (p : ∀ i j, 0 ≤ g i j) (q : ∀ i j, g i j ≤ 1)
    (u : ℕ → ℕ) (l : ∀ i, 2 * u i ≤ u (i+1)) (e : Tendsto u atTop atTop) :
    Summable fun i => |hollandShare hollandJump (u i) (g i) -
      hollandShare swaleJump (u i) (g i)| := by
  obtain ⟨c,h,t⟩ := swale_positive
  apply Summable.of_norm_bounded_eventually (((holland_series u l).mul_left 8).div_const c)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [e.eventually t,e.eventually (eventually_gt_atTop 0)] with i w a
  rw [Real.norm_eq_abs,abs_abs]
  exact holland_compare (p i) (q i) a h w

end CollatzConjecture.Ceiling.ShallowAgreementCriterion

namespace CollatzConjecture.Ceiling.ShallowAgreementCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw OpenComponentPotential SummableLateMergers ShallowMergerProduct
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {μ : (Set ℕ → Prop) → ℝ}

noncomputable def hollandRead (N : ℕ) :=
  ((∑ H ∈ Ico N (2*N), hollandAway N H:ℕ):ℝ) /
    ((∑ H ∈ Ico N (2*N), hollandJump N H:ℕ):ℝ)

noncomputable def hollandMark (H : ℕ) : ℝ := if Inside (H+1) (H+1) 1 then 0 else 1

lemma holland_diff :
    Tendsto (fun N => hollandRead N - swaleRead N) atTop (𝓝 0) := by
  have t := holland_vanish (g:=fun _ => hollandMark)
    (fun _ _ => by unfold hollandMark; split <;> norm_num)
    (fun _ _ => by unfold hollandMark; split <;> norm_num)
  apply t.congr
  intro N
  unfold hollandShare hollandRead swaleRead
  rw [Nat.cast_sum (f:=hollandAway N),Nat.cast_sum (f:=swaleAway N)]
  congr 2
  · apply sum_congr rfl
    intro H _
    simp [hollandAway,hollandMark,ite_mul]
  · apply sum_congr rfl
    intro H _
    simp [swaleAway,hollandMark,ite_mul]

theorem holland_limit (v : CommonLaw μ) :
    Tendsto hollandRead atTop (𝓝 (μ FellAway / μ Set.Nonempty)) := by
  simpa only [zero_add,sub_add_cancel] using holland_diff.add (swale_limit v)

theorem holland_test : Tendsto hollandRead atTop (𝓝 0) ↔
    ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 := by
  rw [← swale_test]
  constructor
  · intro h
    simpa only [sub_zero,sub_sub_cancel] using h.sub holland_diff
  intro h
  simpa only [zero_add,sub_add_cancel] using holland_diff.add h

end CollatzConjecture.Ceiling.ShallowAgreementCriterion
