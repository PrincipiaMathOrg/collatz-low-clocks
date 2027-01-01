import Collatz.Community.Ledger.TiltedMeasureComparison
import Collatz.Community.Ledger.SingleRangeRecordLaw
import Collatz.Community.Ledger.StoppingDateMargin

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
# A finite suffix clock for the missing parent inequality

Run the shortcut T from x to 1. At every suffix starting at date i,
test whether the remaining time t-i is at most
b + log_(1/C)(T^[i] x). Use one common slack b >= 0.

* yarn_finite, yarn_check, yarn_admit. Testing this requires only a
  finite horizon. For rational slopes both the path test and plain
  retained list use integer comparisons, including equality.
* yarn_restart. The entire pass or fail label is preserved at the
  first plain C-stop. Compare the inequalities for the earlier
  suffixes with the one at the stop. This works even on a miss.
* yarn_transfer, yarn_upper. At any slack, the reciprocal charge of
  unresolved plain units through M, plus a geometric tail, bounds
  the true density missing 1 up to a constant. yarn_range gives the
  two-sided limiting comparison on every increasing diagonal.
* yarn_parent, yarn_threshold. Set C = 999999/1000000. For every
  sufficiently large n, a nonnegative signed test at any cutoff
  from 16 through 4^n forces both the unresolved charge and the
  actual proportion failing through M to exceed B / 2^n, for an
  absolute B > 0. This holds for every M >= 2^(20*n) and every b.

No effective onset or numerical value of B. The cofinal upper
bound in yarn_cofinal remains to be proved.
-/

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The suffix starting at i pays for the remaining shortcut steps using
its own size. One common slack b is allowed in every such comparison. -/
def YarnAt (C : ℝ) (b x t : ℕ) :=
  T^[t] x = 1 ∧ ∀ i ≤ t, C^b ≤ C^(t-i)*(T^[i] x:ℝ)

def YarnHome (C : ℝ) (b x : ℕ) := ∃ t, YarnAt C b x t

lemma yarn_after (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P camletLog s x y) (a : T^[t] x = 1) : s ≤ t := by
  by_contra! h
  have g : 0 < x := by
    by_contra! q
    have r : x = 0 := by omega
    rw [r] at a
    have e : T^[t] 0 = 0 := Function.iterate_fixed (show T 0=0 by rfl) t
    omega
  have f := (v.record camlet_log c d).2 t h
  have u := tilt_first_pos g v
  omega

lemma yarn_shift (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P camletLog s x y) (a : YarnAt C b x t) :
    YarnAt C b y (t-s) := by
  have u := yarn_after c d v a.1
  refine ⟨by rw [← v.endpt,← Function.iterate_add_apply,Nat.sub_add_cancel u,a.1],?_⟩
  intro i l
  rw [← v.endpt,← Function.iterate_add_apply,show t-s-i=t-(i+s) by omega]
  exact a.2 _ (by omega)

lemma yarn_extend (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P camletLog s x y) (a : YarnAt C b y t) :
    YarnAt C b x (t+s) := by
  refine ⟨by rw [Function.iterate_add_apply,v.endpt,a.1],?_⟩
  intro i l
  rcases lt_or_ge i s with u|u
  · have w := mul_le_mul_of_nonneg_left (v.line camlet_log c d u).le (pow_pos c t).le
    rw [← mul_assoc,← pow_add,← Nat.add_sub_assoc u.le] at w
    have h := a.2 0 (Nat.zero_le _)
    rw [Nat.sub_zero,Function.iterate_zero_apply] at h
    exact h.trans w
  have w := a.2 (i-s) (by omega)
  rw [← v.endpt,← Function.iterate_add_apply,Nat.sub_add_cancel u,
    show t-(i-s)=t+s-i by omega] at w
  exact w

theorem yarn_restart (c : 0 < C) (d : C < 1)
    (v : CamletFirst C P camletLog s x y) (b : ℕ) :
    YarnHome C b x ↔ YarnHome C b y :=
  ⟨fun ⟨_,a⟩ => ⟨_,yarn_shift c d v a⟩,fun ⟨_,a⟩ => ⟨_,yarn_extend c d v a⟩⟩

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

lemma yarn_bound (c : 0 < C) (d : C < 1) (u : x < 2^L)
    (r : C^m ≤ 1/2) (p : YarnAt C b x t) : t < b+m*L := by
  by_contra! h
  have a := p.2 0 (Nat.zero_le _)
  rw [Nat.sub_zero,Function.iterate_zero_apply] at a
  have z : C^t ≤ C^b*((1:ℝ)/2)^L := by
    refine (pow_le_pow_of_le_one c.le d.le h).trans ?_
    rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos c m).le r _) (by positivity)
  have f : (x:ℝ) < 2^L := by exact_mod_cast u
  have v := a.trans (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg x))
  have q := v.trans_lt (mul_lt_mul_of_pos_left f (by positivity))
  rw [mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ (by norm_num),one_pow,mul_one] at q
  exact lt_irrefl _ q

theorem yarn_finite (c : 0 < C) (d : C < 1) (u : x < 2^L)
    (r : C^m ≤ 1/2) (b : ℕ) :
    YarnHome C b x ↔ ∃ t < b+m*L, YarnAt C b x t :=
  ⟨fun ⟨t,a⟩ => ⟨t,yarn_bound c d u r a,a⟩,fun ⟨t,_,a⟩ => ⟨t,a⟩⟩

lemma yarn_relax (c : 0 < C) (d : C < 1) (p : YarnHome C b x) (h : b ≤ k) :
    YarnHome C k x := by
  obtain ⟨t,e,w⟩ := p
  exact ⟨t,e,fun i l => (pow_le_pow_of_le_one c.le d.le h).trans (w i l)⟩

lemma yarn_short (c : 0 < C) (d : C < 1) (e : T^[t] x = 1) (p : t ≤ b) :
    YarnHome C b x := by
  refine ⟨t,e,fun i l => ?_⟩
  have u : 0 < x := by
    by_contra! h
    have r : x = 0 := by omega
    rw [r] at e
    have a : T^[t] 0 = 0 := Function.iterate_fixed (show T 0=0 by rfl) t
    omega
  have s : 0 < T^[i] x := Nat.pos_of_ne_zero fun z => by
    have q := lower_clock x i
    rw [z,mul_zero] at q
    omega
  exact (pow_le_pow_of_le_one c.le d.le (show t-i ≤ b by omega)).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_le_of_lt s))

theorem yarn_one (c : 0 < C) (d : C < 1) (x : ℕ) :
    ReachesOne x ↔ ∃ b, YarnHome C b x := by
  constructor
  · intro l
    have v : ∃ t, T^[t] x = 1 := (reachesOne_iff_shortcut x).mp l
    obtain ⟨t,e⟩ := v
    exact ⟨_,yarn_short c d e le_rfl⟩
  · rintro ⟨_,t,h,_⟩
    exact (reachesOne_iff_shortcut x).mpr ⟨t,h⟩

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def yarnFail (C : ℝ) (b x : ℕ) := FourthLevelFlux.flag (¬YarnHome C b x)

lemma yarn_test (g : TiltSlope C) (b : ℕ) :
    TiltTest C (fun _ => True) (yarnFail C b) := by
  refine ⟨?_,?_,fun _ l => False.elim (l trivial)⟩
  · intro x
    unfold yarnFail FourthLevelFlux.flag
    split <;> norm_num
  intro t x y v
  rw [yarnFail,yarnFail,yarn_restart g.pos g.short v b]

lemma yarn_miss (g : TiltSlope C) (b x : ℕ) :
    tiltMiss x ≤ yarnFail C b x := by
  have t : YarnHome C b x → ReachesOne x := fun a => (yarn_one g.pos g.short x).mpr ⟨b,a⟩
  by_cases a : ReachesOne x
  · simpa only [tiltMiss,FourthLevelFlux.flag,a,not_true_eq_false,ite_false] using ((yarn_test g b).rangeF x).1
  simp [tiltMiss,yarnFail,FourthLevelFlux.flag,a,mt t a]

noncomputable def yarnWeight (C : ℝ) (b M : ℕ) :=
  tiltCost C (fun _ => True) M (yarnFail C b)

noncomputable def yarnMean (C : ℝ) (b N : ℕ) :=
  (∑ x ∈ Icc 1 N, yarnFail C b x)/(N:ℝ)

theorem yarn_share (g : TiltSlope C) (v : DescentPrices C X Y) (u : 0 < N) (b : ℕ) :
    X*yarnWeight C b N ≤ yarnMean C b N ∧
    yarnMean C b N ≤ Y*yarnWeight C b N+positiveStartsFraction (MoreenBad C) N :=
  tilt_linear g tilt_plain (yarn_test g b) v u

theorem yarn_smaller (g : TiltSlope C) (e : b ≤ k) (p : M ≤ N) :
    yarnWeight C k M ≤ yarnWeight C b N := by
  refine le_trans ?_ (tilt_cost_mono (yarn_test g b) p)
  unfold yarnWeight tiltCost
  refine sum_le_sum ?_
  intro x _
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg x)
  by_cases a : YarnHome C b x
  · simp [yarnFail,FourthLevelFlux.flag,a,yarn_relax g.pos g.short a e]
  have z := ((yarn_test g k).rangeF x).2
  simpa only [yarnFail,FourthLevelFlux.flag,a,not_false_eq_true,ite_true] using z

lemma yarn_gap (g : TiltMoment C α) (w : TiltTest C (fun _ => True) f)
    (u : 2^k ≤ M) (N : ℕ) :
    tiltCost C (fun _ => True) N f ≤ tiltCost C (fun _ => True) M f+meltonTail C α k := by
  let A := tiltList C (fun _ => True) N
  let B := tiltList C (fun _ => True) M
  have a : ∀ x ∈ A \ B, 2^k ≤ x := by
    intro x h
    obtain ⟨l,r⟩ := mem_sdiff.mp h
    obtain ⟨q,_,p,b,d⟩ := tilt_list.mp l
    exact u.trans (le_of_not_gt fun t => r (tilt_list.mpr ⟨q,t.le,p,b,d⟩))
  have b : targetFee (A \ B) ≤ meltonTail C α k :=
    melton_plain_tail g a (fun x h => (tilt_list.mp (mem_sdiff.mp h).1).2.2.2.2)
  have m : (∑ x ∈ A \ B, f x/(x:ℝ)) ≤ targetFee (A \ B) :=
    sum_le_sum fun x _ => div_le_div_of_nonneg_right (w.rangeF x).2 (Nat.cast_nonneg _)
  change (∑ x ∈ A, f x/(x:ℝ)) ≤ (∑ x ∈ B, f x/(x:ℝ))+_
  rw [← sum_inter_add_sum_sdiff A B]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun x _ _ => div_nonneg (w.rangeF x).1 (Nat.cast_nonneg _))) (m.trans b)

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

theorem yarn_transfer (g : TiltMoment C α) (v : DescentPrices C X Y)
    (u : 2^k ≤ M) (h : 0 < N) (b : ℕ) :
    yarnMean C b N ≤ Y*(yarnMean C b M/X + meltonTail C α k)+
      positiveStartsFraction (MoreenBad C) N := by
  have t := g.toTiltSlope
  refine (yarn_share t v h b).2.trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_left _ v.upper.le
  refine (yarn_gap g (yarn_test t b) u N).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀ v.lower,mul_comm]
  exact (yarn_share t v (lt_of_lt_of_le (by positivity) u) b).1

lemma yarn_dominate (g : TiltSlope C) (b N : ℕ) :
    tiltCost C (fun _ => True) N tiltMiss ≤ yarnWeight C b N :=
  sum_le_sum fun y _ => div_le_div_of_nonneg_right (yarn_miss g b y) (Nat.cast_nonneg _)

lemma yarn_exact (g : TiltSlope C) (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, yarnWeight C b M = tiltCost C (fun _ => True) M tiltMiss := by
  have w : ∀ᶠ b : ℕ in atTop, ∀ x ∈ tiltList C (fun _ => True) M,
      YarnHome C b x ↔ ReachesOne x := by
    refine (eventually_all_finset _).mpr ?_
    intro x _
    by_cases v : ReachesOne x
    · obtain ⟨k,t⟩ := (yarn_one g.pos g.short x).mp v
      filter_upwards [eventually_ge_atTop k] with b l
      exact iff_of_true (yarn_relax g.pos g.short t l) v
    exact Eventually.of_forall fun b =>
      iff_of_false (fun a => v ((yarn_one g.pos g.short x).mpr ⟨b,a⟩)) v
  filter_upwards [w] with b h
  unfold yarnWeight tiltCost
  refine sum_congr rfl fun x u => ?_
  rw [yarnFail,tiltMiss,h x u]

theorem yarn_upper (g : TiltMoment C α) (v : DescentPrices C X Y) (p : DensityList f)
    (u : 2^k ≤ M) (b : ℕ) :
    1-f 1 ≤ Y*(yarnWeight C b M+meltonTail C α k) := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  obtain ⟨l,_,s⟩ := tilt_weight g.toTiltSlope tilt_plain (tilt_miss_test C) v (tilt_miss_mean a)
  refine s.trans (mul_le_mul_of_nonneg_left (le_of_tendsto' l ?_) v.upper.le)
  intro N
  exact (yarn_gap g (tilt_miss_test C) u N).trans
    (add_le_add_left (yarn_dominate g.toTiltSlope b M) _)

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Every diagonal with increasing sample and slack has the same
reciprocal limit. No upper constraint on either index. -/
theorem yarn_limit (g : TiltMoment C α) (v : DescentPrices C X Y) (p : DensityList f)
    (F G : ℕ → ℕ) (u : Tendsto F atTop atTop) (r : Tendsto G atTop atTop) :
    Tendsto (fun n => yarnWeight C (F n) (G n)) atTop
      (𝓝 (tiltWeight C (fun _ => True) tiltMiss)) := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  obtain ⟨l,_,_⟩ := tilt_weight g.toTiltSlope tilt_plain (tilt_miss_test C) v (tilt_miss_mean a)
  have w := tilt_cost_mono (tilt_miss_test C)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨k,t⟩ := ((melton_zero g).eventually (gt_mem_nhds e)).exists
  filter_upwards [u.eventually (yarn_exact g.toTiltSlope (2^k)),
    (l.comp r).eventually (lt_mem_nhds
      (show tiltWeight C (fun _ => True) tiltMiss - ε <
        tiltWeight C (fun _ => True) tiltMiss by linarith))] with i h b
  rw [Real.dist_eq,abs_lt]
  constructor
  · change tiltWeight C (fun _ => True) tiltMiss - ε <
      tiltCost C (fun _ => True) (G i) tiltMiss at b
    linarith only [b,yarn_dominate g.toTiltSlope (F i) (G i)]
  have q : yarnWeight C (F i) (G i) ≤ yarnWeight C (F i) (2^k) + meltonTail C α k :=
    yarn_gap g (yarn_test g.toTiltSlope (F i)) le_rfl (G i)
  rw [h] at q
  have z : tiltCost C (fun _ => True) (2^k) tiltMiss ≤ tiltWeight C (fun _ => True) tiltMiss :=
    ge_of_tendsto l ((eventually_ge_atTop _).mono fun _ m => w m)
  linarith only [z,q,t]

theorem yarn_range (g : TiltMoment C α) (v : DescentPrices C X Y) (p : DensityList f)
    (F G : ℕ → ℕ) (u : Tendsto F atTop atTop) (r : Tendsto G atTop atTop) :
    ∃ B, Tendsto (fun n => yarnWeight C (F n) (G n)) atTop (𝓝 B) ∧
      X*B ≤ 1-f 1 ∧ 1-f 1 ≤ Y*B := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  exact ⟨_,yarn_limit g v p F G u r,
    (tilt_weight g.toTiltSlope tilt_plain (tilt_miss_test C) v (tilt_miss_mean a)).2⟩

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

theorem yarn_parent (g : TiltMoment C α) (v : DescentPrices C X Y) (p : DensityList f)
    (u : 2^k ≤ M) (l : 16 ≤ K) (t : 0 ≤ targetExcess K f) (b : ℕ) :
    (branches K:ℝ)*targetExcess K f+1 ≤
      2*branches K*(Y*(yarnWeight C b M + meltonTail C α k))^2 := by
  obtain ⟨w,a⟩ := has_cell_law
  obtain ⟨q,r⟩ := mass_bounds p a (by decide : 1 ≤ 1)
  exact (deficit p l t).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (q.trans r)) (yarn_upper g v p u b) 2)
    (by positivity))

theorem yarn_strict (g : TiltMoment C α) (v : DescentPrices C X Y) (p : DensityList f)
    (u : 2^k ≤ M) (l : 16 ≤ K)
    (a : 2*branches K*(Y*(yarnWeight C b M + meltonTail C α k))^2 < 1) :
    targetExcess K f < 0 := by
  by_contra! h
  have t := (yarn_parent g v p u l h b).trans_lt a
  exact t.not_ge (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) h))

theorem yarn_tail (v : DescentPrices frescoC X Y) (p : DensityList f)
    (u : 2^k ≤ M) (b : ℕ) :
    1-f 1 ≤ Y*(yarnWeight frescoC b M + 42*frescoR^k) :=
  (yarn_upper fresco_moment v p u b).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (fresco_tail_rate _) _) v.upper.le)

lemma yarn_pos (g : TiltSlope C) (b M : ℕ) : 0 ≤ yarnWeight C b M :=
  by
  unfold yarnWeight tiltCost
  exact sum_nonneg fun x _ => div_nonneg ((yarn_test g b).rangeF x).1 (Nat.cast_nonneg x)

lemma yarn_floor (v : DescentPrices frescoC X Y) (p : DensityList f)
    (l : 16 ≤ K) (h : K ≤ 4^n) (t : 0 ≤ targetExcess K f) (u : 2^(20*n) ≤ M) (b : ℕ) :
    1 ≤ 2^n*Y*(yarnWeight frescoC b M+42*frescoR^(20*n)) := by
  obtain ⟨w,c⟩ := has_cell_law
  obtain ⟨q,r⟩ := mass_bounds p c (by decide : 1 ≤ 1)
  have a : 0 ≤ 1-f 1 := sub_nonneg.mpr (q.trans r)
  have e : 2*(branches K:ℝ) ≤ ((2:ℝ)^n)^2 := by
    rw [← pow_mul,mul_comm n,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact_mod_cast (show 2*branches K ≤ 4^n by unfold branches;omega)
  have j := (le_add_of_nonneg_left (mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) (branches K)) t)).trans (deficit p l t)
  have m : (1:ℝ)^2 ≤ (2^n*(1-f 1))^2 := by
    rw [one_pow,mul_pow]
    exact j.trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))
  refine ((sq_le_sq₀ (by norm_num) (by positivity)).mp m).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (yarn_tail v p u b) (by positivity)

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

lemma yarn_decay (Y : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2^n*Y*(42*frescoR^(20*n)) < 1/2 := by
  have p := fresco_r.1
  have w : 2*frescoR^20 < 1 := by norm_num [frescoR]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 2*frescoR^20) w).const_mul (42*Y)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n a
  rw [mul_pow] at a
  rw [pow_mul]
  exact lt_of_eq_of_lt (by ring) a

/-- All slack choices simultaneously, including choices made using M or K. -/
theorem yarn_threshold (p : DensityList f) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ {K M : ℕ},
      16 ≤ K → K ≤ 4^n → 2^(20*n) ≤ M → 0 ≤ targetExcess K f →
        ∀ b : ℕ, B < 2^n*yarnWeight frescoC b M ∧ B < 2^n*yarnMean frescoC b M := by
  obtain ⟨X,Y,v⟩ := descent_prices fresco_slope fresco_moment.short
  have y := v.upper
  have z := v.lower
  refine ⟨min (1/(2*Y)) (X/(2*Y)),by positivity,?_⟩
  filter_upwards [yarn_decay Y] with n q
  intro K M l a u h b
  have d := yarn_floor v p l a h u b
  have e : 1/(2*Y) < 2^n*yarnWeight frescoC b M := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [q,d]
  have r := (yarn_share fresco_moment.toTiltSlope v (lt_of_lt_of_le (by positivity) u) b).1
  refine ⟨lt_of_le_of_lt (min_le_left ..) e,lt_of_le_of_lt (min_le_right ..) ?_⟩
  calc
    _ = X*(1/(2*Y)) := by ring
    _ < X*(2^n*yarnWeight frescoC b M) := mul_lt_mul_of_pos_left e z
    _ ≤ _ := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left r (by positivity)

theorem yarn_cofinal
    (h : ∀ a : ℝ, 0 < a → ∃ᶠ n : ℕ in atTop,
      ∃ (M b : ℕ), 2^(20*n) ≤ M ∧
        (2^n*yarnWeight frescoC b M ≤ a ∨ 2^n*yarnMean frescoC b M ≤ a)) :
    ∀ x : ℕ, 0 < x → ∃ t : ℕ, collatzStep^[t] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨A,u,d⟩ := yarn_threshold p
  apply (target_test p).mp
  intro K
  have r : ∀ᶠ n : ℕ in atTop, max K 16 ≤ 4^n :=
    (eventually_ge_atTop (max K 16)).mono fun n w =>
      w.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  obtain ⟨n,⟨M,b,g,j⟩,v,q⟩ := ((h A u).and_eventually (d.and r)).exists
  have l : targetExcess (max K 16) f < 0 := by
    by_contra! w
    have e := v (le_max_right ..) q g w b
    exact j.elim e.1.not_ge e.2.not_ge
  exact sub_nonpos.mp ((CertifiedTargetMargin.excess_mono_list f (le_max_left K 16)).trans l.le)

end CollatzConjecture.Ceiling.SuffixDeadlineMargin

namespace CollatzConjecture.Ceiling.SuffixDeadlineMargin
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux Fork FirstExitPredecessors Frontier CertifiedTargetMargin StoppingDateMargin PassageCount GeometricRecordClock TiltedBranchBalance GeometricSurvivalTail LocalDescentLower TiltedMeasureComparison SingleRangeRecordLaw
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The suffix comparison involves only positive integer arithmetic.
The plain retained list uses the related comparison in yarn_admit. -/
lemma yarn_poly (q : 0 < d) (a b k x : ℕ) :
    ((a:ℝ)/d)^b ≤ ((a:ℝ)/d)^k*x ↔ a^b*d^k ≤ a^k*x*d^b := by
  rw [div_pow,div_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

def YarnCheck (a d m b x : ℕ) :=
  ∃ t < b+m*(Nat.log 2 x+1), T^[t] x = 1 ∧
    ∀ i ≤ t, a^b*d^(t-i) ≤ a^(t-i)*T^[i] x*d^b

def YarnAdmit (a d x : ℕ) :=
  ¬3 ∣ x ∧ ∀ i ≤ Nat.log 2 x, a^i*x ≤ d^i*T^[i] x

theorem yarn_check (q : 0 < d) (c : 0 < (a:ℝ)/d)
    (h : (a:ℝ)/d < 1) (r : ((a:ℝ)/d)^m ≤ 1/2) (b x : ℕ) :
    YarnHome ((a:ℝ)/d) b x ↔ YarnCheck a d m b x := by
  rw [yarn_finite c h (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x) r]
  simp only [YarnAt,YarnCheck,yarn_poly q,Nat.succ_eq_add_one]

theorem yarn_admit (q : 0 < d) (a : ℕ) (u : x ∈ Icc 1 M) :
    x ∈ tiltList ((a:ℝ)/d) (fun _ => True) M ↔ YarnAdmit a d x := by
  have t (i : ℕ) : ((a:ℝ)/d)^i*x ≤ (T^[i] x:ℝ) ↔ a^i*x ≤ d^i*T^[i] x := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((d:ℝ)^i)]
    exact_mod_cast Iff.rfl
  obtain ⟨p,h⟩ := mem_Icc.mp u
  rw [tilt_list,and_iff_right (show 0 < x from p),and_iff_right h,YarnAdmit]
  refine and_congr_right fun _ => ?_
  constructor
  · intro l i h
    rcases i.eq_zero_or_pos with rfl|e
    · simp
    exact (t _).mp (le_of_not_gt fun w => l.2 ⟨i,e,h,w,trivial⟩)
  intro w
  refine ⟨trivial,?_⟩
  rintro ⟨i,_,h,l,_⟩
  exact ((t i).mpr (w _ h)).not_gt l

lemma yarn_large : frescoC^1000000 ≤ 1/2 := by
  have d : 2 ≤ ((1:ℝ)+1/999999)^1000000 := by
    have q := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/999999 by norm_num) 1000000
    exact le_trans (by norm_num) q
  rw [show (1:ℝ)+1/999999=frescoC⁻¹ by norm_num [frescoC],inv_pow] at d
  rw [one_div]
  exact le_inv_of_le_inv₀ (by norm_num) d

theorem yarn_rational (b x : ℕ) :
    YarnHome frescoC b x ↔ YarnCheck 999999 1000000 1000000 b x := by
  have q : frescoC = (999999:ℕ)/(1000000:ℕ) := by norm_num [frescoC]
  have s := fresco_moment.pos
  have t := fresco_moment.short
  have l := yarn_large
  rw [q] at s t l ⊢
  exact yarn_check (by decide) s t l b x

end CollatzConjecture.Ceiling.SuffixDeadlineMargin
