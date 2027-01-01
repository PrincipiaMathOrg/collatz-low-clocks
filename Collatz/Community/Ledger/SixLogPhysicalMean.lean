import Collatz.Community.Ledger.ParityImbalanceMean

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
# The remaining upper mean in PhysicalOddCountMean

Write m = 6*N.log2 (floor, without adding one). Let w_s be the signed
parity share (2*q_s-s)/s and V the set of starts that reach 1.

* mint_uniform. The mean over 1..N of 1_V |w_s| tends to zero
  uniformly in the common date s >= m. At triple the date use
  ParityImbalanceMean. The first-hit clock makes the mass of
  eventual visitors that have not yet arrived negligible.
* mint_lower_tail. The hLow argument of the community theorem
  collatz_of_cofinal_physical_oddCount_mean holds unconditionally.
  Use the project's 52 percent separator and the above estimate.
* mint_collatz. Apply that theorem directly with just hMean.
* mint_test. The unaltered hMean is equivalent to all of Collatz.
* mint_band. For d the density visiting 1, (1-d)/25-o(1) <= mean w_m
  <= mean |w_m| <= 1-d+o(1).
* mint_sign. A cofinal upper error delta in the physical odd share
  suffices for the visit inequality through K >= 16 if
  2*branches K*(50*delta)^2 <= 1.
* mint_suffix_test. For N=2^k it suffices to upper bound by o(k)
  the sum of the signed parity fractions in columns k to 6k-1
  on an unbounded sequence. This bound is also necessary.

This uses PhysicalOddCountCriterion, PhysicalOddCountMean,
FirstHitGaussian and UniformSurvivalClock. The cofinal upper
bound is still open.
-/

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

def mintDate (N : ℕ) := 6*N.log2

lemma mint_clock (q : 1 < N) : 0 < N.log2 :=
  (Nat.le_log2 (by omega : N ≠ 0)).2 (show 2^1 ≤ N by omega)

lemma mint_length (q : 1 < N) : 8*crocusBits N ≤ 3*mintDate N := by
  have b := mint_clock q
  rw [mintDate,crocusBits,← Nat.log2_eq_log_two]
  omega

lemma mint_pos (q : 1 < N) : 0 < mintDate N := by
  rw [mintDate]
  exact Nat.mul_pos (by decide) (mint_clock q)

lemma mint_rate : Real.log 2 < 5*scale := by
  have v := Real.log_lt_log (by positivity : (0:ℝ) < 2^2)
    (by norm_num : (2:ℝ)^2 < (4/3)^5)
  rw [Real.log_pow,Real.log_pow] at v
  norm_num at v
  rw [scale]
  linarith only [v]

lemma mint_margin (h : 2^11 ≤ N) :
    (crocusBits N:ℝ)*scale/2 ≤ scale*mintDate N - Real.log N := by
  have b := crocus_height (show 0 < N by omega) le_rfl
  have v := mul_le_mul_of_nonneg_left mint_rate.le (Nat.cast_nonneg (α:=ℝ) (crocusBits N))
  have p := (Nat.le_log2 (by omega : N ≠ 0)).2 h
  have t := mul_le_mul_of_nonneg_right
    (by exact_mod_cast p : (11:ℝ) ≤ N.log2) scale_pos.le
  rw [mintDate]
  rw [crocusBits,← Nat.log2_eq_log_two] at b v ⊢
  push_cast at b v ⊢
  linarith only [v,b,t]

theorem mint_late : Tendsto (fun N => gaugeDate N (mintDate N)) atTop atTop := by
  have s := scale_pos
  have p := Real.log_pos (by norm_num : (1:ℝ)<3)
  have t := crocus_unbounded.const_mul_atTop
    (by positivity : 0 < 16*scale/(Real.log 3/2))
  refine tendsto_atTop_mono' atTop ?_ t
  filter_upwards [eventually_ge_atTop (2^11:ℕ)] with N h
  rw [gaugeDate,harborTime,div_mul_eq_mul_div,div_le_div_iff_of_pos_right
    (half_pos (Real.log_pos (by norm_num : (1:ℝ)<3))),crocusCap,crocusRoot]
  have v := mul_le_mul_of_nonneg_right (mint_margin h) (crocus_pos (show 1<N by omega)).le
  rw [crocusRoot] at v
  linarith only [v]

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

noncomputable def mintEarly (N : ℕ) :=
  positiveStartsFraction (GaugeHit {1} (mintDate N)) N

/-- The visitors yet to arrive by the six-log deadline have vanishing density. -/
theorem mint_early (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto mintEarly atTop (𝓝 ρ) := by
  have v : Tendsto (positiveStartsFraction (AshReach {1})) atTop (𝓝 ρ) := by
    rw [ash_home];exact a
  have g := (gauge_top.comp mint_late).const_mul ρ
  rw [mul_one] at g
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [eventually_gt_atTop 1,gauge_first ash_one v (half_pos e),
    Metric.tendsto_nhds.mp g _ (half_pos e)] with N l q h
  rw [Real.dist_eq] at h
  change |ρ * harborPhi (gaugeDate N (mintDate N))-ρ| < ε/2 at h
  rw [Real.dist_eq,mintEarly,gauge_fraction l]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (q _) h).trans_eq (add_halves ε))

noncomputable def mintPart (s x : ℕ) : ℝ :=
  if AshReach {1} x then |fernShare x s| else 0

noncomputable def mintCost (N s : ℕ) :=
  (∑ x ∈ range N, mintPart s (x+1))/N

lemma mint_nn (s x : ℕ) : 0 ≤ mintPart s x := by
  unfold mintPart
  split <;> positivity

lemma mint_sum_nn (N s : ℕ) : 0 ≤ mintCost N s :=
  div_nonneg (sum_nonneg (fun _ _ => mint_nn _ _)) (Nat.cast_nonneg N)

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

lemma mint_point (q : 1 < N) (p : 0 < ε) (b : ε ≤ 1/256)
    (l : 8*crocusBits N ≤ s) (h : 0 < x) (m : x ≤ N) :
    mintPart s x ≤ ((if AshReach {1} x then (1:ℝ) else 0)+ε -
      (if crocusGap x s*crocusRoot N ≤ fernCut N ε then (1:ℝ) else 0)) +
      (if crocusGap x s*crocusRoot N ≤ -fernCut N ε then (1:ℝ) else 0) := by
  rw [mintPart]
  by_cases v : AshReach {1} x
  · rw [ite_eq_left v,ite_eq_left v]
    exact fern_point_high q p l x
  have u : fernCut N ε ≤ crocusCap N :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) (crocus_pos q).le) (by linarith only [b])
  have g : ¬ crocusGap x s*crocusRoot N ≤ fernCut N ε := fun r =>
    v (crocus_visits h m l (crocus_cap q (r.trans u))).1
  rw [ite_eq_right v,ite_eq_right v,ite_eq_right g]
  split <;> linarith only [p]

lemma mint_sum (q : 1 < N) (p : 0 < ε) (b : ε ≤ 1/256) (l : 8*crocusBits N ≤ s) :
    mintCost N s ≤ basinOneFraction N+ε-crocusLaw N (fun _ => s) (fernCut N ε)
      + crocusLaw N (fun _ => s) (-fernCut N ε) := by
  have n : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have f := sum_le_sum (s:=range N) fun x hx =>
    mint_point q p b l (Nat.succ_pos x) (mem_range.mp hx)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_boole,sum_boole,sum_boole,ash_home] at f
  have t := div_le_div_of_nonneg_right f (Nat.cast_nonneg N)
  rw [add_div,sub_div,add_div,mul_comm (N:ℝ),mul_div_cancel_right₀ _ n] at t
  exact t

theorem mint_visitors (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (r : 0 < η) :
    ∀ᶠ N in atTop, ∀ s ≥ 8*crocusBits N, mintCost N s < η := by
  let c := min ((1:ℝ)/256) (η/5)
  have p : 0 < c := by unfold c; positivity
  have b : c ≤ 1/256 := min_le_left _ _
  have g : c ≤ η/5 := min_le_right _ _
  filter_upwards [eventually_gt_atTop 1,fern_tails a p b p,
    Metric.tendsto_nhds.mp a c p] with N l v w
  rw [Real.dist_eq,abs_lt] at w
  intro s d
  obtain ⟨u,h⟩ := v (fun _ => s) (fun _ _ _ => d)
  rw [abs_lt] at u h
  linarith only [mint_sum l p b d,g,p,h,u,w]

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

lemma mint_triple (g : GaugeHit {1} s x) :
    fernShare x s = 3 * fernShare x (3*s) := by
  obtain ⟨i,p,b⟩ := g
  have v : shortcutStep^[i] x = 1 := mem_singleton.mp b
  have h : shortcutOddCount (3*s) x = shortcutOddCount s x + s := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [show 3*(i+r) = i+(r+2*(i+r)) by omega,shortcutOddCount_iterate_add,
      shortcutOddCount_iterate_add i r,v,crocus_ones,crocus_ones]
    omega
  rw [fernShare,fernShare,crocusGap,crocusGap,h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_div_assoc,div_mul_eq_div_div]
  ring

lemma mint_paid (l : mintDate N ≤ s) (h : 0 < s) (x : ℕ) :
    mintPart s x ≤ 3 * mintPart (3*s) x +
      (if AshReach {1} x then (1:ℝ) else 0) -
      (if GaugeHit {1} (mintDate N) x then (1:ℝ) else 0) := by
  by_cases g : GaugeHit {1} (mintDate N) x
  · have v := ((gauge_hit _ _ _).mp g).1
    have d : GaugeHit {1} s x := (gauge_hit _ _ _).mpr ⟨v,((gauge_hit _ _ _).mp g).2.trans l⟩
    simp only [mintPart,ite_eq_left v,ite_eq_left g,add_sub_cancel_right,
      mint_triple d,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact le_rfl
  rw [ite_eq_right g,sub_zero]
  have u := mint_nn (3*s) x
  by_cases v : AshReach {1} x
  · rw [ite_eq_left v,mintPart,ite_eq_left v]
    linarith only [u,fern_share x h]
  rw [ite_eq_right v,mintPart,ite_eq_right v]
  linarith only [u]

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

lemma mint_transfer (p : 1 < N) (l : mintDate N ≤ s) :
    mintCost N s ≤ 3 * mintCost N (3*s) + basinOneFraction N - mintEarly N := by
  have b := sum_le_sum (s:=range N) fun x _ =>
    mint_paid l ((mint_pos p).trans_le l) (x+1)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole,ash_home] at b
  have v := div_le_div_of_nonneg_right b (Nat.cast_nonneg N)
  rw [sub_div,add_div,mul_div_assoc] at v
  exact v

/-- Only absolute bias on the eventual visitors is charged.
Every date at and beyond the physical six-log date is covered. -/
theorem mint_uniform (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (r : 0 < η) :
    ∀ᶠ N in atTop, ∀ s ≥ mintDate N, mintCost N s < η := by
  have p := show 0 < η/6 by positivity
  filter_upwards [eventually_gt_atTop 1,mint_visitors a p,
    Metric.tendsto_nhds.mp a _ p, Metric.tendsto_nhds.mp (mint_early a) _ p] with N l v w h
  rw [Real.dist_eq,abs_lt] at w h
  intro s d
  have g := v (3*s) ((mint_length l).trans (Nat.mul_le_mul_left 3 d))
  linarith only [g,w,h,mint_transfer l d,r]

theorem mint_limit (a : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto (fun N => mintCost N (mintDate N)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [mint_uniform a e] with N h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mint_sum_nn _ _)]
  exact h _ le_rfl

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

def MintSeparate (N : ℕ) :=
  ∀ x : ℕ, 0 < x → x ≤ N →
    (shortcutOddCount (mintDate N) x : ℝ) ≤ (13/25:ℝ)*mintDate N → ReachesOne x

lemma mint_separate : ∀ᶠ N in atTop, MintSeparate N :=
  eventually_reachesOne_of_shortcut_oddCount_six_log_le

lemma mint_small (g : MintSeparate N) (p : 0 < ε) (q : 1 < N)
    (l : 0 < x) (h : x ≤ N) :
    2*ε * (if (shortcutOddCount (mintDate N) x:ℝ) < (1/2-ε)*mintDate N
      then (1:ℝ) else 0) ≤ mintPart (mintDate N) x := by
  split
  next v =>
    have b : (0:ℝ) < mintDate N := by exact_mod_cast mint_pos q
    have r : AshReach {1} x := by
      rw [ash_home]
      exact g x l h (by linarith only [v,b,mul_pos p b])
    rw [mintPart,ite_eq_left r,mul_one]
    apply le_trans _ (neg_le_abs _)
    rw [le_neg,fernShare,div_le_iff₀ b,crocusGap]
    linarith only [v]
  rw [mul_zero]
  exact mint_nn _ _

lemma mint_negative (g : MintSeparate N) (p : 0 < ε) (q : 1 < N) :
    2*ε * positiveStartsFraction (fun x =>
      (shortcutOddCount (mintDate N) x:ℝ) < (1/2-ε)*mintDate N) N ≤
        mintCost N (mintDate N) := by
  have b := sum_le_sum (s:=range N) fun x hx =>
    mint_small g p q (Nat.succ_pos x) (mem_range.mp hx)
  rw [← mul_sum,sum_boole] at b
  have v := div_le_div_of_nonneg_right b (Nat.cast_nonneg N)
  rw [mul_div_assoc] at v
  exact v

/-- This discharges the lower-tail hypothesis of the project's
collatz_of_cofinal_physical_oddCount_mean without a prefix assumption. -/
theorem mint_lower_tail :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      positiveStartsFraction (fun n => (shortcutOddCount (6 * Y.log2) n : ℝ) <
        (1 / 2 - ε) * (6 * Y.log2 : ℕ)) Y ≤ δ := by
  obtain ⟨f,a⟩ := density_list
  intro ε p δ h
  have u : Tendsto basinOneFraction atTop (𝓝 (f 1)) := a 1
  filter_upwards [eventually_gt_atTop 1,mint_separate,
    mint_uniform u (by positivity : 0 < 2*ε*δ)] with N l g v
  exact le_of_mul_le_mul_left ((mint_negative g p l).trans (v _ le_rfl).le) (by positivity)

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

/-- The remaining hypothesis from PhysicalOddCountMean, unchanged. -/
def MintUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ Y ≥ N₀,
    physicalOddCountMean (6 * Y.log2) Y ≤ (1 / 2 + ε) * (6 * Y.log2 : ℕ)

theorem mint_collatz (h : MintUpper) :
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 :=
  collatz_of_cofinal_physical_oddCount_mean mint_lower_tail h

lemma mint_to_mean (p : 0 < N) (l : 0 < s) :
    physicalOddCountMean s N ≤ (1/2+ε)*s ↔ fernMean N (fun _ => s) ≤ 2*ε := by
  rw [fern_physical p,div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

lemma mint_point_upper (s x : ℕ) (g : 0 < s) :
    |fernShare x s| ≤ mintPart s x + 1 - (if AshReach {1} x then (1:ℝ) else 0) := by
  rw [mintPart]
  split
  · rw [add_sub_cancel_right]
  simpa only [zero_add,sub_zero] using fern_share x g

lemma mint_abs_upper (p : 0 < N) (g : 0 < s) :
    fernAbs N (fun _ => s) ≤ mintCost N s + 1 - basinOneFraction N := by
  have n : (N:ℝ) ≠ 0 := by positivity
  have b := sum_le_sum (s:=range N) fun x _ => mint_point_upper s (x+1) g
  rw [sum_sub_distrib,sum_add_distrib,sum_boole,sum_const,card_range,nsmul_eq_mul,mul_one,
    ash_home] at b
  have v := div_le_div_of_nonneg_right b (Nat.cast_nonneg N)
  rw [sub_div,add_div,div_self n] at v
  exact v

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

lemma mint_point_lower (g : MintSeparate N) (q : 1 < N)
    (l : 0 < x) (h : x ≤ N) :
    (1-(if AshReach {1} x then (1:ℝ) else 0))/25 - mintPart (mintDate N) x ≤
      fernShare x (mintDate N) := by
  rw [mintPart]
  split
  · rw [sub_self,zero_div,zero_sub]
    exact neg_abs_le _
  next v =>
    have w : ¬ (shortcutOddCount (mintDate N) x : ℝ) ≤ (13/25:ℝ)*mintDate N := by
      intro r
      rw [ash_home] at v
      exact v (g x l h r)
    have b := mint_pos q
    rw [sub_zero,sub_zero,fernShare,le_div_iff₀ (by positivity),crocusGap]
    linarith only [w]

lemma mint_signed_lower (g : MintSeparate N) (q : 1 < N) :
    (1-basinOneFraction N)/25 - mintCost N (mintDate N) ≤
      fernMean N (fun _ => mintDate N) := by
  have n : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have f := sum_le_sum (s:=range N) fun x hx =>
    mint_point_lower g q (Nat.succ_pos x) (mem_range.mp hx)
  rw [sum_sub_distrib,← sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_one,sum_boole,ash_home] at f
  have t := div_le_div_of_nonneg_right f (Nat.cast_nonneg N)
  rw [sub_div,div_right_comm (b:=(25:ℝ)),sub_div,div_self n] at t
  exact t

theorem mint_band (a : Tendsto basinOneFraction atTop (𝓝 ρ)) (r : 0 < η) :
    ∀ᶠ N in atTop, (1-ρ)/25 - η < fernMean N (fun _ => mintDate N) ∧
      fernAbs N (fun _ => mintDate N) < 1-ρ+η := by
  filter_upwards [eventually_gt_atTop 1,mint_separate,mint_uniform a (half_pos r),
    Metric.tendsto_nhds.mp a _ (half_pos r)] with N l g v w
  rw [Real.dist_eq,abs_lt] at w
  have t := v _ le_rfl
  constructor
  · linarith only [mint_signed_lower g l,t,w,r]
  linarith only [mint_abs_upper (show 0<N by omega) (mint_pos l),t,w]

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

theorem mint_converse (q : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)
    (r : 0 < η) :
    ∀ᶠ N in atTop, ∀ s ≥ mintDate N, fernAbs N (fun _ => s) < η := by
  obtain ⟨f,p⟩ := density_list
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have z := (crocus_lower a 0).mp (crocus_flexible.mpr q)
  filter_upwards [eventually_gt_atTop 1,mint_uniform a (half_pos r),
    Metric.tendsto_nhds.mp a _ (half_pos r)] with N l v w
  rw [Real.dist_eq,abs_lt] at w
  intro s d
  linarith only [mint_abs_upper (show 0<N by omega) ((mint_pos l).trans_le d),v s d,w,z]

theorem mint_test : MintUpper ↔
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  refine ⟨mint_collatz,?_⟩
  intro q ε e A
  obtain ⟨N,l,p,v⟩ := ((eventually_ge_atTop A).and ((eventually_gt_atTop 1).and
    (mint_converse q (show 0 < 2*ε by positivity)))).exists
  refine ⟨N,l,(mint_to_mean (show 0<N by omega) (mint_pos p)).mpr ?_⟩
  exact ((le_abs_self _).trans (fern_between _ _)).trans (v _ le_rfl).le

theorem mint_force (a : Tendsto basinOneFraction atTop (𝓝 ρ))
    (h : ∀ A : ℕ, ∃ N ≥ A, physicalOddCountMean (mintDate N) N ≤ (1/2+δ)*mintDate N) :
    1-ρ ≤ 50*δ := by
  by_contra! p
  let c := (1-ρ)/25 - 2*δ
  have b : 0 < c := by unfold c; linarith only [p]
  obtain ⟨A,u⟩ := eventually_atTop.1 ((eventually_gt_atTop 1).and (mint_band a b))
  obtain ⟨N,l,w⟩ := h A
  obtain ⟨v,f,_⟩ := u N l
  have g := (mint_to_mean (show 0<N by omega) (mint_pos v)).mp w
  unfold c at f
  linarith only [f,g]

theorem mint_sign (p : DensityList f) (k : 16 ≤ K)
    (z : 2*branches K*(50*δ)^2 ≤ (1:ℝ))
    (h : ∀ A : ℕ, ∃ N ≥ A, physicalOddCountMean (mintDate N) N ≤ (1/2+δ)*mintDate N) :
    targetExcess K f ≤ 0 := by
  have a : Tendsto basinOneFraction atTop (𝓝 (f 1)) := p 1
  have g : 0 ≤ 1-f 1 := sub_nonneg.mpr (le_of_tendsto' a fun n => prob_le n _)
  exact certified_by_density p k ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ g (mint_force a h) 2) (by positivity)).trans z)

end CollatzConjecture.Ceiling.SixLogPhysicalMean

namespace CollatzConjecture.Ceiling.SixLogPhysicalMean
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork HarmonicLevels HarmonicClockLaw FirstHitGaussian UniformSurvivalClock LateParityMajority ParityImbalanceMean
open FourthLevelFlux (scale scale_pos)
open CertifiedTargetMargin (branches prob_le)
open StoppingDateMargin (certified_by_density)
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

lemma mint_power (k : ℕ) : mintDate (2^k) = k+5*k := by
  rw [mintDate,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)];omega

/-- Only the 5k input columns starting at column k. -/
def MintSuffix : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ k ≥ A, fernSuffix k (5*k) ≤ ε*k

lemma mint_dyadic (k : ℕ) :
    physicalOddCountMean (mintDate (2^k)) (2^k) ≤ (1/2+ε)*mintDate (2^k) ↔
      fernSuffix k (5*k) ≤ (12*ε)*k := by
  rw [mint_power,fern_split,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem mint_suffix_test : MintSuffix ↔
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro h
    apply mint_collatz
    intro ε e A
    obtain ⟨k,l,v⟩ := h (12*ε) (by positivity) (A+1)
    exact ⟨2^k,(show A ≤ k by omega).trans Nat.lt_two_pow_self.le,
      (mint_dyadic k).mpr v⟩
  intro q ε e A
  obtain ⟨R,g⟩ := eventually_atTop.1 (mint_converse q (show 0<ε/6 by positivity))
  let k := R+A+1
  have b : 0 < k := by unfold k;omega
  have t := g (2^k) ((show R ≤ k by unfold k;omega).trans Nat.lt_two_pow_self.le)
    (k+5*k) (mint_power k).le
  have f := ((le_abs_self _).trans (fern_between _ _)).trans_lt t
  rw [fern_dyadic,div_lt_iff₀ (by positivity),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at f
  refine ⟨k,by unfold k;omega,?_⟩
  linarith only [f]

end CollatzConjecture.Ceiling.SixLogPhysicalMean
