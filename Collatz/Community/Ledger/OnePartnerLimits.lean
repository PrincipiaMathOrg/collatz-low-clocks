import Collatz.Community.Ledger.CrestSampleTransfer
import Collatz.Community.Ledger.OnePartnerCounts
import Collatz.Community.Ledger.TernaryAgreementLimit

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
# Hart's one-pair limits

Apply OnePartnerCounts with the visibility comparison of
CrestSampleTransfer and the diagonal limits in LinearEntranceBalance.
There is one absolute D > 0. Take any power depth tending to infinity
and eventually bounded by the bit logarithm of N divided by D+2.

* pima_hart. For each launch x through N take just the partner
  1 + ((x - 1) % (3 ^ depth)). With N the common ordinary ceiling,
  the joint exterior match and the joint interior match away from 4
  recover the two obstruction terms with one visibility factor.
* pima_escape, pima_foreign. One may permute the partners anew
  after inspecting the graph at every N.
* pima_test. Vanishing of the combined score is equivalent to
  the conjecture. The upper bound giving vanishing is open.

The sampling prescription is due to Matthew Hart, general post
20abf2aa. Starts on retained cycles have no label.
-/

namespace CollatzConjecture.Ceiling.OnePartnerLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

lemma pima_budget (v : G ⊆ ginghamRange N) :
    (∑ z ∈ G, ginghamBill N N z / N) ≤ 1 := by
  rw [← sum_div]
  refine div_le_of_le_mul₀ (by positivity) zero_le_one ?_
  rw [one_mul]
  exact (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => gingham_nonneg ..)).trans
    (gingham_budget le_rfl)

lemma pima_dot (v : G ⊆ ginghamRange N) (e : 0 < ε)
    (u : ∀ z ∈ ginghamRange N, |cuproV N N*(ginghamBill q N z/q) -
        cuproV N q*(ginghamBill N N z/N)| ≤ ε) :
    |cuproV N N*rayonCross N N q G - cuproV N q*(ginghamSum N N G/(N:ℝ)^2)| ≤ ε := by
  have t : cuproV N N*rayonCross N N q G - cuproV N q*(ginghamSum N N G/(N:ℝ)^2) =
      ∑ z ∈ G, (cuproV N N*(ginghamBill q N z/q) - cuproV N q*(ginghamBill N N z/N))*
        (ginghamBill N N z/N) := by
    rw [rayonCross,ginghamSum,sum_div,sum_div,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [div_mul_eq_div_div]
    ring
  rw [t]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ z ∈ G, ε*(ginghamBill N N z/N)) (sum_le_sum ?_) ?_
  · intro z g
    have d := div_nonneg (gingham_nonneg N N z) (Nat.cast_nonneg (α:=ℝ) N)
    rw [abs_mul,abs_of_nonneg d]
    exact mul_le_mul_of_nonneg_right (u z (v g)) d
  rw [← mul_sum]
  exact mul_le_of_le_one_right e.le (pima_budget v)

end CollatzConjecture.Ceiling.OnePartnerLimits

namespace CollatzConjecture.Ceiling.OnePartnerLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {P₁ : ℕ → ℕ}

/-- The trit depth can grow as slowly as desired, or at a fixed
positive fraction of the bit length. -/
def PimaClock (D : ℕ) (P : ℕ → ℕ) :=
  Tendsto P atTop atTop ∧ ∀ᶠ N in atTop, P N ≤ alpacaDepth (D+2) N

lemma pima_full (D : ℕ) : PimaClock D (alpacaDepth (D+2)) :=
  ⟨alpaca_depth (by omega),Eventually.of_forall fun _ => le_rfl⟩

lemma pima_period (h : PimaClock D P₁) :
    ∀ᶠ N : ℕ in atTop, 2^((D+2)*P₁ N) ≤ N := by
  filter_upwards [h.2,eventually_gt_atTop 0] with N u e
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left _ u)).trans (alpaca_size e _)

lemma pima_many (h : PimaClock D P₁) :
    Tendsto (fun N => 3^(P₁ N)) atTop (atTop : Filter ℕ) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp h.1

lemma pima_small (l : 0 < D) (h : PimaClock D P₁) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, B*3^(P₁ N) ≤ N := by
  have g : Tendsto (fun N => 2^(P₁ N)) atTop (atTop : Filter ℕ) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp h.1
  filter_upwards [g.eventually (eventually_ge_atTop B),pima_period h] with N u b
  refine ((Nat.mul_le_mul_right _ u).trans ?_).trans b
  rw [← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left ((by decide : 2*3 ≤ 2^3).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

lemma pima_below (l : 0 < D) (h : PimaClock D P₁) :
    ∀ᶠ N : ℕ in atTop, 3^(P₁ N) ≤ N := by
  simpa only [one_mul] using pima_small l h 1

end CollatzConjecture.Ceiling.OnePartnerLimits

namespace CollatzConjecture.Ceiling.OnePartnerLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {P₁ : ℕ → ℕ} {S₀ : ℕ → Finset ℕ}

/-- Only one arm has the diagonal visibility loss. -/
theorem pima_cross (l : 0 < D) (h : PimaClock D P₁)
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun N => ginghamSum N N (S₀ N)/(N:ℝ)^2) atTop (𝓝 (crestConstant^2 * X))) :
    Tendsto (fun N => rayonCross N N (3^(P₁ N)) (S₀ N)) atTop (𝓝 (crestConstant*X)) := by
  let W := fun N => cuproV N N * rayonCross N N (3^(P₁ N)) (S₀ N)
  let Z := fun N => cuproV N (3^(P₁ N)) * (ginghamSum N N (S₀ N)/(N:ℝ)^2)
  have f : Tendsto (fun N => W N - Z N) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨B,g⟩ := modal_one (half_pos e)
    filter_upwards [eventually_ge_atTop B,(pima_many h).eventually (eventually_ge_atTop B),
      pima_below l h] with N u a c
    rw [Real.dist_eq,sub_zero]
    exact (pima_dot (v N) (half_pos e) (g N _ N a u c le_rfl)).trans_lt (half_lt_self e)
  have t : Tendsto Z atTop (𝓝 (1*(crestConstant^2*X))) :=
    (cupro_small (pima_many h) (pima_small l h)).mul b
  have g : Tendsto W atTop (𝓝 (crestConstant^2*X)) := by
    have d := f.add t
    rw [zero_add,one_mul] at d
    exact d.congr fun N => sub_add_cancel _ _
  have u : 0 < crestConstant := lt_of_lt_of_le (by norm_num) crest_constant_bounds.1
  have c := g.div cupro_diagonal u.ne'
  rw [show crestConstant^2 * X / crestConstant = crestConstant * X by
    field_simp] at c
  refine c.congr' ?_
  filter_upwards [cupro_diagonal.eventually (lt_mem_nhds u)] with N q
  exact mul_div_cancel_left₀ _ (ne_of_gt q)

end CollatzConjecture.Ceiling.OnePartnerLimits

namespace CollatzConjecture.Ceiling.OnePartnerLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {P₁ : ℕ → ℕ} {S₀ : ℕ → Finset ℕ} {σ : ℕ → ℕ → ℕ}

noncomputable def pimaPairs (P : ℕ → ℕ) (σ : ℕ → ℕ → ℕ) (S : ℕ → Finset ℕ) (N : ℕ) :=
  rayonFreq N N (P N) (kashaLabel N ∘ σ N) (S N)

theorem pima_pairs (a : SarcenetLaw D Y) (h : PimaClock D P₁)
    (u : ∀ᶠ N in atTop, RayonSchedule (3^(P₁ N)) (σ N))
    (v : ∀ N, S₀ N ⊆ ginghamRange N)
    (b : Tendsto (fun N => ginghamSum N N (S₀ N)/(N:ℝ)^2) atTop (𝓝 (crestConstant^2 * X))) :
    Tendsto (pimaPairs P₁ σ S₀) atTop (𝓝 (crestConstant*X)) := by
  let G := fun N => rayonCross N N (3^(P₁ N)) (S₀ N)
  have f : Tendsto (fun N => pimaPairs P₁ σ S₀ N - G N) atTop (𝓝 0) := by
    have r : Tendsto (fun N => (1+Y)/(P₁ N:ℝ)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp h.1))
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [h.1.eventually (eventually_gt_atTop 0),pima_period h,pima_below a.scale h,
      u,r.eventually (gt_mem_nhds e)] with N l s g c t
    rw [Real.dist_eq,sub_zero]
    have w : 2^(D*P₁ N) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right _ (show D ≤ D+2 by omega))).trans s
    exact (rayon_pairs a le_rfl l w (v N) le_rfl g c).trans_lt t
  have t := f.add (pima_cross a.scale h v b)
  rw [zero_add] at t
  exact t.congr fun N => sub_add_cancel _ _

end CollatzConjecture.Ceiling.OnePartnerLimits

namespace CollatzConjecture.Ceiling.OnePartnerLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

variable {P₁ : ℕ → ℕ} {σ : ℕ → ℕ → ℕ} {μ : (Set ℕ → Prop) → ℝ}

theorem pima_escape (a : SarcenetLaw D Y) (g : CommonLaw μ) (h : PimaClock D P₁)
    (u : ∀ᶠ N in atTop, RayonSchedule (3^(P₁ N)) (σ N)) :
    Tendsto (pimaPairs P₁ σ ginghamOuter) atTop (𝓝 (crestConstant * μ Set.Infinite)) :=
  pima_pairs a h u alpaca_outer (gingham_escape g)

theorem pima_foreign (a : SarcenetLaw D Y) (g : CommonLaw μ) (h : PimaClock D P₁)
    (u : ∀ᶠ N in atTop, RayonSchedule (3^(P₁ N)) (σ N)) :
    Tendsto (pimaPairs P₁ σ ginghamInner) atTop (𝓝 (crestConstant * μ OtherFork)) :=
  pima_pairs a h u alpaca_inner (gingham_foreign g)

noncomputable def pimaScore (P : ℕ → ℕ) (σ : ℕ → ℕ → ℕ) (N : ℕ) :=
  pimaPairs P σ ginghamOuter N + 2*pimaPairs P σ ginghamInner N

theorem pima_weighted (a : SarcenetLaw D Y) (g : CommonLaw μ) (h : PimaClock D P₁)
    (u : ∀ᶠ N in atTop, RayonSchedule (3^(P₁ N)) (σ N)) :
    Tendsto (pimaScore P₁ σ) atTop (𝓝 (crestConstant * obstruction μ)) := by
  have b := (pima_escape a g h u).add ((pima_foreign a g h u).const_mul 2)
  rw [show crestConstant*μ Set.Infinite + 2*(crestConstant*μ OtherFork) =
    crestConstant*obstruction μ by unfold obstruction;ring] at b
  exact b

theorem pima_iff (a : SarcenetLaw D Y) (h : PimaClock D P₁)
    (u : ∀ᶠ N in atTop, RayonSchedule (3^(P₁ N)) (σ N)) :
    Tendsto (pimaScore P₁ σ) atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n=1 := by
  obtain ⟨μ,g⟩ := common_law
  have b := pima_weighted a g h u
  have r : 0 < crestConstant := lt_of_lt_of_le (by norm_num) crest_constant_bounds.1
  rw [← obstruction_zero_iff g]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique b l)).resolve_left r.ne'
  intro w
  rwa [w,mul_zero] at b

end CollatzConjecture.Ceiling.OnePartnerLimits

namespace CollatzConjecture.Ceiling.OnePartnerLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors EntranceClassEquidistribution ComponentContrast CommonOrbitPower OnePartnerCounts TernaryAgreementLimit CrestSampleTransfer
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

/-- Hart's one-pair limits with the literal representative
1 + ((x - 1) % (3 ^ (P N))). -/
theorem pima_hart :
    ∃ D : ℕ, 0 < D ∧ ∀ P : ℕ → ℕ, PimaClock D P →
      ∀ μ, CommonLaw μ →
        Tendsto (fun N => rayonHart N N (3^(P N)) (ginghamOuter N))
          atTop (𝓝 (crestConstant * μ Set.Infinite)) ∧
        Tendsto (fun N => rayonHart N N (3^(P N)) (ginghamInner N))
          atTop (𝓝 (crestConstant * μ OtherFork)) := by
  obtain ⟨D,Y,a⟩ := sarcenet_law
  refine ⟨D,a.scale,fun P h μ g => ?_⟩
  have t : ∀ᶠ N in atTop, RayonSchedule (3^(P N)) (rayonBase (3^(P N))) :=
    Eventually.of_forall fun _ => rayon_base (by positivity)
  exact ⟨(pima_escape a g h t).congr fun N => (rayon_hart ..).symm,
    (pima_foreign a g h t).congr fun N => (rayon_hart ..).symm⟩

/-- The order on the partners may be chosen at each ceiling. -/
theorem pima_test :
    ∃ D : ℕ, 0 < D ∧ ∀ (P : ℕ → ℕ) (σ : ℕ → ℕ → ℕ), PimaClock D P →
      (∀ᶠ N in atTop, RayonSchedule (3^(P N)) (σ N)) →
      (Tendsto (pimaScore P σ) atTop (𝓝 0) ↔
        ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n=1) := by
  obtain ⟨D,Y,a⟩ := sarcenet_law
  exact ⟨D,a.scale,fun _ _ h u => pima_iff a h u⟩

end CollatzConjecture.Ceiling.OnePartnerLimits
