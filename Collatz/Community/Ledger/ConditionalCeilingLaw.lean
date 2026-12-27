import Collatz.Community.Ledger.BareCycleBalance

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
# Cutting the graph preserves the conditional distribution of the common set

For independent uniform starts in 1,...,N let S be the unrestricted
intersection of their ordinary orbits. Observe whether their paths
already meet below a ceiling H >= N.

* heath_conditional. Given a meeting, the probability of any event
  on S tends to the corresponding unrestricted common-set law
  conditioned on eventual agreement. The estimate is uniform over
  all ceilings and all events jointly.
* heath_select gives the comparison before dividing by the observed
  fraction of agreeing pairs.
* heath_diagonal. At H=N the unnormalized law is crestConstant^2
  times the restriction of the common-set law to nonempty sets.

Uses matrix_filtration for the simultaneous peak estimate, crag_common
and the limiting landing matrix for arbitrary events, and calm_visible
for each fixed landing cell. The landing cut and the early visibility
window may be chosen independently. The assertion concerns cumulative
agreement, without conditioning on a single new height.
-/

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

noncomputable def heathRatio (N H J : ℕ) :=
  ((visibleSet N H J).card:ℝ)/N

noncomputable def heathCell (N H J R a : ℕ) :=
  positiveStartsFraction (fun x => Land R a x ∧ Visible J H x) N

lemma heath_top (N H J : ℕ) : heathRatio N H J ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl|g
  · simp [heathRatio]
  rw [heathRatio,div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul,Nat.cast_le]
  exact (card_le_card (filter_subset ..)).trans (by simp)

lemma heath_nn (N H J : ℕ) : 0 ≤ heathRatio N H J := by
  unfold heathRatio
  positivity

lemma heath_calm (R a : ℕ) : Calm (Land R a) := by
  refine late_shift (fun x => (CommonOrbitPower.flag_bounds _).1) (fun x => (CommonOrbitPower.flag_bounds _).2) R ?_
  intro x g
  exact congrArg flag (propext (cell_late g))

lemma heath_count (N H J R a : ℕ) :
    heathCell N H J R a = (((visibleSet N H J).filter (Land R a)).card:ℝ)/N := by
  rw [heathCell,← total_norm,total,← sum_boole]
  congr 1
  simp only [visibleSet,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases v : Visible J H x <;> simp [v,flag]

lemma heath_bias (c : CellLaw g) (J R a : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ H, |heathCell N H J R a - heathRatio N H J * g R a| ≤ ε := by
  have b := heath_calm R a
  obtain ⟨B,h⟩ := calm_visible b (calm_density b (c R a)) J ε e
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with N u v H
  have q := h N u H
  rw [bias_eq] at q
  rw [heath_count,heathRatio,div_mul_eq_mul_div,← sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ)),div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  exact q

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

def HeathRead (J H R : ℕ) (Q : Set ℕ → Prop) (x y : ℕ) :=
  Ceiling.Through R Q x y ∧ Visible J H x ∧ Visible J H y

lemma heath_bit (J H R : ℕ) (Q : Set ℕ → Prop) (x y : ℕ) :
    Ceiling.bit (HeathRead J H R Q x y) = ∑ p ∈ tests R Q,
      Ceiling.bit ((Land R p.1 x ∧ Visible J H x) ∧ (Land R p.2 y ∧ Visible J H y)) := by
  by_cases a : Visible J H x
  · by_cases b : Visible J H y
    · simpa only [HeathRead,a,b,and_true] using through_bit R Q x y
    simp [HeathRead,b,Ceiling.bit]
  simp [HeathRead,a,Ceiling.bit]

lemma heath_query (N J H R : ℕ) (Q : Set ℕ → Prop) :
    pairFraction (HeathRead J H R Q) N =
      readMatrix R Q (heathCell N H J R) := by
  rw [pair_sum]
  simp only [heath_bit]
  rw [sum_comm,sum_div,readMatrix]
  refine sum_congr rfl fun p _ => ?_
  rw [← pair_sum (fun x y =>
    (Land R p.1 x ∧ Visible J H x) ∧ (Land R p.2 y ∧ Visible J H y)),pairFraction_rect]
  rfl

lemma heath_unit (c : CellLaw g) (R a : ℕ) : 0 ≤ g R a ∧ g R a ≤ 1 := by
  exact ⟨ge_of_tendsto' (c R a) (fun _ => by unfold cell positiveStartsFraction;positivity),
    le_of_tendsto' (c R a) (fun _ => prob_le ..)⟩

lemma heath_product (b : |X-U₁| ≤ ε) (d : |Y-V₁| ≤ ε) (u : 0 ≤ U₁) (v : U₁ ≤ 1)
    (l : 0 ≤ Y) (r : Y ≤ 1) :
    |X*Y-U₁*V₁| ≤ 2*ε := by
  have t := abs_sub_le (X*Y) (U₁*Y) (U₁*V₁)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg u] at t
  rw [two_mul]
  exact t.trans (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) r).trans b)
    ((mul_le_of_le_one_left (abs_nonneg _) v).trans d))

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma heath_cross (c : CellLaw g) (N H J R : ℕ)
    (u : ∀ a ∈ range (R+1), |heathCell N H J R a - heathRatio N H J * g R a| ≤ ε)
    (p : ℕ × ℕ) (b : p ∈ range (R+1) ×ˢ range (R+1)) :
    |heathCell N H J R p.1 * heathCell N H J R p.2 -
      heathRatio N H J ^ 2 * (g R p.1 * g R p.2)| ≤ 2*ε := by
  rw [show heathRatio N H J ^ 2 * (g R p.1 * g R p.2) =
    (heathRatio N H J * g R p.1) * (heathRatio N H J * g R p.2) by ring]
  obtain ⟨r,s⟩ := mem_product.mp b
  obtain ⟨t,z⟩ := heath_unit c R p.1
  exact heath_product (u _ r) (u _ s) (mul_nonneg (heath_nn ..) t)
    ((mul_le_of_le_one_left t (heath_top ..)).trans z)
    (by unfold heathCell positiveStartsFraction; positivity) (prob_le ..)

lemma heath_matrix (c : CellLaw g) (J R : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ H, ∀ Q : Set ℕ → Prop,
      |pairFraction (HeathRead J H R Q) N - heathRatio N H J ^ 2 *
        readMatrix R Q (g R)| ≤ ε := by
  let S := range (R+1) ×ˢ range (R+1)
  have f : 0 < (S.card:ℝ) := by simp [S,card_product]; positivity
  let δ := ε / (S.card:ℝ) / 2
  have t : 0 < δ := by unfold δ; positivity
  have v : ∀ᶠ N in atTop, ∀ a ∈ range (R+1), ∀ H,
      |heathCell N H J R a - heathRatio N H J * g R a| ≤ δ :=
    (range (R+1)).eventually_all.mpr fun a _ => heath_bias c J R a t
  filter_upwards [v] with N h H Q
  rw [heath_query,readMatrix,readMatrix,mul_sum,← sum_sub_distrib]
  have z : tests R Q ⊆ S := filter_subset ..
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    fun p hp => heath_cross c N H J R (fun a l => h a l H) p (z hp)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (S.card:ℝ)*(2*δ) := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card z)) (by positivity)
    _ = ε := by unfold δ; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      mul_div_cancel₀ _ f.ne']

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

def HeathSome (Q : Set ℕ → Prop) (s : Set ℕ) := s.Nonempty ∧ Q s

noncomputable def heathLaw (N H : ℕ) (Q : Set ℕ → Prop) :=
  pairFraction (fun x y => Join H x y ∧ Q (Common x y)) N

lemma heath_pair (p : (x,y) ∉ mistakes N J) (a : x ∈ Icc 1 N) (b : y ∈ Icc 1 N)
    (u : N ≤ H) (v : CutPair R R x y) (Q : Set ℕ → Prop) :
    (Join H x y ∧ Q (Common x y)) ↔ HeathRead J H R (HeathSome Q) x y := by
  have t : Join H x y ↔ Same x y ∧ max (Ceiling.peak N J x) (Ceiling.peak N J y) ≤ H := by
    by_contra q
    exact p (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,H,u,q⟩)
  rw [t,max_le_iff,peak_le u,peak_le u,HeathRead,← v.query,HeathSome,common_nonempty]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

lemma heath_reduce (E : Finset (ℕ × ℕ)) (u : N ≤ H) (e : 0 ≤ ε)
    (w : ((mistakes N J).card:ℝ) ≤ ε * (N:ℝ)^2) (l : (E.card:ℝ) ≤ ε * (N:ℝ)^2)
    (r : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → CutPair R R x y)
    (Q : Set ℕ → Prop) :
    |heathLaw N H Q - pairFraction (HeathRead J H R (HeathSome Q)) N| ≤ 2*ε := by
  refine pair_error (E:=mistakes N J ∪ E) (by positivity) ?_ ?_
  · have t := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (mistakes N J) E)
    rw [Nat.cast_add] at t
    linarith only [t,w,l]
  intro x a y b z
  have v := not_or.mp (mt mem_union.mpr z)
  exact heath_pair v.1 a b u (r x a y b v.2) Q

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma heath_cut (e : 0 < ε) (K : ℕ) :
    ∃ R ≥ K, ∀ᶠ N : ℕ in atTop, ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ ε*(N:ℝ)^2 ∧
      ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → CutPair R R x y := by
  obtain ⟨B,h,v⟩ := crag_common
  have t : Tendsto (fun j : ℕ => B/(2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨j,l,g⟩ := ((eventually_ge_atTop 1).and (t.eventually (gt_mem_nhds e))).exists
  let R := max K (2^(20*j)-1)
  have f : 2^(20*j)-1 ≤ R := le_max_right ..
  refine ⟨R,le_max_left ..,?_⟩
  filter_upwards [eventually_ge_atTop (2^(20*j))] with N u
  obtain ⟨E,z,a⟩ := v j l N u
  exact ⟨E,z.trans (mul_le_mul_of_nonneg_right (le_of_lt g) (sq_nonneg _)),
    fun x b y c d => a x b y c d R f R f⟩

lemma heath_scale (N H J : ℕ) (u : |X-Y| ≤ ε) :
    |heathRatio N H J ^ 2 * X - heathRatio N H J ^ 2 * Y| ≤ ε := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (heathRatio N H J))]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (heath_nn N H J) (heath_top N H J))).trans u

theorem heath_estimate (h : CommonLaw μ) (e : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ᶠ N in atTop, ∀ H ≥ N, ∀ Q : Set ℕ → Prop,
      |heathLaw N H Q - heathRatio N H J ^ 2 * μ (HeathSome Q)| ≤ ε := by
  let δ := ε/4
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨g,c⟩ := has_cell_law
  obtain ⟨K,b⟩ := matrix_limit c h δ d
  obtain ⟨R,k,w⟩ := heath_cut d K
  obtain ⟨J₀,a⟩ := matrix_filtration δ d
  refine ⟨J₀,fun J z => ?_⟩
  obtain ⟨A,t⟩ := a J z
  filter_upwards [w,eventually_ge_atTop A,heath_matrix c J R d] with N f l m H u Q
  obtain ⟨E,b₀,r⟩ := f
  have c₀ := heath_reduce E u d.le (t N l) b₀ r Q
  have c₁ := m H (HeathSome Q)
  have c₂ := heath_scale N H J (b R k (HeathSome Q))
  rw [abs_sub_comm] at c₂
  refine (abs_sub_le _ (pairFraction (HeathRead J H R (HeathSome Q)) N) _).trans ?_
  refine (add_le_add c₀ ((abs_sub_le _ (heathRatio N H J ^ 2 *
    readMatrix R (HeathSome Q) (g R)) _).trans (add_le_add c₁ c₂))).trans ?_
  unfold δ
  linarith

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma heath_pair_sum (N : ℕ) (Q : ℕ → ℕ → Prop) :
    pairFraction Q N = (∑ t ∈ square N, flag (Q t.1 t.2))/(N:ℝ)^2 := by
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [pair_sum,square,sum_product,sum_product,d]
  simp only [sum_Ico_eq_sum_range,Nat.add_sub_cancel,add_comm 1]
  rfl

lemma heath_pair_unit (N : ℕ) (Q : ℕ → ℕ → Prop) :
    0 ≤ pairFraction Q N ∧ pairFraction Q N ≤ 1 := by
  rw [heath_pair_sum]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (CommonOrbitPower.flag_bounds _).1) (sq_nonneg _),?_⟩
  rcases Nat.eq_zero_or_pos N with rfl|u
  · simp
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^2),one_mul]
  have b := sum_le_sum (s:=square N) (fun t _ => (CommonOrbitPower.flag_bounds (Q t.1 t.2)).2)
  exact b.trans (by simp [square,card_product,sq])

lemma heath_prob (g : CommonLaw μ) (Q : Set ℕ → Prop) :
    0 ≤ μ Q ∧ μ Q ≤ 1 :=
  ⟨event_nonneg g Q,le_of_tendsto' (g.at_event Q) (fun _ => (heath_pair_unit ..).2)⟩

lemma heath_pos (g : CommonLaw μ) : 0 < μ Set.Nonempty := by
  obtain ⟨f,p⟩ := density_list
  have t := g.monotone (A:=fun s => 1 ∈ s) (B:=Set.Nonempty) (fun _ v => ⟨1,v⟩)
  rw [tarn_visit g p 1] at t
  exact (pow_pos (one_pos p) _).trans_le t

noncomputable def heathBase (N H : ℕ) := pairFraction (Join H) N

lemma heath_base (u : N ≤ H) :
    heathBase N H = ∑ a ∈ fellList (fun _ => True) N, fellShare N H a^2 := by
  rw [heathBase,heath_pair_sum,tarn_groups u]
  simp only [and_true]

lemma heath_true (N H : ℕ) : heathLaw N H (fun _ => True) = heathBase N H := by
  simp only [heathLaw,and_true,heathBase]

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

noncomputable def heathPick (μ : (Set ℕ → Prop) → ℝ) (Q : Set ℕ → Prop) :=
  μ (HeathSome Q) / μ Set.Nonempty

lemma heath_pick_unit (g : CommonLaw μ) (Q : Set ℕ → Prop) :
    0 ≤ heathPick μ Q ∧ heathPick μ Q ≤ 1 := by
  refine ⟨div_nonneg (event_nonneg g _) (heath_pos g).le,?_⟩
  rw [heathPick,div_le_iff₀ (heath_pos g),one_mul]
  exact g.monotone fun _ u => u.1

lemma heath_mul (g : CommonLaw μ) (Q : Set ℕ → Prop) :
    μ Set.Nonempty * heathPick μ Q = μ (HeathSome Q) :=
  mul_div_cancel₀ _ (heath_pos g).ne'

lemma heath_lip (g : CommonLaw μ) (Q : Set ℕ → Prop) (b : |X-Y| ≤ ε) :
    |X*heathPick μ Q - Y*heathPick μ Q| ≤ ε := by
  obtain ⟨l,r⟩ := heath_pick_unit g Q
  rw [← sub_mul,abs_mul,abs_of_nonneg l]
  exact (mul_le_of_le_one_right (abs_nonneg _) r).trans b

/-- Uniform in both the ceiling and the question about the entire
unrestricted common set. The normalizer is measured on the graph. -/
theorem heath_select (g : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ H ≥ N, ∀ Q : Set ℕ → Prop,
      |heathLaw N H Q - heathBase N H * heathPick μ Q| ≤ ε := by
  obtain ⟨J,z⟩ := heath_estimate g (half_pos e)
  filter_upwards [z J le_rfl] with N h H u Q
  have t := h H u (fun _ => True)
  have f : HeathSome (fun _ => True) = Set.Nonempty := by
    funext s
    exact propext (by simp [HeathSome])
  rw [heath_true,f] at t
  have b := heath_lip g Q t
  rw [mul_assoc (heathRatio N H J ^ 2),heath_mul g Q,abs_sub_comm] at b
  exact (abs_sub_le _ (heathRatio N H J ^ 2 * μ (HeathSome Q)) _).trans
    ((add_le_add (h H u Q) b).trans_eq (add_halves ε))

theorem heath_diagonal (g : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop,
      |heathLaw N N Q - crestConstant^2 * μ (HeathSome Q)| ≤ ε := by
  filter_upwards [heath_select g (half_pos e),
    Metric.tendsto_nhds.mp (fell_all g) (ε/2) (half_pos e)] with N h u Q
  rw [Real.dist_eq,fellScore,← heath_base le_rfl] at u
  have b := heath_lip g Q u.le
  rw [mul_assoc (crestConstant^2),heath_mul g Q] at b
  exact (abs_sub_le _ (heathBase N N * heathPick μ Q) _).trans
    ((add_le_add (h N le_rfl Q) b).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.ConditionalCeilingLaw

namespace CollatzConjecture.Ceiling.ConditionalCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ}

lemma heath_mono (N : ℕ) (u : H ≤ K) : heathBase N H ≤ heathBase N K := by
  rw [heathBase,heathBase,heath_pair_sum,heath_pair_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun t _ => ?_) (sq_nonneg _)
  by_cases m : Join H t.1 t.2
  · rw [CommonOrbitPower.flag_yes m,CommonOrbitPower.flag_yes (m.mono u)]
  rw [CommonOrbitPower.flag_no m]
  exact (CommonOrbitPower.flag_bounds _).1

lemma heath_all (h : CommonLaw μ) :
    Tendsto (fun N => heathBase N N) atTop (𝓝 (crestConstant^2 * μ Set.Nonempty)) :=
  (fell_all h).congr fun _ => (heath_base le_rfl).symm

lemma heath_lower (g : CommonLaw μ) :
    ∀ᶠ N in atTop, ∀ H ≥ N, crestConstant^2 * μ Set.Nonempty / 2 < heathBase N H := by
  have t := mul_pos (pow_pos fell_pos 2) (heath_pos g)
  filter_upwards [(heath_all g).eventually (lt_mem_nhds (half_lt_self t))] with N h H u
  exact lt_of_lt_of_le h (heath_mono N u)

/-- Conditioning the observed pairs on agreement in the box yields
the unrestricted law conditioned on eventual agreement. -/
theorem heath_conditional (g : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ H ≥ N, ∀ Q : Set ℕ → Prop,
      |heathLaw N H Q / heathBase N H - heathPick μ Q| ≤ ε := by
  have t := half_pos (mul_pos (pow_pos fell_pos 2) (heath_pos g))
  filter_upwards [heath_lower g,heath_select g (mul_pos e t)] with N l q H u Q
  have b := t.trans (l H u)
  rw [div_sub' b.ne',abs_div,abs_of_pos b,div_le_iff₀ b]
  exact (q H u Q).trans (mul_le_mul_of_nonneg_left (l H u).le e.le)

end CollatzConjecture.Ceiling.ConditionalCeilingLaw
