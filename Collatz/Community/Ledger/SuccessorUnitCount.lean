import Collatz.Community.Ledger.SuccessorMergerLaw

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
# Give each retained successor one vote

Take v in (N/2,N] with v=2 mod 3 and look at the graph just before
the possible merger at 2v. Sample vertices 1,...,N. Keep v when its
old component contains at least t sampled vertices. Count one vote
per retained v, including possible loop closures.

* clover_positive and clover_estimate. Uniformly for t tending to
  infinity and t/N tending to zero, a positive fraction is retained.
  Reads of any fixed calm label with a density recover that density.
* clover_one. The fraction for which the new vertex reaches 1 inside
  the new graph tends to the actual basin density b_1.
* clover_sqrt. At t=floor(sqrt N), convergence to one is equivalent
  to both community tasks. This convergence is not established.

The proof uses the simultaneous heights of FiniteCeilingMeetings.
The switching argument follows switch_bias in CommonOrbitTests at
individual ceilings, using the arithmetic sections of SelectedCeilingLaw.
-/

namespace CollatzConjecture.Ceiling.SuccessorUnitCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Eligible successors at which the old component has sufficiently
many sampled vertices. Include a loop-closing height as well. -/
noncomputable def cloverSet (N t : ℕ) :=
  (Icc 1 N).filter fun x => SorrelBand N x ∧
    CollatzConjecture.Ceiling.Heavy N (2*x-1) t x

def CloverEarly (N J x : ℕ) :=
  SorrelBand N x ∧ Visible J (2*x-1) x

lemma clover_row (N J : ℕ) : YarrowRow (2^J*3) (CloverEarly N J) := by
  rintro x a b ⟨⟨l,d⟩,v⟩ _
  rw [mul_assoc (2^J) 3 a]
  refine ⟨⟨by omega,?_⟩,sorrel_rise (by omega) v (3*a)⟩
  rw [← mul_assoc,mul_comm (2^J) 3,mul_assoc]
  omega

lemma clover_rises {J Y₀ : ℕ} (p : ExactRows N J L Y₀ S) (l : L ≤ t) (u : t*L ≤ N)
    (a : x ∈ Icc 1 N) (b : x ∉ S) :
    x ∈ cloverSet N t ↔ CloverEarly N J x := by
  rw [cloverSet,mem_filter,CloverEarly]
  rw [and_iff_right a]
  exact and_congr_right fun q =>
    (p.rises x a b _ (sorrel_ok N x x q) t l u).trans (peak_le (sorrel_ok N x x q))

lemma clover_reads {J Y₀ : ℕ} (p : ExactRows N J L Y₀ S) (r : Reads Q₀ P)
    (a : x ∈ Icc 1 N) (b : x ∉ S) (v : CloverEarly N J x) :
    Q₀ (2*x-1) x ↔ P x := by
  have q : N ≤ 2*x-1 := sorrel_ok N x x v.1
  exact r Y₀ _ _ (p.resolved _ q) (p.lands _ a b _ q v.2)

end CollatzConjecture.Ceiling.SuccessorUnitCount

namespace CollatzConjecture.Ceiling.SuccessorUnitCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma clover_shift {J Y₀ : ℕ} (d : HasDensity P X) (r : Reads Q₀ P)
    (p : ExactRows N J L Y₀ S) (l : L ≤ t) (u : t*L ≤ N) :
    |bias (fun x => Q₀ (2*x-1) x) X (cloverSet N t) -
      ∑ x ∈ Icc 1 N, (flag (CloverEarly N J x ∧ P x) -
        flag (CloverEarly N J x)*X)| ≤ 2*S.card := by
  let f := fun x => if x ∈ S then (2:ℝ) else 0
  have bound : ∑ x ∈ Icc 1 N, f x ≤ 2*S.card := by
    rw [show (∑ x ∈ Icc 1 N, f x) = ∑ _x ∈ (Icc 1 N).filter (· ∈ S), (2:ℝ) by
      rw [sum_filter]]
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card fun _ h => (mem_filter.mp h).2)) (by norm_num)
  have z : cloverSet N t = (Icc 1 N).filter (· ∈ cloverSet N t) := by
    symm
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  rw [z,bias,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans bound)
  intro x a
  by_cases h : x ∈ S
  · have b₁ : |if x ∈ cloverSet N t then centered (fun x => Q₀ (2*x-1) x) X x else 0| ≤ 1 := by
      split
      · exact abs_any ⟨d.1,d.2.1⟩ _ _
      · norm_num
    have b₂ : |flag (CloverEarly N J x ∧ P x) - flag (CloverEarly N J x)*X| ≤ 1 := by
      by_cases v : CloverEarly N J x
      · simpa [flag,v,centered] using d.abs x
      simp [flag,v]
    simp only [f,ite_eq_left h]
    exact (abs_sub ..).trans (by linarith only [b₁,b₂])
  have e := clover_rises p l u a h
  by_cases v : CloverEarly N J x
  · have g := clover_reads p r a h v
    simp [f,h,e,v,centered,flag,g]
  simp [f,h,e,v,flag]

theorem clover_bias (b : Calm P) (d : HasDensity P X) (r : Reads Q₀ P) (e : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ N in atTop, ∀ t : ℕ, L ≤ t → t*L ≤ N →
      |bias (fun x => Q₀ (2*x-1) x) X (cloverSet N t)| ≤ ε*N := by
  obtain ⟨J,Y,g⟩ := simultaneous_heights (ε/4) (by positivity)
  obtain ⟨L,B,hL,q⟩ := g J le_rfl
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop B,
    yarrow_bias b d (show 0 < 2^J*3 by positivity) (half_pos e)] with N h v t l u
  obtain ⟨E,_,es,c⟩ := q N h
  have f := clover_shift d r c l u
  have a := v _ (clover_row N J)
  refine (abs_le.mp f).elim fun s z => ?_
  rw [abs_le]
  constructor <;> linarith only [s,z,(abs_le.mp a).1,(abs_le.mp a).2,es]

end CollatzConjecture.Ceiling.SuccessorUnitCount

namespace CollatzConjecture.Ceiling.SuccessorUnitCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma clover_floor {J Y₀ : ℕ} (p : ExactRows N J L Y₀ S) (l : L ≤ t) (u : t*L ≤ N) :
    (sorrelBand N J).card ≤ (cloverSet N t).card + S.card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x a
  by_cases b : x ∈ S
  · exact mem_union_right _ b
  obtain ⟨k,d⟩ := mem_filter.mp a
  obtain ⟨g,f⟩ := mem_filter.mp k
  obtain ⟨v,q⟩ := mem_filter.mp g
  refine mem_union_left _ ((clover_rises p l u v b).mpr ⟨⟨f,d⟩,?_⟩)
  intro j hj
  exact (q j hj).trans (show N ≤ 2*x-1 by omega)

theorem clover_positive :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, 0 < L ∧ ∀ᶠ N in atTop,
      ∀ t : ℕ, L ≤ t → t*L ≤ N → c*N ≤ ((cloverSet N t).card:ℝ) := by
  obtain ⟨d,h,q⟩ := sorrel_density
  obtain ⟨J,Y,g⟩ := simultaneous_heights _ (half_pos h)
  obtain ⟨L,B,u,t⟩ := g J le_rfl
  refine ⟨_,half_pos h,L,u,?_⟩
  filter_upwards [q J,eventually_ge_atTop B] with N f z k l a
  obtain ⟨E,_,v,w⟩ := t N z
  have b := (Nat.cast_le (α:=ℝ)).mpr (clover_floor w l a)
  rw [Nat.cast_add] at b
  linarith only [f,b,v]

noncomputable def cloverRead (N t : ℕ) (Q : ℕ → ℕ → Prop) :=
  (((cloverSet N t).filter fun x => Q (2*x-1) x).card:ℝ)/((cloverSet N t).card:ℝ)

theorem clover_estimate (b : Calm P) (d : HasDensity P X) (r : Reads Q₀ P) (e : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ N in atTop, ∀ t : ℕ, L ≤ t → t*L ≤ N →
      |cloverRead N t Q₀ - X| < ε := by
  obtain ⟨c,h,A,_,p⟩ := clover_positive
  obtain ⟨L,u,v⟩ := clover_bias b d r (half_pos (mul_pos e h))
  refine ⟨max A L,lt_of_lt_of_le u (le_max_right ..),?_⟩
  filter_upwards [eventually_gt_atTop 0,p,v] with N g j w k l t
  have m := j k ((le_max_left ..).trans l)
    ((Nat.mul_le_mul_left k (le_max_left ..)).trans t)
  have f := w k ((le_max_right ..).trans l)
    ((Nat.mul_le_mul_left k (le_max_right ..)).trans t)
  rw [bias_eq] at f
  have a : 0 < c*N := by positivity
  have y := a.trans_le m
  rw [cloverRead,div_sub' y.ne',abs_div,abs_of_pos y,div_lt_iff₀ y]
  refine f.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left m e.le))
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (half_lt_self (mul_pos e h)) (by positivity)

end CollatzConjecture.Ceiling.SuccessorUnitCount

namespace CollatzConjecture.Ceiling.SuccessorUnitCount
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {Q₀ : ℕ → ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

theorem clover_limit (w : RidgePlan id T₁) (b : Calm P) (d : HasDensity P X)
    (r : Reads Q₀ P) :
    Tendsto (fun N => cloverRead N (T₁ N) Q₀) atTop (𝓝 X) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨L,_,h⟩ := clover_estimate b d r e
  filter_upwards [h,w.grows.eventually (eventually_ge_atTop L),w.thin L] with N u v f
  rw [Real.dist_eq]
  exact u _ v f

noncomputable def cloverHome (N t : ℕ) :=
  (((cloverSet N t).filter fun x => Inside (2*x) (2*x) 1).card:ℝ) /
    ((cloverSet N t).card:ℝ)

lemma clover_home (N t : ℕ) :
    cloverHome N t = cloverRead N t (fun H x => Inside H x 1) := by
  rw [cloverHome,cloverRead]
  have z : ((cloverSet N t).filter fun x => Inside (2*x) (2*x) 1) =
      ((cloverSet N t).filter fun x => Inside (2*x-1) x 1) := by
    refine filter_congr fun x h => sorrel_home (mem_filter.mp h).2.1
  rw [z]

theorem clover_one (w : RidgePlan id T₁) (p : DensityList f) :
    Tendsto (fun N => cloverHome N (T₁ N)) atTop (𝓝 (f 1)) := by
  simp only [clover_home]
  exact clover_limit w (target_calm 1) (calm_density (target_calm 1) (p 1))
    (fun _ _ _ a b => b.one a)

lemma clover_full (p : DensityList f) :
    f 1 = 1 ↔ ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro h
    obtain ⟨μ,v⟩ := common_law
    rw [← larch_test,larch_steps,← swale_zero v]
    have g := (heath_prob v Set.Nonempty).2
    rw [tarn_home v p,same_density p,h,one_pow] at g
    exact le_antisymm (by linarith only [g]) (event_nonneg v _)
  intro h
  refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n a
  have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => h _ (by omega)
  simp [predecessorFraction,positiveStartsFraction,g,a.ne']

theorem clover_test (w : RidgePlan id T₁) :
    Tendsto (fun N => cloverHome N (T₁ N)) atTop (𝓝 1) ↔
      ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  rw [← clover_full p]
  exact ⟨tendsto_nhds_unique (clover_one w p),fun h => h ▸ clover_one w p⟩

theorem clover_sqrt :
    Tendsto (fun N => cloverHome N N.sqrt) atTop (𝓝 1) ↔
      ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 :=
  clover_test ridge_sqrt

end CollatzConjecture.Ceiling.SuccessorUnitCount
