import Collatz.Community.Ledger.ConditionalCeilingLaw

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
# Uniform convergence and total variation on one octave of graph heights

Keep the sample 1,...,N fixed, and raise the ceiling h by one at
a time. B(h) is the fraction of all ordered pairs joined at h and
D(h) is the squared fraction in the component of 1. Put
E(h) = B(N)*D(h) - D(N)*B(h).

* larch_raw: E tends to zero uniformly over h >= N.
* larch_motion: sum its absolute changes over any consecutive list
  of heights starting at N. At each step either D is unchanged or
  its increase is at least the increase of B. The total excess of
  D-increments over B-increments on the latter steps is negligible
  by pending_columns.
* larch_boost: D(2N)-D(N) has an absolute positive lower bound for
  large N. Even starts in (N,2N] inject into (N/2,N] by halving.
  Odd starts there cannot visit 1 below the ceiling 2N.
* larch_limit, larch_magnet, larch_test: the variation up to 2N,
  divided by twice the increase in D, tends to the calibrated mass
  of unrestricted agreement away from 1. Its vanishing is equivalent
  to both community obligations.

The variation has not been shown to vanish.
-/

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

lemma larch_inside (b : 4 ≤ H) (u : Join H x 1) : Inside H x 1 := by
  have v := transfer_stays (stays_of_one (Inside.refl (by omega)) b) u.symm
  exact path_stays v ((same_one u.same).mpr ⟨0,rfl⟩)

lemma larch_home (b : 4 ≤ H) (u : Join H x y) :
    Inside H x 1 ↔ Inside H y 1 :=
  ⟨fun h => larch_inside b (u.symm.trans (joins h)),
    fun h => larch_inside b (u.trans (joins h))⟩

lemma larch_new (v : Inside (H+1) x z) (q : ¬Inside H x z) :
    Inside (H+1) x (H+1) := by
  obtain ⟨i,rfl,g⟩ := v
  by_contra r
  refine q ⟨i,rfl,fun j l => ?_⟩
  have t := g j l
  have d : collatzStep^[j] x ≠ H+1 := fun e => r ⟨j,e,fun k h => g k (h.trans l)⟩
  omega

lemma larch_meet (v : Join (H+1) x y) (q : ¬Join H x y) :
    Join (H+1) x (H+1) := by
  obtain ⟨z,d,g⟩ := v
  by_cases u : Inside H x z
  · have t : ¬Inside H y z := fun a => q ⟨z,u,a⟩
    exact (show Join (H+1) x y from ⟨z,d,g⟩).trans (joins (larch_new g t))
  exact joins (larch_new d u)

lemma larch_link (b : 4 ≤ H) (v : Join (H+1) x y) (q : ¬Join H x y)
    (j : Inside (H+1) (H+1) 1) :
    Inside (H+1) x 1 ∧ Inside (H+1) y 1 := by
  have u := (larch_home (by omega) (larch_meet v q)).mpr j
  exact ⟨u,(larch_home (by omega) v).mp u⟩

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

noncomputable def larchSet (N H : ℕ) :=
  (Icc 1 N).filter (fun x => Inside H x 1)

noncomputable def larchPairs (N H : ℕ) :=
  (square N).filter (fun t => Join H t.1 t.2)

noncomputable def larchHome (N H : ℕ) :=
  larchSet N H ×ˢ larchSet N H

noncomputable def larchMass (N H : ℕ) := visits N H 1 / N

noncomputable def larchShare (N H : ℕ) := larchMass N H ^ 2

lemma larch_mem : x ∈ larchSet N H ↔ x ∈ Icc 1 N ∧ Inside H x 1 := mem_filter

lemma larch_pair : (x,y) ∈ larchPairs N H ↔ (x,y) ∈ square N ∧ Join H x y := mem_filter

lemma larch_main : (x,y) ∈ larchHome N H ↔ x ∈ larchSet N H ∧ y ∈ larchSet N H :=
  mem_product

lemma larch_visits (N H : ℕ) : visits N H 1 = ((larchSet N H).card:ℝ) := by
  rw [visits,larchSet,← sum_boole]
  exact sum_congr rfl fun x _ => by simp [mark,flag]

lemma larch_mass (N H : ℕ) : larchMass N H = ((larchSet N H).card:ℝ)/N := by
  rw [larchMass,larch_visits]

lemma larch_square (N H : ℕ) :
    larchShare N H = ((larchHome N H).card:ℝ)/(N:ℝ)^2 := by
  rw [larchShare,larch_mass,larchHome,card_product,Nat.cast_mul,div_pow,sq ((larchSet N H).card:ℝ)]

lemma larch_total (N H : ℕ) :
    heathBase N H = ((larchPairs N H).card:ℝ)/(N:ℝ)^2 := by
  rw [heathBase,heath_pair_sum,larchPairs,← sum_boole]
  exact congrArg (· / (N:ℝ)^2) (sum_congr rfl fun t _ => by simp [flag])

lemma larch_sub (N : ℕ) (u : H ≤ K) : larchSet N H ⊆ larchSet N K :=
  fun _ m => larch_mem.mpr ⟨(larch_mem.mp m).1,(larch_mem.mp m).2.mono u⟩

lemma larch_pairs_sub (N : ℕ) (u : H ≤ K) : larchPairs N H ⊆ larchPairs N K := by
  rintro ⟨x,y⟩ m
  exact larch_pair.mpr ⟨(larch_pair.mp m).1,(larch_pair.mp m).2.mono u⟩

lemma larch_home_sub (N : ℕ) (u : H ≤ K) : larchHome N H ⊆ larchHome N K :=
  product_subset_product (larch_sub N u) (larch_sub N u)

lemma larch_cone (N H : ℕ) : larchHome N H ⊆ larchPairs N H := by
  rintro ⟨x,y⟩ m
  obtain ⟨a,b⟩ := larch_main.mp m
  obtain ⟨c,u⟩ := larch_mem.mp a
  obtain ⟨d,v⟩ := larch_mem.mp b
  exact larch_pair.mpr ⟨mem_product.mpr ⟨c,d⟩,1,u,v⟩

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

lemma larch_diff {ι : Type*} [DecidableEq ι] {S T : Finset ι} (h : S ⊆ T) :
    (T.card:ℝ) - S.card = (T \ S).card := by
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

lemma larch_delta (N H : ℕ) :
    larchShare N (H+1) - larchShare N H =
      (((larchHome N (H+1) \ larchHome N H).card:ℝ))/(N:ℝ)^2 := by
  rw [larch_square,larch_square,← sub_div,larch_diff (larch_home_sub N (Nat.le_succ H))]

lemma larch_change (N H : ℕ) :
    heathBase N (H+1) - heathBase N H =
      (((larchPairs N (H+1) \ larchPairs N H).card:ℝ))/(N:ℝ)^2 := by
  rw [larch_total,larch_total,← sub_div,larch_diff (larch_pairs_sub N (Nat.le_succ H))]

lemma larch_rise (N H : ℕ) :
    larchMass N (H+1) - larchMass N H =
      ((larchSet N (H+1) \ larchSet N H).card:ℝ)/N := by
  rw [larch_mass,larch_mass,← sub_div,larch_diff (larch_sub N (Nat.le_succ H))]

lemma larch_freeze (h : 4 ≤ H) (q : ¬Inside (H+1) (H+1) 1) (N : ℕ) :
    larchShare N (H+1) = larchShare N H := by
  have t : larchSet N (H+1) = larchSet N H := by
    refine Subset.antisymm ?_ (larch_sub N (Nat.le_succ H))
    intro x g
    obtain ⟨a,u⟩ := larch_mem.mp g
    refine larch_mem.mpr ⟨a,?_⟩
    by_contra v
    exact q ((larch_home (by omega) (joins (larch_new u v))).mp u)
  rw [larchShare,larchShare,larch_mass,larch_mass,t]

lemma larch_dominate (h : 4 ≤ H) (q : Inside (H+1) (H+1) 1) (N : ℕ) :
    heathBase N (H+1) - heathBase N H ≤ larchShare N (H+1) - larchShare N H := by
  rw [larch_delta,larch_change]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (sq_nonneg _)
  rintro ⟨x,y⟩ m
  obtain ⟨b,t⟩ := mem_sdiff.mp m
  obtain ⟨g,v⟩ := larch_pair.mp b
  have n : ¬Join H x y := fun w => t (larch_pair.mpr ⟨g,w⟩)
  obtain ⟨u,p⟩ := larch_link h v n q
  exact mem_sdiff.mpr ⟨larch_main.mpr ⟨larch_mem.mpr ⟨(mem_product.mp g).1,u⟩,
    larch_mem.mpr ⟨(mem_product.mp g).2,p⟩⟩,fun w => t (larch_cone N H w)⟩

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

/-- Previously joined pairs which enter the component of 1 in this step. -/
noncomputable def larchLost (N H : ℕ) :=
  (larchHome N (H+1) \ larchHome N H) ∩ larchPairs N H

noncomputable def larchSide (N H x : ℕ) :=
  (CollatzConjecture.Ceiling.piece N H x).filter (Pending H)

lemma larch_lost_sub (N : ℕ) (h : 4 ≤ H) :
    larchLost N H ⊆ (larchSet N (H+1) \ larchSet N H).biUnion
      fun x => ({x} : Finset ℕ) ×ˢ larchSide N H x := by
  rintro ⟨x,y⟩ g
  obtain ⟨v,j⟩ := mem_inter.mp g
  obtain ⟨m,u⟩ := mem_sdiff.mp v
  obtain ⟨a,b⟩ := larch_main.mp m
  obtain ⟨p,_⟩ := larch_mem.mp a
  obtain ⟨c,d⟩ := larch_mem.mp b
  have t := (larch_pair.mp j).2
  have f : ¬Inside H y 1 := fun r => u (larch_main.mpr
    ⟨larch_mem.mpr ⟨p,(larch_home h t).mpr r⟩,larch_mem.mpr ⟨c,r⟩⟩)
  have w : x ∉ larchSet N H := fun r => f ((larch_home h t).mp (larch_mem.mp r).2)
  exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨a,w⟩,mem_product.mpr ⟨mem_singleton_self x,
    mem_filter.mpr ⟨mem_piece.mpr ⟨c,t⟩,Or.inr ⟨path_hit d,f⟩⟩⟩⟩

lemma larch_lost_bound (h : 4 ≤ H) (u : ∀ x, ((larchSide N H x).card:ℝ) < ε*N) :
    ((larchLost N H).card:ℝ) ≤ ((larchSet N (H+1) \ larchSet N H).card:ℝ) * (ε*N) := by
  have g := (card_le_card (larch_lost_sub N h)).trans card_biUnion_le
  have t := (Nat.cast_le (α:=ℝ)).mpr g
  simp only [card_product,card_singleton,one_mul,Nat.cast_sum] at t
  exact t.trans ((sum_le_sum fun x _ => (u x).le).trans_eq (by rw [sum_const,nsmul_eq_mul]))

lemma larch_lost_card (N H : ℕ) :
    (larchHome N (H+1) \ larchHome N H).card ≤
      (larchPairs N (H+1) \ larchPairs N H).card + (larchLost N H).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x g
  by_cases q : x ∈ larchPairs N H
  · exact mem_union_right _ (mem_inter.mpr ⟨g,q⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨larch_cone N (H+1) (mem_sdiff.mp g).1,q⟩)

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

noncomputable def larchLeak (N H : ℕ) :=
  max ((larchShare N (H+1) - larchShare N H) -
    (heathBase N (H+1) - heathBase N H)) 0

lemma larch_cost (h : 4 ≤ H) (u : ∀ x, ((larchSide N H x).card:ℝ) < ε*N) :
    larchLeak N H ≤ ε*(larchMass N (H+1) - larchMass N H) := by
  have b := (Nat.cast_le (α:=ℝ)).mpr (larch_lost_card N H)
  rw [Nat.cast_add] at b
  rw [larchLeak,larch_delta,larch_change,← sub_div,larch_rise]
  have z : (((larchLost N H).card:ℝ))/(N:ℝ)^2 ≤
      ε * (((larchSet N (H+1) \ larchSet N H).card:ℝ)/N) := by
    refine le_trans (div_le_div_of_nonneg_right (larch_lost_bound h u) (sq_nonneg _)) ?_
    rcases Nat.eq_zero_or_pos N with rfl|g
    · simp
    have d : (N:ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  refine le_trans (max_le ?_ (by positivity)) z
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr b) (sq_nonneg _)

lemma larch_unit (N H : ℕ) : 0 ≤ larchMass N H ∧ larchMass N H ≤ 1 := by
  rw [larch_mass]
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos N with rfl|g
  · simp
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul,Nat.cast_le]
  exact (card_le_card (filter_subset ..)).trans (by simp)

lemma larch_order (N H : ℕ) : 0 ≤ larchShare N H ∧ larchShare N H ≤ heathBase N H := by
  rw [larch_square,larch_total]
  exact ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (larch_cone N H))) (sq_nonneg _)⟩

theorem larch_leak (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ K ≥ N, ∑ h ∈ Ico N K, larchLeak N h ≤ ε := by
  obtain ⟨A,b⟩ := pending_columns ε e
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 4] with N g v K w
  have t := sum_le_sum (s:=Ico N K) (fun h u =>
    larch_cost (v.trans (mem_Ico.mp u).1) (b N g h (mem_Ico.mp u).1))
  rw [← mul_sum,sum_Ico_sub (larchMass N) w] at t
  exact t.trans (mul_le_of_le_one_right e.le
    ((sub_le_self _ (larch_unit N N).1).trans (larch_unit N K).2))

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

/-- The determinant comparing the home pair count with the whole
agreement count at the initial and current ceilings. -/
noncomputable def larchError (N H : ℕ) :=
  heathBase N N * larchShare N H - larchShare N N * heathBase N H

noncomputable def larchTravel (N K : ℕ) :=
  ∑ H ∈ Ico N K, |larchError N (H+1) - larchError N H|

lemma larch_abs (u : 0 ≤ Y) (v : Y ≤ X) (r : 0 ≤ V₁)
    (w : U₁ = 0 ∨ V₁ ≤ U₁) :
    |X*U₁ - Y*V₁| = 2*(X-Y)*U₁ - (X*U₁ - Y*V₁) + 2*Y*max (U₁-V₁) 0 := by
  rcases w with t|t
  · rw [t,max_eq_right (sub_nonpos.mpr r),abs_of_nonpos
      (by rw [mul_zero,zero_sub];exact neg_nonpos.mpr (mul_nonneg u r))]
    ring
  have b := mul_le_mul v t r (u.trans v)
  rw [max_eq_left (sub_nonneg.mpr t),abs_of_nonneg (sub_nonneg.mpr b)]
  ring

lemma larch_local (N : ℕ) (h : 4 ≤ H) :
    |larchError N (H+1) - larchError N H| =
      2*(heathBase N N - larchShare N N)*(larchShare N (H+1)-larchShare N H)
      - (larchError N (H+1) - larchError N H) + 2*larchShare N N*larchLeak N H := by
  have v : larchShare N (H+1) - larchShare N H = 0 ∨
      heathBase N (H+1) - heathBase N H ≤ larchShare N (H+1) - larchShare N H := by
    by_cases q : Inside (H+1) (H+1) 1
    · exact Or.inr (larch_dominate h q N)
    exact Or.inl (sub_eq_zero.mpr (larch_freeze h q N))
  have b : larchError N (H+1) - larchError N H =
      heathBase N N*(larchShare N (H+1) - larchShare N H) -
      larchShare N N*(heathBase N (H+1) - heathBase N H) := by unfold larchError; ring
  rw [b,larchLeak]
  exact larch_abs (larch_order N N).1 (larch_order N N).2
    (sub_nonneg.mpr (heath_mono N (Nat.le_succ H))) v

theorem larch_motion (g : 4 ≤ N) (u : N ≤ K) :
    larchTravel N K =
      2*(heathBase N N - larchShare N N)*(larchShare N K-larchShare N N)
      - larchError N K + 2*larchShare N N*∑ H ∈ Ico N K, larchLeak N H := by
  have e : larchError N N = 0 := by unfold larchError; ring
  rw [larchTravel,sum_congr rfl (fun H h => larch_local N (g.trans (mem_Ico.mp h).1)),
    sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_Ico_sub (larchShare N) u,sum_Ico_sub (larchError N) u,e,sub_zero]

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

lemma larch_inside_count (N H : ℕ) :
    larchShare N H = pairFraction (fun x y => Inside H x 1 ∧ Inside H y 1) N := by
  let P := fun x => Inside H x 1
  have v : positiveStartsFraction P N = larchMass N H := by
    rw [← total_norm,larch_mass,total,larchSet,← sum_boole]
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => by simp [P,flag])
  rw [pairFraction_rect P P,v,larchShare,sq]

lemma larch_good (b : 4 ≤ H) (p : (x,y) ∉ pendingPairs N H) (g : x ∈ Icc 1 N)
    (k : y ∈ Icc 1 N) :
    (Inside H x 1 ∧ Inside H y 1) ↔ Join H x y ∧ 1 ∈ Common x y := by
  constructor
  · exact fun h => ⟨⟨1,h⟩,path_hit h.1,path_hit h.2⟩
  rintro ⟨v,f⟩
  have t : Inside H x 1 := by
    by_contra q
    exact p (mem_filter.mpr ⟨mem_product.mpr ⟨g,k⟩,v.symm,Or.inr ⟨f.1,q⟩⟩)
  exact ⟨t,(larch_home b v).mp t⟩

lemma larch_select (v : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ H ≥ N,
      |larchShare N H - heathBase N H * heathPick μ (fun s => 1 ∈ s)| ≤ ε := by
  obtain ⟨B,h⟩ := pending_small _ (half_pos e)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 4,heath_select v
    (half_pos e)] with N l g a H u
  refine (abs_sub_le _ (heathLaw N H (fun s => 1 ∈ s)) _).trans ?_
  have t := a H u (fun s => 1 ∈ s)
  refine (add_le_add ?_ t).trans_eq (add_halves ε)
  rw [larch_inside_count]
  exact pair_error (half_pos e).le (h N l H u).le
    fun _ b _ c p => larch_good (g.trans u) p b c

lemma larch_raw (h : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ H ≥ N, |larchError N H| ≤ ε := by
  filter_upwards [larch_select h (half_pos e)] with N t H u
  let P := heathPick μ (fun s => 1 ∈ s)
  have f (K : ℕ) : 0 ≤ heathBase N K ∧ heathBase N K ≤ 1 := heath_pair_unit N _
  have g : larchError N H =
      heathBase N N * (larchShare N H - heathBase N H * P) -
      heathBase N H * (larchShare N N - heathBase N N * P) := by
    unfold larchError
    ring
  rw [g]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (f N).1,abs_of_nonneg (f H).1]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (f N).2).trans (t H u))
    ((mul_le_of_le_one_left (abs_nonneg _) (f H).2).trans
      (t N le_rfl))).trans_eq (add_halves ε)

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

lemma larch_across (H : ℕ) (u : N ≤ K) : larchSet N H ⊆ larchSet K H := by
  intro x v
  obtain ⟨g,b⟩ := larch_mem.mp v
  exact larch_mem.mpr ⟨Icc_subset_Icc_right u g,b⟩

lemma larch_upper (_n : 1 ≤ N) (v : x ∈ larchSet (2*N) (2*N) \ larchSet N (2*N)) :
    x % 2 = 0 ∧ N < x ∧ x ≤ 2*N ∧ Inside (2*N) (x/2) 1 := by
  obtain ⟨p,q⟩ := mem_sdiff.mp v
  obtain ⟨r,h⟩ := larch_mem.mp p
  obtain ⟨b,t⟩ := mem_Icc.mp r
  have g : N < x := lt_of_not_ge fun l => q (larch_mem.mpr ⟨mem_Icc.mpr ⟨b,l⟩,h⟩)
  obtain ⟨i,w,u⟩ := h
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at w
    omega
  | succ i =>
    have j : collatzStep x ≤ 2*N := u 1 (by omega)
    have e : Even x := by
      by_contra f
      rw [collatzStep,ite_eq_right f] at j
      omega
    have d : x / 2 = collatzStep x := by simp [collatzStep,e]
    refine ⟨Nat.even_iff.mp e,g,t,?_⟩
    rw [d]
    exact ⟨i,by rwa [Function.iterate_succ_apply] at w,fun k m => by
      rw [← Function.iterate_succ_apply]
      exact u _ (by omega)⟩

lemma larch_half (n : 1 ≤ N) :
    (larchSet (2*N) (2*N) \ larchSet N (2*N)).card ≤
    (larchSet N (2*N) \ larchSet (N/2) (2*N)).card := by
  refine card_le_card_of_injOn (fun x : ℕ => x/2) ?_ ?_
  · intro x g
    obtain ⟨d,r,t,h⟩ := larch_upper (x:=x) n g
    have b : x/2 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
    refine mem_sdiff.mpr ⟨larch_mem.mpr ⟨b,h⟩,?_⟩
    intro b
    have p : x/2 ≤ N/2 := (mem_Icc.mp (larch_mem.mp b).1).2
    omega
  intro x a y b t
  have r := (larch_upper n a).1
  have s := (larch_upper n b).1
  change x/2 = y/2 at t
  omega

lemma larch_twice (n : 1 ≤ N) :
    visits (2*N) (2*N) 1 + visits (N/2) (2*N) 1 ≤ 2 * visits N (2*N) 1 := by
  have u := (Nat.cast_le (α:=ℝ)).mpr (larch_half n)
  rw [← larch_diff (larch_across _ (show N ≤ 2*N by omega)),
    ← larch_diff (larch_across _ (show N/2 ≤ N by omega))] at u
  rw [larch_visits,larch_visits,larch_visits]
  linarith only [u]

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

lemma larch_visible (p : DensityList f) :
    Tendsto (fun N => larchMass N N) atTop (𝓝 (crestConstant * f 1)) :=
  diagonal_visit p 1

lemma larch_octave (n : 10 ≤ N) (t : 0 < X)
    (a : |larchMass N N - X| < X/32)
    (b : |larchMass (2*N) (2*N) - X| < X/32)
    (d : |larchMass (N/2) (N/2) - X| < X/32) :
    X/10 ≤ larchMass N (2*N) - larchMass N N := by
  have v (M : ℕ) (g : 0 < M) (u : |larchMass M M - X| < X/32) :
      (X-X/32)*M ≤ visits M M 1 := by
    rw [← le_div_iff₀ (by positivity : 0 < (M:ℝ))]
    change _ ≤ larchMass M M
    linarith only [(abs_lt.mp u).1]
  have z := v (2*N) (by omega) b
  rw [Nat.cast_mul,Nat.cast_ofNat] at z
  have w : visits (N/2) (N/2) 1 ≤ visits (N/2) (2*N) 1 := by
    rw [larch_visits,larch_visits]
    exact Nat.cast_le.mpr (card_le_card (larch_sub _ (by omega)))
  have r : 2*(N:ℝ) ≤ 5*((N/2:ℕ):ℝ) := by
    exact_mod_cast (show 2*N ≤ 5*(N/2) by omega)
  have l := mul_le_mul_of_nonneg_left r (by linarith only [t] : 0 ≤ X-X/32)
  have y := (v (N/2) (by omega) d).trans w
  have j := larch_twice (show 1 ≤ N by omega)
  have o : X*(1+1/32)+X/10 ≤ larchMass N (2*N) := by
    rw [larchMass,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    linarith only [l,z,y,j,mul_nonneg t.le (Nat.cast_nonneg N)]
  linarith only [o,(abs_lt.mp a).2]

theorem larch_boost :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ larchShare N (2*N) - larchShare N N := by
  obtain ⟨f,p⟩ := density_list
  let X := crestConstant * f 1
  have z : 0 < X := mul_pos fell_pos (one_pos p)
  obtain ⟨B,h⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (larch_visible p) (X/32) (by positivity))
  have a (M : ℕ) (u : B ≤ M) : |larchMass M M - X| < X/32 := by
    simpa only [Real.dist_eq] using h M u
  refine ⟨(X/10)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*B),eventually_ge_atTop 10] with N u v
  have r := larch_octave v z (a N (by omega)) (a (2*N) (by omega)) (a (N/2) (by omega))
  have m := (larch_unit N N).1
  have y := pow_le_pow_left₀ (by positivity : 0 ≤ X/10) r 2
  rw [larchShare,larchShare]
  nlinarith only [y,mul_nonneg m ((by positivity : 0 ≤ X/10).trans r)]

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

/-- Normalize by twice the increase in the home square. All inputs
in this statistic belong to the finite graphs from N to 2*N. -/
noncomputable def larchRead (N : ℕ) :=
  larchTravel N (2*N) / (2*(larchShare N (2*N) - larchShare N N))

lemma larch_diff_bound (v : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ K ≥ N, |larchTravel N K -
      (heathBase N N - larchShare N N)*(2*(larchShare N K - larchShare N N))| ≤ ε := by
  have t : 0 < ε/3 := by positivity
  filter_upwards [larch_raw v t,larch_leak t,eventually_ge_atTop 4] with N g h l K k
  have q : 0 ≤ ∑ H ∈ Ico N K, larchLeak N H := sum_nonneg fun _ _ => le_max_right ..
  have r := larch_order N N
  have a : larchShare N N ≤ 1 := r.2.trans (heath_pair_unit N (Join N)).2
  have w := mul_le_of_le_one_left q a
  have d := mul_nonneg r.1 q
  rw [larch_motion l k,abs_le]
  constructor <;> linarith only [w,d,(abs_le.mp (g K k)).1,(abs_le.mp (g K k)).2,h K k,e]

theorem larch_precise (v : CommonLaw μ) :
    Tendsto (fun N => larchRead N - (heathBase N N - larchShare N N)) atTop (𝓝 0) := by
  obtain ⟨c,h,t⟩ := larch_boost
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [t,larch_diff_bound v (mul_pos e h)] with N u b
  let d := 2*(larchShare N (2*N) - larchShare N N)
  have f : c < d := by unfold d;linarith only [h,u]
  have w := h.trans f
  rw [Real.dist_eq,sub_zero,larchRead,div_sub' w.ne',abs_div,abs_of_pos w,div_lt_iff₀ w,
    mul_comm d]
  exact (b (2*N) (by omega)).trans_lt (mul_lt_mul_of_pos_left f e)

end CollatzConjecture.Ceiling.OctaveAgreementVariation

namespace CollatzConjecture.Ceiling.OctaveAgreementVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

lemma larch_surplus (v : CommonLaw μ) :
    Tendsto (fun N => heathBase N N - larchShare N N)
      atTop (𝓝 (crestConstant^2 * μ FellAway)) := by
  obtain ⟨f,p⟩ := density_list
  have t := (heath_all v).sub ((larch_visible p).pow 2)
  rw [tarn_home v p,same_density p,mul_add,mul_pow,add_sub_cancel_right] at t
  exact t

theorem larch_limit (v : CommonLaw μ) :
    Tendsto larchRead atTop (𝓝 (crestConstant^2 * μ FellAway)) := by
  simpa only [sub_add_cancel,zero_add] using (larch_precise v).add (larch_surplus v)

theorem larch_magnet (v : CommonLaw μ) :
    Tendsto larchRead atTop
      (𝓝 (crestConstant^2 * (μ Set.Infinite + μ OtherFork + μ BareCycle))) := by
  rw [← tarn_away v]
  exact larch_limit v

theorem larch_steps :
    Tendsto larchRead atTop (𝓝 0) ↔ NoDivergentOrbit ∧ NoNontrivialCycle := by
  obtain ⟨μ,v⟩ := common_law
  rw [← fell_away_zero]
  have h := larch_limit v
  have t := fell_away v
  constructor
  · intro p
    rwa [tendsto_nhds_unique h p] at t
  intro p
  rwa [tendsto_nhds_unique t p] at h

theorem larch_test :
    Tendsto larchRead atTop (𝓝 0) ↔ ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 := by
  rw [larch_steps]
  exact ⟨fun h => collatz_of_open_steps h.2 h.1,
    fun h => (open_steps_of_collatz h).symm⟩

end CollatzConjecture.Ceiling.OctaveAgreementVariation
