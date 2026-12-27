import Collatz.Community.Ledger.OctaveAgreementVariation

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
# Exact merger counts and their labels over one octave of heights

Fix the sample 1,...,N. When adding m=h+1>N, a merger is possible
only at m = 4 mod 6. Look at the old components of the two vertices
(m-1)/3 and m/2, counting only sampled vertices in their sizes.

* swale_count. If the pieces are distinct, twice the product of their
  sizes gives the number of newly joined ordered pairs. Zero otherwise.
* swale_identity. The total variation in OctaveAgreementVariation is
  a signed endpoint difference plus a multiple of the merger mass at
  heights whose new vertex does not yet reach 1 inside the box.
* swale_share, swale_limit. On N+1,...,2N the fraction of this latter
  mass among all newly joined pairs tends to the probability of agreement
  away from 1 conditioned on unrestricted agreement.
* swale_test. Convergence of the fraction to zero is equivalent to the
  full conjecture. This convergence is not established.
-/

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

/-- Reaching a point of the old box from the new top. The final
visit to the new top is followed by a segment entirely in the old box. -/
lemma swale_from (h : Inside (H+1) (H+1) z) (n : z ≠ H+1) :
    Inside H (collatzStep (H+1)) z := by
  obtain ⟨i,rfl,t⟩ := h
  induction i with
  | zero => exact (n rfl).elim
  | succ i ih =>
    have w := t i (by omega)
    have g : collatzStep^[i+1] (H+1) ≤ H := by
      have l := t (i+1) le_rfl
      omega
    rw [Function.iterate_succ_apply'] at g ⊢
    by_cases q : collatzStep^[i] (H+1) = H+1
    · rw [q] at g ⊢
      exact Inside.refl g
    exact (ih (fun k l => t k (by omega)) q).trans (Inside.step (by omega) g)

lemma swale_to (k : x ≤ H) (h : Inside (H+1) x (H+1)) :
    ∃ a : ℕ, Inside H x a ∧ collatzStep a = H+1 := by
  obtain ⟨i,l,t⟩ := h
  have b : ∃ j, collatzStep^[j] x = H+1 := ⟨i,l⟩
  have g : 0 < Nat.find b := Nat.pos_of_ne_zero fun u => by
    have d := Nat.find_spec b
    rw [u,Function.iterate_zero_apply] at d
    omega
  let j := Nat.find b - 1
  have q : j + 1 = Nat.find b := by unfold j;omega
  refine ⟨collatzStep^[j] x,⟨j,rfl,?_⟩,?_⟩
  · intro r d
    have m : r < Nat.find b := by omega
    have v := Nat.find_min b m
    have w := t r (m.le.trans (Nat.find_min' b l))
    omega
  rw [← Function.iterate_succ_apply' collatzStep,show j.succ = Nat.find b from q]
  exact Nat.find_spec b

lemma swale_source (k : a ≤ H) (t : collatzStep a = H+1) :
    (H+1)%6 = 4 ∧ a = (H+1)/3 := by
  simp only [collatzStep,Nat.even_iff] at t
  split at t <;> omega

end CollatzConjecture.Ceiling.OctaveMergerLaw

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

lemma swale_parent (k : x ≤ H) (h : Inside (H+1) x (H+1)) :
    (H+1)%6 = 4 ∧ Join H x ((H+1)/3) := by
  obtain ⟨a,p,t⟩ := swale_to k h
  obtain ⟨d,r⟩ := swale_source (inside_end p) t
  exact ⟨d,by rw [← r];exact joins p⟩

lemma swale_side (t : Join (H+1) (H+1) y) (q : ¬Inside (H+1) y (H+1)) :
    Join H y (collatzStep (H+1)) := by
  obtain ⟨z,r,s⟩ := t
  have v : z ≠ H+1 := fun e => q (e ▸ s)
  have f : Inside H y z := by
    by_contra b
    exact q (larch_new s b)
  exact ⟨z,f,swale_from r v⟩

lemma swale_even (q : (H+1)%6 = 4) :
    collatzStep (H+1) = (H+1)/2 ∧ collatzStep ((H+1)/3) = H+1 := by
  simp only [collatzStep,Nat.even_iff]
  split_ifs <;> omega

lemma swale_left (a : x ≤ H) (b : y ≤ H) (v : Join (H+1) x y) (d : ¬Join H x y)
    (q : Inside (H+1) x (H+1)) :
    (H+1)%6 = 4 ∧ Join H x ((H+1)/3) ∧ Join H y ((H+1)/2) := by
  obtain ⟨e,g⟩ := swale_parent a q
  refine ⟨e,g,?_⟩
  rw [← (swale_even e).1]
  refine swale_side ((joins q).symm.trans v) ?_
  exact fun u => d (g.trans (swale_parent b u).2.symm)

def SwaleLink (H x y : ℕ) :=
  Join H x ((H+1)/3) ∧ Join H y ((H+1)/2)

lemma swale_either (a : x ≤ H) (b : y ≤ H) (v : Join (H+1) x y) (d : ¬Join H x y) :
    (H+1)%6 = 4 ∧ (SwaleLink H x y ∨ SwaleLink H y x) := by
  obtain ⟨z,t,u⟩ := v
  have f : Join (H+1) x y := ⟨z,t,u⟩
  by_cases r : Inside H x z
  · have l : ¬Inside H y z := fun q => d ⟨z,r,q⟩
    obtain ⟨e,g⟩ := swale_left b a f.symm (fun p => d p.symm) (larch_new u l)
    exact ⟨e,Or.inr g⟩
  obtain ⟨e,g⟩ := swale_left a b f d (larch_new t r)
  exact ⟨e,Or.inl g⟩

end CollatzConjecture.Ceiling.OctaveMergerLaw

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

def SwaleActive (H : ℕ) :=
  (H+1)%6 = 4 ∧ ¬ Join H ((H+1)/3) ((H+1)/2)

lemma swale_live (a : x ≤ H) (b : y ≤ H) (v : Join (H+1) x y) (d : ¬Join H x y) :
    SwaleActive H := by
  obtain ⟨e,g⟩ := swale_either a b v d
  refine ⟨e,fun f => d ?_⟩
  rcases g with ⟨p,q⟩|⟨p,q⟩
  · exact p.trans (f.trans q.symm)
  exact (p.trans (f.trans q.symm)).symm

lemma swale_connect (v : SwaleActive H) (r : SwaleLink H x y) :
    Join (H+1) x y ∧ ¬Join H x y := by
  obtain ⟨a,b⟩ := r
  have t := swale_even v.1
  have p : Inside (H+1) ((H+1)/3) (H+1) := by
    have d := Inside.step (H:=H+1) (x:=(H+1)/3) (by omega) t.2.le
    rwa [t.2] at d
  have q : Inside (H+1) (H+1) ((H+1)/2) := by
    have d := Inside.step (H:=H+1) (x:=H+1) le_rfl (by rw [t.1];omega)
    rwa [t.1] at d
  have g := joins (p.trans q)
  exact ⟨(a.mono (Nat.le_succ H)).trans (g.trans (b.symm.mono (Nat.le_succ H))),
    fun h => v.2 (a.symm.trans (h.trans b))⟩

noncomputable def swaleBox (N H : ℕ) :=
  CollatzConjecture.Ceiling.piece N H ((H+1)/3)

noncomputable def swaleBase (N H : ℕ) :=
  CollatzConjecture.Ceiling.piece N H ((H+1)/2)

lemma swale_rect :
    (x,y) ∈ swaleBox N H ×ˢ swaleBase N H ↔ (x,y) ∈ square N ∧ SwaleLink H x y := by
  rw [swaleBox,swaleBase,mem_product,mem_piece,mem_piece,square,mem_product]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2.symm,h.2.2.symm⟩,
    fun h => ⟨⟨h.1.1,h.2.1.symm⟩,h.1.2,h.2.2.symm⟩⟩

lemma swale_disjoint (N : ℕ) (g : SwaleActive H) :
    Disjoint (swaleBox N H ×ˢ swaleBase N H) (swaleBase N H ×ˢ swaleBox N H) := by
  refine disjoint_left.mpr ?_
  rintro ⟨x,y⟩ a b
  exact g.2 (((mem_piece.mp (mem_product.mp a).1).2).trans
    ((mem_piece.mp (mem_product.mp b).1).2).symm)

end CollatzConjecture.Ceiling.OctaveMergerLaw

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

lemma swale_reverse :
    (x,y) ∈ swaleBase N H ×ˢ swaleBox N H ↔ (x,y) ∈ square N ∧ SwaleLink H y x := by
  have t := swale_rect (N:=N) (H:=H) (x:=y) (y:=x)
  simp only [mem_product,square] at t ⊢
  constructor
  · intro h
    obtain ⟨b,v⟩ := t.mp h.symm
    exact ⟨b.symm,v⟩
  rintro ⟨b,v⟩
  exact (t.mpr ⟨b.symm,v⟩).symm

lemma swale_split (u : N ≤ H) (g : SwaleActive H) :
    larchPairs N (H+1) \ larchPairs N H =
      (swaleBox N H ×ˢ swaleBase N H) ∪ (swaleBase N H ×ˢ swaleBox N H) := by
  ext ⟨x,y⟩
  refine mem_sdiff.trans (Iff.trans ?_ mem_union.symm)
  rw [larch_pair,larch_pair,swale_rect,swale_reverse]
  constructor
  · rintro ⟨⟨t,v⟩,q⟩
    have d : ¬ Join H x y := fun w => q ⟨t,w⟩
    obtain ⟨p,h⟩ := mem_product.mp t
    rcases (swale_either ((mem_Icc.mp p).2.trans u) ((mem_Icc.mp h).2.trans u) v d).2 with a|b
    · exact Or.inl ⟨t,a⟩
    exact Or.inr ⟨t,b⟩
  rintro (⟨t,v⟩|⟨t,v⟩)
  · obtain ⟨a,b⟩ := swale_connect g v
    exact ⟨⟨t,a⟩,fun h => b h.2⟩
  obtain ⟨a,b⟩ := swale_connect g v
  exact ⟨⟨t,a.symm⟩,fun h => b h.2.symm⟩

noncomputable def swaleJump (N H : ℕ) :=
  if SwaleActive H then 2*(swaleBox N H).card*(swaleBase N H).card else 0

theorem swale_count (u : N ≤ H) :
    (larchPairs N (H+1) \ larchPairs N H).card = swaleJump N H := by
  rw [swaleJump]
  split
  · rename_i g
    rw [swale_split u g,card_union_of_disjoint (swale_disjoint N g),card_product,card_product]
    ring
  rename_i g
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  rintro ⟨x,y⟩ m
  obtain ⟨b,t⟩ := mem_sdiff.mp m
  obtain ⟨p,v⟩ := larch_pair.mp b
  exact g (swale_live ((mem_Icc.mp (mem_product.mp p).1).2.trans u)
    ((mem_Icc.mp (mem_product.mp p).2).2.trans u) v (fun z => t (larch_pair.mpr ⟨p,z⟩)))

lemma swale_step (u : N ≤ H) :
    heathBase N (H+1) - heathBase N H = (swaleJump N H:ℝ)/(N:ℝ)^2 := by
  rw [larch_change,swale_count u]

end CollatzConjecture.Ceiling.OctaveMergerLaw

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

/-- Newly joined pairs outside the component of 1 after the step. -/
noncomputable def swaleAway (N H : ℕ) :=
  if Inside (H+1) (H+1) 1 then 0 else swaleJump N H

lemma swale_away (g : 4 ≤ N) (u : N ≤ H) :
    (swaleAway N H:ℝ)/(N:ℝ)^2 =
      (heathBase N (H+1) - heathBase N H) -
      (larchShare N (H+1) - larchShare N H) + larchLeak N H := by
  rw [swaleAway,larchLeak]
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr (larch_dominate (g.trans u) h N)),Nat.cast_zero,zero_div]
    ring
  rename_i h
  have b := sub_nonneg.mpr (heath_mono N (Nat.le_succ H))
  rw [larch_freeze (g.trans u) h N,sub_self,max_eq_right (sub_nonpos.mpr b),
    sub_zero,add_zero,swale_step u]

noncomputable def swaleCost (N K : ℕ) :=
  ((∑ h ∈ Ico N K, swaleAway N h : ℕ):ℝ)/(N:ℝ)^2

lemma swale_cost (g : 4 ≤ N) (u : N ≤ K) :
    swaleCost N K =
      (heathBase N K - heathBase N N) - (larchShare N K - larchShare N N) +
      ∑ H ∈ Ico N K, larchLeak N H := by
  rw [swaleCost,Nat.cast_sum,sum_div,sum_congr rfl
    (fun h l => swale_away g (mem_Ico.mp l).1),sum_add_distrib,sum_sub_distrib,
    sum_Ico_sub (heathBase N) u,sum_Ico_sub (larchShare N) u]

theorem swale_identity (g : 4 ≤ N) (u : N ≤ K) :
    larchTravel N K = larchError N K + 2*larchShare N N * swaleCost N K := by
  rw [larch_motion g u,swale_cost g u]
  unfold larchError
  ring

lemma swale_nonneg (N K : ℕ) : 0 ≤ swaleCost N K := by
  unfold swaleCost
  positivity

end CollatzConjecture.Ceiling.OctaveMergerLaw

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

lemma swale_positive :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ heathBase N (2*N) - heathBase N N := by
  obtain ⟨c,h,t⟩ := larch_boost
  refine ⟨c/2,half_pos h,?_⟩
  filter_upwards [t,larch_leak (half_pos h),eventually_ge_atTop 4] with N g f j
  have v := swale_nonneg N (2*N)
  rw [swale_cost j (by omega)] at v
  linarith only [v,g,f (2*N) (by omega)]

lemma swale_pick (g : CommonLaw μ) :
    1 - heathPick μ (fun s => 1 ∈ s) = μ FellAway / μ Set.Nonempty := by
  obtain ⟨f,p⟩ := density_list
  have t : HeathSome (fun s => 1 ∈ s) = (fun s => 1 ∈ s) := by
    funext s
    exact propext ⟨fun h => h.2,fun h => ⟨⟨1,h⟩,h⟩⟩
  rw [heathPick,t,tarn_visit g p 1,← same_density p,eq_div_iff (heath_pos g).ne',
    sub_mul,one_mul,div_mul_cancel₀ _ (heath_pos g).ne',tarn_home g p,add_sub_cancel_right]

theorem swale_share (v : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ K ≥ N, |swaleCost N K -
      (heathBase N K - heathBase N N) * (μ FellAway / μ Set.Nonempty)| ≤ ε := by
  have t : 0 < ε/3 := by positivity
  filter_upwards [larch_select v t,larch_leak t,eventually_ge_atTop 4] with N g h l K k
  have q : 0 ≤ ∑ H ∈ Ico N K, larchLeak N H := sum_nonneg fun _ _ => le_max_right ..
  have r := abs_le.mp (g K k)
  have f := abs_le.mp (g N le_rfl)
  rw [swale_cost l k,← swale_pick v,abs_le]
  constructor <;> linarith only [q,r.1,r.2,f.1,f.2,h K k,e]

lemma swale_new_sum (u : N ≤ K) :
    ((∑ h ∈ Ico N K, swaleJump N h : ℕ):ℝ)/(N:ℝ)^2 = heathBase N K - heathBase N N := by
  rw [Nat.cast_sum,sum_div,sum_congr rfl
    (fun h l => (swale_step (mem_Ico.mp l).1).symm),sum_Ico_sub (heathBase N) u]

end CollatzConjecture.Ceiling.OctaveMergerLaw

namespace CollatzConjecture.Ceiling.OctaveMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation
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

/-- Fraction of the newly joined pairs whose new component does
not then contain 1, over the single octave of heights N+1,...,2N. -/
noncomputable def swaleRead (N : ℕ) :=
  ((∑ h ∈ Ico N (2*N), swaleAway N h : ℕ):ℝ) /
    ((∑ h ∈ Ico N (2*N), swaleJump N h : ℕ):ℝ)

lemma swale_ratio (u : 0 < N) : swaleRead N =
    swaleCost N (2*N) / (heathBase N (2*N) - heathBase N N) := by
  rw [swaleRead,swaleCost,← swale_new_sum (show N ≤ 2*N by omega),
    div_div_div_cancel_right₀ (by positivity : (N:ℝ)^2 ≠ 0)]

theorem swale_limit (v : CommonLaw μ) :
    Tendsto swaleRead atTop (𝓝 (μ FellAway / μ Set.Nonempty)) := by
  obtain ⟨c,h,t⟩ := swale_positive
  rw [Metric.tendsto_nhds]
  intro ε e
  have b := half_pos (mul_pos e h)
  filter_upwards [t,swale_share v b,eventually_gt_atTop 0] with N u g l
  have w := h.trans_le u
  rw [Real.dist_eq,swale_ratio l,div_sub' w.ne',abs_div,abs_of_pos w,div_lt_iff₀ w]
  exact (g (2*N) (by omega)).trans_lt
    ((half_lt_self (mul_pos e h)).trans_le (mul_le_mul_of_nonneg_left u e.le))

lemma swale_zero (g : CommonLaw μ) :
    μ FellAway = 0 ↔ NoDivergentOrbit ∧ NoNontrivialCycle := by
  rw [← fell_away_zero]
  have t := fell_away g
  constructor
  · intro h
    rwa [h,mul_zero] at t
  intro h
  exact (mul_eq_zero.mp (tendsto_nhds_unique t h)).resolve_left (pow_ne_zero _ fell_pos.ne')

theorem swale_test : Tendsto swaleRead atTop (𝓝 0) ↔
    ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨μ,v⟩ := common_law
  rw [← larch_test,larch_steps,← swale_zero v]
  have t := swale_limit v
  constructor
  · intro g
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique t g)).resolve_right (heath_pos v).ne'
  intro h
  rwa [h,zero_div] at t

end CollatzConjecture.Ceiling.OctaveMergerLaw
