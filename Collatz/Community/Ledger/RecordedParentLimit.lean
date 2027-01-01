import Collatz.Community.Ledger.RecordedParentRows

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
# Compute both signs from recorded visits without detecting periods

Use the start interval [N,2*N), pooling n ordinary steps per
input, stopping at 8. Count how many distinct starts visit z in
the pooled table, including their last vertex. Square the count.
Subtract the squares for all recorded parents of z. At 4 also
subtract the square of the number marked at 8. This is torchRow.

* torch_signed proves convergence after dividing by N^2 for
  each fixed z, along every sequence eventually satisfying
  2*N <= 5*2^n. This uses the community density list.
* For N > 4 the two charges in RecordedParentRows never overlap
  (torch_disjoint). At a recorded gate the cyclic predecessor
  already accounts for all visits to its successor.
* torch_cut, torch_price and torch_total now read either sign,
  the entire positive price or the total absolute price from
  these finite integer rows. The last three formulas work at
  every depth, without a lower bound on n.
-/

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

def torchHome : Finset ℕ := {1,2,4}

lemma torch_in (v : x ∈ torchHome) (g : reachesTarget z x) : z ∈ torchHome :=
  topaz_closed torchHome (by decide) v g

lemma torch_out (v : x ∉ torchHome) (g : x ≠ 8) : collatzStep x ∉ torchHome := by
  simp [torchHome] at v ⊢
  simp only [collatzStep,Nat.even_iff]
  split <;> omega

lemma torch_walk (s : 8 ∉ S) (v : x ∉ torchHome) (g : RubyWalk S x z) :
    z ∉ torchHome := by
  obtain ⟨i,rfl,h⟩ := g
  induction i with
  | zero => exact v
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact torch_out (ih (fun t l => h t (by omega))) (fun e => s (e ▸ h i (by omega)))

lemma torch_none (l : 4 < N) (v : z ∈ torchHome) (n : ℕ) :
    basaltCount N n z = 0 := by
  have t : wickVisits N n z = ∅ := by
    refine eq_empty_of_forall_notMem fun x h => ?_
    obtain ⟨r,g⟩ := wick_visits.mp h
    have d := l.trans_le (mem_Ico.mp r).1
    exact torch_walk (basalt_eight N n) (by simp [torchHome];omega) g v
  exact card_eq_zero.mpr t

lemma torch_hit (v : z ∈ torchHome) (l : 4 < x) :
    reachesTarget z x ↔ reachesTarget 8 x := by
  have h : ∀ a ∈ torchHome, ∃ i ∈ range 4, collatzStep^[i] a = 1 := by decide
  have t : ∀ a ∈ torchHome, ∃ i ∈ range 4, collatzStep^[i] 8 = a := by decide
  obtain ⟨i,_,u⟩ := h _ v
  obtain ⟨j,_,r⟩ := t _ v
  exact ⟨fun p => at_eight l (follows p ⟨i,u⟩),fun p => follows p ⟨j,r⟩⟩

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma torch_off (h : z ∉ torchHome) (g : 0 < x)
    (q : ¬ reachesTarget 3 x) (t : reachesTarget z x) :
    4 < x := by
  by_contra! p
  interval_cases x
  · exact h (torch_in (by decide) t)
  · exact h (torch_in (by decide) t)
  · exact q ⟨0,rfl⟩
  exact h (torch_in (by decide) t)

lemma torch_eight (h : z ∉ torchHome) (e : collatzStep^[i] x = z)
    (j : ℕ) (u : j < i) :
    collatzStep^[j] x ≠ 8 := by
  intro b
  have g : collatzStep^[j+1] x ∈ torchHome := by
    rw [Function.iterate_succ_apply',b]
    decide
  exact h (torch_in g (topaz_later e u))

lemma torch_read (v : x ∈ Ico N (2*N)) (l : 0 < N) (h : z ∉ torchHome)
    (q : 2*N ≤ 5*2^n) (g : ¬reachesTarget 3 x) (t : OnyxRead N n z x) :
    RubyWalk (onyxSources N n) x z := by
  obtain ⟨i,u,b⟩ := t
  have r : ∃ i, collatzStep^[i] x = z := ⟨i,u⟩
  have a := Nat.find_min' r u
  have w := Nat.find_spec r
  refine ⟨Nat.find r,w,?_⟩
  intro j c
  have y := iterate_collatzStep_pos (l.trans_le (mem_Ico.mp v).1) j
  have m := torch_off h y (fun p => g (topaz_shift 3 x j p)) (topaz_later w c.le)
  exact (onyx_sources ..).mpr (onyx_path v c (b j (c.trans_le a))
    (torch_eight h w) m (q.trans (Nat.mul_le_mul_right _ m)))

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

noncomputable def torchV (N n z : ℕ) := (basaltCount N n z:ℝ)/N

lemma torch_count (N n z : ℕ) :
    torchV N n z = onyxMean N (fun x => RubyWalk (onyxSources N n) x z) := by
  rw [onyxMean,basalt_count,torchV]

lemma torch_bounds (N n z : ℕ) :
    0 ≤ torchV N n z ∧ torchV N n z ≤ onyxMean N (reachesTarget z) := by
  refine ⟨by unfold torchV;positivity,?_⟩
  rw [torch_count]
  exact onyx_order fun _ _ g => g.reach

lemma torch_cost (h : z ∉ torchHome) (g : 0 < N) (q : 2*N ≤ 5*2^n) :
    onyxMean N (reachesTarget z) ≤ torchV N n z +
      onyxMean N (reachesTarget 3) + onyxMean N (RubyLoss (z+1) N n) := by
  let R (x : ℕ) := RubyWalk (onyxSources N n) x z
  have t : onyxMean N (reachesTarget z) ≤
      onyxMean N (fun x => R x ∨ reachesTarget 3 x) + onyxMean N (RubyLoss (z+1) N n) := by
    refine onyx_combine ?_
    intro x v p
    by_cases b : reachesTarget 3 x
    · exact Or.inl (Or.inr b)
    by_cases a : OnyxRead N n z x
    · exact Or.inl (Or.inl (torch_read v g h q b a))
    exact Or.inr ⟨z,by omega,p,a⟩
  rw [torch_count]
  exact t.trans (add_le_add (onyx_combine fun _ _ => id) le_rfl)

lemma torch_home (p : DensityList f) (h : z ∈ torchHome) : f z = f 8 := by
  refine tendsto_nhds_unique (onyx_density p z) ((onyx_density p 8).congr' ?_)
  filter_upwards [eventually_gt_atTop 4] with N g
  unfold onyxMean
  exact congrArg (fun t : ℝ => t/N) (sum_congr rfl fun x u =>
    congrArg flag (propext (torch_hit h (g.trans_le (mem_Ico.mp u).1)).symm))

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma torch_limit (p : DensityList f) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N))
    (h : z ∉ torchHome) : Tendsto (fun N => torchV N (D N) z) atTop (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have v : 0 < ε/4 := by positivity
  filter_upwards [eventually_gt_atTop 0,b,onyx_high p z v,onyx_high p 3 v,
    ruby_loss (z+1) 5 v,(onyx_density p z).eventually
      (lt_mem_nhds (show f z-ε/4 < f z by linarith))] with N g q a t l r
  change f z-ε/4 < onyxMean N (reachesTarget z) at r
  rw [topaz_three p] at t
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [torch_cost h g q,r,l (D N) q,t,e]
  linarith only [(torch_bounds N (D N) z).2,a,e]

lemma torch_mark (p : DensityList f) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => (onyxScan N (D N):ℝ)/N) atTop (𝓝 (f 8)) :=
  (torch_limit p b (by decide : 8 ∉ torchHome)).congr fun N => by rw [torchV,wick_mark]

noncomputable def torchBase (N n z : ℕ) := (wickBase N n z:ℝ)/(N:ℝ)^2

lemma torch_base (p : DensityList f) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) (z : ℕ) :
    Tendsto (fun N => torchBase N (D N) z) atTop
      (𝓝 (f z^2 - if z ∈ torchHome then f 8^2 else 0)) := by
  by_cases h : z ∈ torchHome
  · rw [ite_eq_left h,torch_home p h,sub_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 4] with N g
    simp [torchBase,wickBase,torch_none g h]
  rw [ite_eq_right h,sub_zero]
  exact ((torch_limit p b h).pow 2).congr fun N => by
    simp only [torchV,torchBase,wickBase,Nat.cast_pow,div_pow]

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma torch_zero (p : DensityList f) : f 0 = 0 := by
  refine tendsto_nhds_unique (onyx_density p 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N g
  have t (x : ℕ) (u : x ∈ Ico N (2*N)) : ¬ reachesTarget 0 x := by
    rintro ⟨i,r⟩
    exact (iterate_collatzStep_pos (g.trans_le (mem_Ico.mp u).1) i).ne' r
  rw [onyxMean,sum_eq_zero (fun x u => flag_no (t x u)),zero_div]

def torchSkip : Finset ℕ := insert 8 torchHome

noncomputable def torchUsed (N n a : ℕ) :=
  if a ∈ onyxSources N n then torchBase N n a else 0

lemma torch_used (p : DensityList f) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) (a : ℕ) :
    Tendsto (fun N => torchUsed N (D N) a) atTop
      (𝓝 (f a^2 - if a ∈ torchSkip then f 8^2 else 0)) := by
  by_cases d : a = 8
  · subst a
    simp [torchSkip,torchUsed,basalt_eight]
  simp only [torchSkip,mem_insert,d,false_or]
  rcases le_or_gt a 4 with g|g
  · have u : f a^2 - (if a ∈ torchHome then f 8^2 else 0) = 0 := by
      by_cases h : a ∈ torchHome
      · rw [ite_eq_left h,torch_home p h,sub_self]
      rw [ite_eq_right h]
      have r : a=0 ∨ a=3 := by simp [torchHome] at h;omega
      rcases r with rfl|rfl <;> simp [torch_zero p,topaz_three p]
    have w := torch_base p b a
    rw [u] at w ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w ?_ ?_
    · intro N
      simp only [torchUsed,torchBase]
      split <;> positivity
    intro N
    simp only [torchUsed,torchBase]
    split
    · exact le_rfl
    positivity
  refine (torch_base p b a).congr' ?_
  filter_upwards [b,eventually_gt_atTop a] with N q h
  exact (ite_eq_left ((onyx_sources N (D N) a).mpr
    (onyx_halves g d (by omega) (q.trans (Nat.mul_le_mul_right _ g))))).symm

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma torch_adjust (z : ℕ) (X : ℝ) :
    (∑ a ∈ parents (2*z) z, if a ∈ torchSkip then X else 0) =
      (if z ∈ torchHome then X else 0) + (if z = 4 then X else 0) := by
  have t : (parents (2*z) z).filter (· ∈ torchSkip) =
      torchSkip.filter (fun a => collatzStep a = z) := by
    ext a
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.2,(mem_filter.mp h.1).2⟩,fun h => ⟨parent_mem h.2,h.1⟩⟩
  rw [← sum_filter,t,sum_filter]
  simp only [torchSkip,torchHome,sum_insert (by decide : (8:ℕ) ∉ ({1,2,4}:Finset ℕ)),
    sum_insert (by decide : (1:ℕ) ∉ ({2,4}:Finset ℕ)),
    sum_insert (by decide : (2:ℕ) ∉ ({4}:Finset ℕ)),sum_singleton,mem_insert,mem_singleton,
    show collatzStep 8 = 4 by decide,show collatzStep 1 = 4 by decide,
    show collatzStep 2 = 1 by decide,show collatzStep 4 = 2 by decide]
  split_ifs <;> first | ring1 | omega

lemma torch_reconcile (z : ℕ) (f : ℕ → ℝ) :
    (f z^2 - if z ∈ torchHome then f 8^2 else 0) -
      ((∑ a ∈ parents (2*z) z, (f a^2 - if a ∈ torchSkip then f 8^2 else 0)) +
      if z = 4 then f 8^2 else 0) = targetBalance f z := by
  rw [sum_sub_distrib,torch_adjust,targetBalance]
  ring

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

noncomputable def torchP (N n z : ℕ) := (wickPlus N n z:ℝ)/(N:ℝ)^2
noncomputable def torchM (N n z : ℕ) := (wickMinus N n z:ℝ)/(N:ℝ)^2
noncomputable def torchS (N n z : ℕ) := torchP N n z - torchM N n z

lemma torch_sign (N n z : ℕ) : torchS N n z =
    torchBase N n z - ((∑ a ∈ parents (2*z) z, torchUsed N n a) +
      if z = 4 then ((onyxScan N n:ℝ)/N)^2 else 0) := by
  have e := wick_sign N n z
  rw [wick_points] at e
  have t := congrArg (fun r : ℕ => (r:ℝ)) e
  simp only [Nat.cast_add,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_pow,Nat.cast_zero] at t
  have w := congrArg (fun r : ℝ => r/(N:ℝ)^2) t
  simp only [add_div,sum_div,ite_div,zero_div] at w
  simp only [torchS,torchP,torchM,torchBase,torchUsed,div_pow]
  linarith only [w]

theorem torch_signed (p : DensityList f) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) (z : ℕ) :
    Tendsto (fun N => torchS N (D N) z) atTop (𝓝 (targetBalance f z)) := by
  have w : Tendsto (fun N => if z=4 then ((onyxScan N (D N):ℝ)/N)^2 else 0)
      atTop (𝓝 (if z=4 then f 8^2 else 0)) := by
    by_cases h : z=4
    · simp only [ite_eq_left h]
      exact (torch_mark p b).pow 2
    simp only [ite_eq_right h]
    exact tendsto_const_nhds
  have t := tendsto_finsetSum (f:=fun a N => torchUsed N (D N) a)
    (parents (2*z) z) (fun a _ => torch_used p b a)
  rw [← torch_reconcile z f]
  exact ((torch_base p b z).sub (t.add w)).congr (fun N => (torch_sign N (D N) z).symm)

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma torch_cycle (h : BasaltClosed (onyxSources N n) z) (p : Cyclic z) :
    wickPlus N n z = 0 := by
  obtain ⟨k,_,e⟩ := basalt_lag h p
  let a := collatzStep^[k] z
  have v : reachesTarget a z := ⟨k,rfl⟩
  have m : a ∈ wickParents (wickEdges (onyxSources N n)) z := by
    refine wick_parent.mpr ⟨mem_sdiff.mpr ⟨h k,fun r => (basalt_door r).1.1 (p.forward v)⟩,?_⟩
    rw [Function.iterate_succ_apply'] at e
    exact e
  have w : wickVisits N n z ⊆ wickVisits N n a := by
    intro x u
    obtain ⟨g,i⟩ := wick_visits.mp u
    exact wick_visits.mpr ⟨g,i.follow (basalt_walk h v)⟩
  exact Nat.sub_eq_zero_of_le ((Nat.pow_le_pow_left (card_le_card w) 2).trans
    (single_le_sum (f:=wickBase N n) (fun _ _ => Nat.zero_le _) m))

/-- The nonnegative and negative rows have disjoint support, even
when several recorded gates feed the same cycle. -/
theorem torch_disjoint (g : 4 < N) (n z : ℕ) :
    wickPlus N n z = 0 ∨ wickMinus N n z = 0 := by
  by_cases b : z=4
  · left
    subst z
    simp [wickPlus,wickBase,torch_none g (by decide : 4 ∈ torchHome)]
  by_cases h : (wickParents (basaltDoors (onyxSources N n)) z).Nonempty
  · obtain ⟨a,u⟩ := h
    obtain ⟨q,rfl⟩ := wick_parent.mp u
    exact Or.inl (torch_cycle (basalt_forward (garnet_inside (basalt_known q)) ⟨1,rfl⟩)
      (basalt_door q).1.2)
  exact Or.inr (by simp [wickMinus,b,wickPush,not_nonempty_iff_eq_empty.mp h])

end CollatzConjecture.Ceiling.RecordedParentLimit

namespace CollatzConjecture.Ceiling.RecordedParentLimit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows
open CertifiedTargetMargin (at_eight)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

/-- Signed parent count in integers. No period or cycle test. -/
def torchRow (N n z : ℕ) : ℤ :=
  (wickBase N n z:ℤ) - ↑(wickPush N n (onyxSources N n) z +
    if z=4 then onyxScan N n ^ 2 else 0)

lemma torch_row (N n z : ℕ) : torchRow N n z =
    (wickPlus N n z:ℤ) - (wickMinus N n z:ℤ) := by
  have t := wick_sign N n z
  unfold torchRow
  omega

theorem torch_cut (g : 4 < N) (n z : ℕ) :
    (torchRow N n z).toNat = wickPlus N n z ∧
    (-torchRow N n z).toNat = wickMinus N n z ∧
    (torchRow N n z).natAbs = wickPlus N n z + wickMinus N n z := by
  rw [torch_row]
  rcases torch_disjoint g n z with h|h <;> omega

theorem torch_price (g : 4 < N) (n : ℕ) :
    (∑ z ∈ wickWindow N n, (torchRow N n z).toNat) =
      onyxScan N n ^ 2 + basaltSquare N n := by
  simp only [(torch_cut g n _).1,wick_plus]

theorem torch_total (g : 4 < N) (n : ℕ) :
    (∑ z ∈ wickWindow N n, (torchRow N n z).natAbs) =
      2 * onyxScan N n ^ 2 + basaltSquare N n +
        ∑ a ∈ basaltDoors (onyxSources N n), basaltCount N n a ^ 2 := by
  simp only [(torch_cut g n _).2.2,sum_add_distrib,wick_plus,wick_minus]
  omega

lemma torch_real (N n z : ℕ) : (torchRow N n z:ℝ)/(N:ℝ)^2 = torchS N n z := by
  simp only [torch_row,Int.cast_sub,Int.cast_natCast,sub_div,torchS,torchP,torchM]

lemma torch_abs (g : 4 < N) (n z : ℕ) :
    |torchS N n z| = torchP N n z + torchM N n z := by
  rcases torch_disjoint g n z with v|v
  · have u : 0 ≤ torchM N n z := by unfold torchM; positivity
    rw [torchS,show torchP N n z = 0 by simp [torchP,v],zero_sub,zero_add,abs_neg,abs_of_nonneg u]
  have u : 0 ≤ torchP N n z := by unfold torchP; positivity
  rw [torchS,show torchM N n z = 0 by simp [torchM,v],sub_zero,add_zero,abs_of_nonneg u]

end CollatzConjecture.Ceiling.RecordedParentLimit
