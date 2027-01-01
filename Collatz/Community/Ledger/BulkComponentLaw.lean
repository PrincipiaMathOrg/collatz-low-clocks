import Collatz.Community.Ledger.CommonOrbitTwentieth
import Collatz.Community.Ledger.DiagonalVisibility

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
# A joint limit for all large components, indexed by least member

Use Join, Same and bulk from the community finite ceiling theory.
Measure the starts 1,...,N in a graph cut at H >= N. Retain the
components containing at least t of the sampled inputs. The threshold
may vary, tending to infinity with t/N tending to zero.

* The true component masses indexed by least member sum to one.
  The tail on labels >= 2^(20*j) is O(2^(-j)), via crag_table.
* ridge_uniform: the distribution of minimum labels among retained
  inputs tends in total variation to the entire true distribution.
  The proof works uniformly on arbitrary finite lists.
* ridge_weight, ridge_large: on the diagonal H=N the retained
  fraction itself converges to crestConstant from DiagonalVisibility.
  Without renormalization the histogram converges in total variation
  to that same constant times the true distribution.

Follows the finite-ceiling tests of CommonOrbitTests. The result
does not determine the mass of the component of 1.
-/

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

/-- Index the true components by their least integer. -/
noncomputable def ridgeRoot (x : ℕ) :=
  Nat.find (show ∃ a, Same x a from ⟨x,Same.refl x⟩)

/-- Use the same convention in the graph cut at H. At inputs
above the ceiling the definition returns the input itself. -/
noncomputable def ridgeLabel (H x : ℕ) :=
  Nat.find (show ∃ a, Join H x a ∨ x=a from ⟨x,Or.inr rfl⟩)

lemma ridge_true (x : ℕ) : Same x (ridgeRoot x) :=
  Nat.find_spec (show ∃ a, Same x a from ⟨x,Same.refl x⟩)

lemma ridge_le (v : Same x a) : ridgeRoot x ≤ a :=
  Nat.find_min' (show ∃ b, Same x b from ⟨x,Same.refl x⟩) v

lemma ridge_join (g : x ≤ H) : Join H x (ridgeLabel H x) := by
  have t : Join H x (ridgeLabel H x) ∨ x=ridgeLabel H x :=
    Nat.find_spec (show ∃ a, Join H x a ∨ x=a from ⟨x,Or.inr rfl⟩)
  exact t.elim id fun e => e ▸ Join.refl g

lemma ridge_below (v : Join H x a) : ridgeLabel H x ≤ a :=
  Nat.find_min' (show ∃ b, Join H x b ∨ x=b from ⟨x,Or.inr rfl⟩) (Or.inl v)

lemma ridge_same (v : Same x y) : ridgeRoot x = ridgeRoot y :=
  le_antisymm (ridge_le (v.trans (ridge_true y))) (ridge_le (v.symm.trans (ridge_true x)))

lemma ridge_equal : ridgeRoot x = ridgeRoot y ↔ Same x y := by
  refine ⟨fun h => ?_,ridge_same⟩
  have t := ridge_true x
  rw [h] at t
  exact t.trans (ridge_true y).symm

lemma ridge_min (r : Resolved K H) (h : Low H K x) :
    ridgeLabel H x = ridgeRoot x := by
  obtain ⟨a,b,t⟩ := h
  have v := joins t
  have u := (ridge_le v.same).trans b
  have w : x ≤ H := t.choose_spec.2 0 (Nat.zero_le _)
  exact le_antisymm (ridge_below (v.trans (r.pairs a b _ u
    (v.same.symm.trans (ridge_true x))))) (ridge_le (ridge_join w).same)

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

lemma ridge_stable (a : ℕ) : Stable (fun x => ridgeRoot x = a) := by
  intro x
  have v : Same x (collatzStep x) := same_ancestor ⟨1,rfl⟩
  simp only [ridge_same v]

noncomputable def ridgeMass (a : ℕ) := ((ridge_stable a).short.density).choose

lemma ridge_density (a : ℕ) : HasDensity (fun x => ridgeRoot x = a) (ridgeMass a) :=
  ((ridge_stable a).short.density).choose_spec

lemma ridge_mass (a : ℕ) : 0 ≤ ridgeMass a ∧ ridgeMass a ≤ 1 :=
  ⟨(ridge_density a).1,(ridge_density a).2.1⟩

lemma ridge_reads (a : ℕ) :
    Reads (fun H x => ridgeLabel H x = a) (fun x => ridgeRoot x = a) := by
  intro Y H x q t
  simp only [ridge_min q t]

noncomputable def ridgeHist (N H t a : ℕ) :=
  estimate (fun K x => ridgeLabel K x = a) N H t

/-- The ceiling and the component-size threshold may vary arbitrarily.
The latter must tend to infinity and be sublinear. -/
def RidgePlan (D T₁ : ℕ → ℕ) : Prop :=
  (∀ᶠ N in atTop, N ≤ D N) ∧ Tendsto T₁ atTop atTop ∧
  ∀ L : ℕ, ∀ᶠ N in atTop, T₁ N * L ≤ N

lemma RidgePlan.ceiling (w : RidgePlan D T₁) : ∀ᶠ N in atTop, N ≤ D N := w.1

lemma RidgePlan.grows (w : RidgePlan D T₁) : Tendsto T₁ atTop atTop := w.2.1

lemma RidgePlan.thin (w : RidgePlan D T₁) : ∀ L : ℕ, ∀ᶠ N in atTop, T₁ N * L ≤ N :=
  w.2.2

theorem ridge_atom (w : RidgePlan D T₁) (a : ℕ) :
    Tendsto (fun N => ridgeHist N (D N) (T₁ N) a) atTop (𝓝 (ridgeMass a)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨L,B,_,q⟩ := bulk_estimate (ridge_stable a).short (ridge_density a)
    (ridge_reads a) ε e
  filter_upwards [eventually_ge_atTop B,w.ceiling,w.grows.eventually (eventually_ge_atTop L),
    w.thin L] with N g h b v
  rw [Real.dist_eq]
  exact q N g _ h _ b v

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

lemma ridge_sum (U A : Finset ℕ) (g : ℕ → ℕ) :
    (∑ a ∈ A, ((U.filter (fun x => g x=a)).card:ℝ)) =
      (U.filter (fun x => g x ∈ A)).card := by
  simp only [← sum_boole]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

lemma ridge_bound (U A : Finset ℕ) (g : ℕ → ℕ) :
    (∑ a ∈ A, ((U.filter (fun x => g x=a)).card:ℝ)/U.card) ≤ 1 := by
  rw [← sum_div,ridge_sum]
  by_cases h : U.card = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity : 0 < (U.card:ℝ)),one_mul,Nat.cast_le]
  exact card_le_card (filter_subset ..)

noncomputable def ridgeRaw (N a : ℕ) :=
  (((range N).filter (fun x => ridgeRoot x = a)).card:ℝ)/N

lemma ridge_raw (a : ℕ) :
    Tendsto (fun N => ridgeRaw N a) atTop (𝓝 (ridgeMass a)) := by
  refine (ridge_density a).2.2.congr fun N => ?_
  unfold ridgeRaw
  congr 3
  ext x
  simp

lemma ridge_initial (A : Finset ℕ) :
    Tendsto (fun N => ∑ a ∈ A, ridgeRaw N a) atTop (𝓝 (∑ a ∈ A, ridgeMass a)) :=
  tendsto_finsetSum (f:=fun a N => ridgeRaw N a) A fun a _ => ridge_raw a

lemma ridge_le_one (A : Finset ℕ) : ∑ a ∈ A, ridgeMass a ≤ 1 := by
  refine le_of_tendsto' (ridge_initial A) fun N => ?_
  simpa only [card_range,ridgeRaw] using ridge_bound (range N) A ridgeRoot

lemma ridge_hist_one (A : Finset ℕ) (N H t : ℕ) :
    ∑ a ∈ A, ridgeHist N H t a ≤ 1 :=
  by
    refine le_trans (le_of_eq ?_) (ridge_bound (bulk N H t) A (ridgeLabel H))
    refine sum_congr rfl fun a _ => ?_
    unfold ridgeHist estimate
    congr 3
    ext x
    simp

lemma ridge_hist_nn (N H t a : ℕ) : 0 ≤ ridgeHist N H t a := by
  unfold ridgeHist estimate
  positivity

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

lemma ridge_cover (U : Finset ℕ) (g : 0 < K)
    (w : ∀ x ∈ Icc 1 N, x ∉ U → ∃ i, firstOddLanding (K-1) x = some (collatzStep^[i] x)) :
    N ≤ ((range N).filter (fun x => ridgeRoot x ∈ range K)).card + U.card := by
  let L := (range N).filter (fun x => ridgeRoot x ∈ range K)
  have f : range N ⊆ L ∪ U := by
    intro x h
    by_cases b : x ∈ U
    · exact mem_union_right _ b
    refine mem_union_left _ (mem_filter.mpr ⟨h,mem_range.mpr ?_⟩)
    by_cases d : x=0
    · subst x
      exact lt_of_le_of_lt (ridge_le (Same.refl 0)) g
    obtain ⟨i,q⟩ := w x (mem_Icc.mpr ⟨by omega,(mem_range.mp h).le⟩) b
    obtain ⟨_,_,a,_⟩ := cell_iff.mp q
    exact lt_of_le_of_lt (ridge_le (same_ancestor ⟨i,rfl⟩)) (by omega)
  simpa only [card_range] using (card_le_card f).trans (card_union_le L U)

/-- A finite initial list carries almost all the true component mass.
The power bound is uniform over all components, including cycles. -/
theorem ridge_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j →
      1 - B/2^j ≤ ∑ a ∈ range (2^(20*j)), ridgeMass a := by
  obtain ⟨B,h,v⟩ := crag_table
  refine ⟨B,h,?_⟩
  intro j u
  refine ge_of_tendsto (ridge_initial _) ?_
  filter_upwards [eventually_ge_atTop (cragH j)] with N l
  obtain ⟨U,p,w⟩ := v j N u l {0} (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide))
  have g : 0 < N := (crag_pos j).trans_le l
  have t := ridge_cover (N:=N) U (crag_pos j) (fun x b d => by
    obtain ⟨i,k,_⟩ := w x b d 0 (mem_singleton_self _) _ le_rfl
    exact ⟨i,k⟩)
  have r := (Nat.cast_le (α:=ℝ)).mpr t
  rw [Nat.cast_add] at r
  change _ ≤ ∑ a ∈ range (cragH j), ridgeRaw N a
  unfold ridgeRaw
  rw [← sum_div,ridge_sum,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith only [r,p]

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

lemma ridge_compare (r s : ℕ → ℝ) (g : ∀ a, 0 ≤ r a) (l : ∀ a, 0 ≤ s a)
    (b : ∀ A : Finset ℕ, ∑ a ∈ A, r a ≤ 1) (c : ∀ A : Finset ℕ, ∑ a ∈ A, s a ≤ 1)
    (A S : Finset ℕ) :
    (∑ a ∈ A, |r a-s a|) ≤ 2*(1-∑ a ∈ S, s a) + 2*∑ a ∈ S, |r a-s a| := by
  let L := A ∪ S
  let d := fun a => |r a-s a|
  have v : S ⊆ L := subset_union_right
  have t : ∑ a ∈ A, d a ≤ ∑ a ∈ L, d a :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => abs_nonneg _)
  have f : ∑ a ∈ L \ S, d a ≤ ∑ a ∈ L \ S, (r a+s a) := by
    refine sum_le_sum fun a _ => ?_
    have u := abs_sub (r a) (s a)
    rwa [abs_of_nonneg (g a),abs_of_nonneg (l a)] at u
  have h : ∑ a ∈ S, (s a-r a) ≤ ∑ a ∈ S, d a :=
    sum_le_sum fun a _ => by rw [← neg_sub];exact neg_le_abs _
  have j := b L
  have k := c L
  rw [← sum_sdiff (f:=d) v] at t
  rw [← sum_sdiff (f:=r) v] at j
  rw [← sum_sdiff (f:=s) v] at k
  rw [sum_add_distrib] at f
  rw [sum_sub_distrib] at h
  change (∑ a ∈ A, d a) ≤ 2*(1-∑ a ∈ S, s a) + 2*∑ a ∈ S, d a
  linarith only [f,h,t,j,k]

lemma ridge_head (e : 0 < ε) : ∃ K : ℕ, 1-ε ≤ ∑ a ∈ range K, ridgeMass a := by
  obtain ⟨B,h,v⟩ := ridge_tail
  have t : Tendsto (fun j : ℕ => B/(2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨j,l,g⟩ := ((eventually_ge_atTop 1).and (t.eventually (gt_mem_nhds e))).exists
  exact ⟨_,(sub_le_sub_left (le_of_lt g) 1).trans (v j l)⟩

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

lemma ridge_list {r : ℕ → ℕ → ℝ} (g : ∀ N a, 0 ≤ r N a)
    (b : ∀ N, ∀ A : Finset ℕ, ∑ a ∈ A, r N a ≤ 1)
    (t : ∀ a, Tendsto (fun N => r N a) atTop (𝓝 (ridgeMass a))) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ, ∑ a ∈ A, |r N a-ridgeMass a| ≤ ε := by
  have v : 0 < ε/4 := by positivity
  obtain ⟨K,h⟩ := ridge_head v
  have q : Tendsto (fun N => ∑ a ∈ range K, |r N a-ridgeMass a|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,sum_const_zero] using
      (tendsto_finsetSum (f:=fun a N => |r N a-ridgeMass a|) (range K)
        fun a _ => ((t a).sub_const (ridgeMass a)).abs)
  filter_upwards [q.eventually (gt_mem_nhds v)] with N l A
  change (∑ a ∈ range K, |r N a-ridgeMass a|) < ε/4 at l
  exact (ridge_compare _ _ (g N) (fun a => (ridge_mass a).1) (b N) ridge_le_one A
    (range K)).trans (by linarith only [h,l])

/-- One estimate covers all finite lists of component minima.
It is the sum of absolute errors, not just the error of the sum. -/
theorem ridge_uniform (w : RidgePlan D T₁) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ,
      ∑ a ∈ A, |ridgeHist N (D N) (T₁ N) a-ridgeMass a| ≤ ε :=
  ridge_list (r:=fun N => ridgeHist N (D N) (T₁ N))
    (fun N => ridge_hist_nn N _ _) (fun N A => ridge_hist_one A N _ _) (ridge_atom w) e

theorem ridge_true_list (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ,
      ∑ a ∈ A, |ridgeRaw N a-ridgeMass a| ≤ ε := by
  refine ridge_list (r:=ridgeRaw) (fun _ _ => by unfold ridgeRaw;positivity)
    ?_ ridge_raw e
  intro N A
  simpa only [card_range,ridgeRaw] using ridge_bound (range N) A ridgeRoot

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

lemma ridge_visible (p : DensityList f) (w : RidgePlan D T₁) :
    Tendsto (fun N => estimate (fun H x => Inside H x 1) N (D N) (T₁ N)) atTop (𝓝 (f 1)) := by
  have v : Reads (fun H x => Inside H x 1) One := fun _ _ _ a b => b.one a
  have h : HasDensity One (f 1) := calm_density (target_calm 1) (p 1)
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨L,B,_,q⟩ := bulk_estimate one_stable.short h v ε e
  filter_upwards [eventually_ge_atTop B,w.ceiling,w.grows.eventually (eventually_ge_atTop L),
    w.thin L] with N g u b l
  rw [Real.dist_eq]
  exact q N g _ u _ b l

lemma ridge_heavy (w : RidgePlan D T₁) :
    ∀ᶠ N in atTop, ∀ x ∈ Icc 1 N, Inside (D N) x 1 → CollatzConjecture.Ceiling.Heavy N (D N) (T₁ N) x := by
  obtain ⟨c,hc,B,r⟩ := anchor_group (by decide : 0 < 1) (by decide)
  obtain ⟨L,_,q⟩ := scale_up 1 hc
  filter_upwards [eventually_ge_atTop B,w.ceiling,w.thin L] with N g u v x _ a
  obtain ⟨S,h,b,m⟩ := r N g
  have t : 1 ≤ c*L := by simpa using q _ le_rfl
  have l : (T₁ N:ℝ) ≤ S.card := by
    calc
      _ = (T₁ N:ℝ)*1 := by ring
      _ ≤ (T₁ N:ℝ)*(c*L) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = c*((T₁ N*L:ℕ):ℝ) := by push_cast;ring
      _ ≤ c*N := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) hc.le
      _ ≤ _ := h
  refine le_trans (by exact_mod_cast l : T₁ N ≤ S.card) (card_le_card ?_)
  intro y f
  exact mem_piece.mpr ⟨b f,1,a,(m _ f).mono u⟩

lemma ridge_calibrate (w : RidgePlan D T₁) :
    ∀ᶠ N in atTop, estimate (fun H x => Inside H x 1) N (D N) (T₁ N) =
      visits N (D N) 1 / (bulk N (D N) (T₁ N)).card := by
  filter_upwards [ridge_heavy w] with N v
  have t : (bulk N (D N) (T₁ N)).filter (fun x => Inside (D N) x 1) =
      (Icc 1 N).filter (fun x => Inside (D N) x 1) := by
    ext x
    simp only [bulk,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,v x h.1 h.2⟩,h.2⟩⟩
  unfold estimate
  congr 1
  rw [show _ = _ from t,← sum_boole,visits]
  refine sum_congr rfl fun x _ => ?_
  simp only [mark,flag,mem_path]

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

noncomputable def ridgeWeight (N H t : ℕ) := ((bulk N H t).card:ℝ)/N

lemma ridge_nonneg (N H t : ℕ) : 0 ≤ ridgeWeight N H t := by
  unfold ridgeWeight
  positivity

lemma ridge_unit (N H t : ℕ) : ridgeWeight N H t ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl|g
  · simp [ridgeWeight]
  rw [ridgeWeight,div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul,Nat.cast_le]
  exact (card_le_card (filter_subset ..)).trans (by simp)

theorem ridge_weight (w : RidgePlan id T₁) :
    Tendsto (fun N => ridgeWeight N N (T₁ N)) atTop (𝓝 crestConstant) := by
  obtain ⟨f,p⟩ := density_list
  have t := ridge_visible p w
  have h := (diagonal_visit p 1).div t (one_pos p).ne'
  rw [mul_div_cancel_right₀ _ (one_pos p).ne'] at h
  refine h.congr' ?_
  filter_upwards [ridge_calibrate w,t.eventually (lt_mem_nhds (one_pos p)),
    eventually_gt_atTop 0] with N u v g
  change 0 < estimate (fun H x => Inside H x 1) N N (T₁ N) at v
  change estimate (fun H x => Inside H x 1) N N (T₁ N) = _ at u
  rw [u] at v
  have b : visits N N 1 ≠ 0 := by
    intro q
    rw [id_eq,q,zero_div] at v
    exact (lt_irrefl _ v)
  change visits N N 1/N / estimate (fun H x => Inside H x 1) N N (T₁ N) =
    ((bulk N N (T₁ N)).card:ℝ)/N
  rw [u,id_eq,div_div_div_comm,div_self b,one_div,inv_div]

lemma ridge_sqrt : RidgePlan id Nat.sqrt := by
  refine ⟨Eventually.of_forall (fun _ => le_rfl),?_,?_⟩
  · rw [tendsto_atTop]
    intro L
    filter_upwards [eventually_ge_atTop (L*L)] with N l
    exact Nat.le_sqrt.mpr l
  · intro L
    filter_upwards [eventually_ge_atTop (L*L)] with N l
    exact (Nat.mul_le_mul_left N.sqrt (Nat.le_sqrt.mpr l)).trans (Nat.sqrt_le N)

end CollatzConjecture.Ceiling.BulkComponentLaw

namespace CollatzConjecture.Ceiling.BulkComponentLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin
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

/-- Fraction of the original sample, with no renormalization. -/
noncomputable def ridgeLarge (N H t a : ℕ) :=
  (((bulk N H t).filter (fun x => ridgeLabel H x=a)).card:ℝ)/N

lemma ridge_product (N H t a : ℕ) :
    ridgeLarge N H t a = ridgeWeight N H t * ridgeHist N H t a := by
  let U := bulk N H t
  have b : ridgeHist N H t a = ((U.filter (fun x => ridgeLabel H x=a)).card:ℝ)/U.card := by
    unfold ridgeHist estimate
    congr 3
    ext x
    simp [U]
  rw [b,ridgeLarge,ridgeWeight]
  change ((U.filter (fun x => ridgeLabel H x=a)).card:ℝ)/N = (U.card:ℝ)/N * _
  by_cases h : U.card = 0
  · rw [card_eq_zero.mp h]
    simp
  have v : (U.card:ℝ) ≠ 0 := by exact_mod_cast h
  rw [div_mul_eq_mul_div,← mul_div_assoc,mul_comm (U.card:ℝ),mul_div_cancel_right₀ _ v]

lemma ridge_scale (r s : ℕ → ℝ) (A : Finset ℕ) (g : ∀ a, 0 ≤ s a)
    (b : ∑ a ∈ A, s a ≤ 1) (v : 0 ≤ X) (u : X ≤ 1) (Y : ℝ) :
    (∑ a ∈ A, |X*r a - Y*s a|) ≤ (∑ a ∈ A, |r a-s a|) + |X-Y| := by
  have f (a : ℕ) : |X*r a - Y*s a| ≤ |r a-s a| + |X-Y| * s a := by
    have t := abs_sub_le (X*r a) (X*s a) (Y*s a)
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg v,abs_of_nonneg (g a)] at t
    exact t.trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) u) le_rfl)
  refine (sum_le_sum (s:=A) fun a _ => f a).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) b)

theorem ridge_large (w : RidgePlan id T₁) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : Finset ℕ,
    ∑ a ∈ A, |ridgeLarge N N (T₁ N) a - crestConstant*ridgeMass a| ≤ ε := by
  filter_upwards [ridge_uniform w (half_pos e),
    Metric.tendsto_nhds.mp (ridge_weight w) (ε/2) (half_pos e)] with N h g A
  rw [Real.dist_eq] at g
  simp only [ridge_product]
  have t := ridge_scale (ridgeHist N N (T₁ N)) _ A (fun a => (ridge_mass a).1)
    (ridge_le_one A) (ridge_nonneg N N (T₁ N)) (ridge_unit N N (T₁ N)) crestConstant
  exact t.trans ((add_le_add (h A) g.le).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.BulkComponentLaw
