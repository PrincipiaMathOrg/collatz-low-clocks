import Collatz.Community.Ledger.LinearCallerSavings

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
# Summable deletion prices for the community free partitions

Use LinearCallerSavings in Anton Shakov's component savings program
(n-9dee0c0f3f). For each resolution s and prefix [1,N], N < 2^s,
delete the fewest vertices so that the partitions at s and s+1
agree on the rest. Maximize the fraction deleted over all prefixes.

* endive_summable. These finite maximum prices are summable. Only
  the proof uses the auxiliary anchor weights of LinearCallerSavings.
* endive_block and endive_stable. The drop in the tail reserve pays
  for a common deletion set for all pair equalities over a block.
  Paying the whole tail works simultaneously for the entire future,
  including the unrestricted component relation.
* endive_lists and endive_credit. The reserve drop pays, with a
  fixed multiplier, for the fraction of newly closed calls over a
  block. In particular 8 suffices for n,9n-1 when 9*N <= 2^k.

This compares the equivalence relations, allowing relabeling.
No effective tail estimate or fresh supply of mergers is asserted.
-/

namespace CollatzConjecture.Ceiling.FreeDeletionReserve
open Finset Filter Topology InvariantDensity TaoDensity LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- Delete vertices to make the two partitions of the prefix agree.
On the remaining vertices a merger creates no new equalities. -/
def EndiveCover (k j N : ℕ) (S : Finset ℕ) :=
  ∀ x ∈ Icc 1 N, x ∉ S → ∀ y ∈ Icc 1 N, y ∉ S →
    cardamomRoot j x = cardamomRoot j y → cardamomRoot k x = cardamomRoot k y

lemma endive_exists (k j N : ℕ) : ∃ n : ℕ, ∃ S : Finset ℕ,
    S ⊆ Icc 1 N ∧ EndiveCover k j N S ∧ S.card ≤ n :=
  ⟨_,Icc 1 N,Subset.rfl,fun _ e z => (z e).elim,le_rfl⟩

noncomputable def endiveMin (k j N : ℕ) := Nat.find (endive_exists k j N)

lemma endive_attain (k j N : ℕ) : ∃ S : Finset ℕ,
    S ⊆ Icc 1 N ∧ EndiveCover k j N S ∧ S.card ≤ endiveMin k j N :=
  Nat.find_spec (endive_exists k j N)

lemma endive_le (s : S ⊆ Icc 1 N) (t : EndiveCover k j N S) :
    endiveMin k j N ≤ S.card :=
  Nat.find_min' (endive_exists k j N) ⟨S,s,t,le_rfl⟩

lemma endive_zero (k N : ℕ) : endiveMin k k N = 0 := by
  have v := endive_le (empty_subset (Icc 1 N))
    (show EndiveCover k k N ∅ from fun _ _ _ _ _ _ e => e)
  simpa using v

lemma endive_join (k i j N : ℕ) :
    endiveMin k j N ≤ endiveMin k i N + endiveMin i j N := by
  obtain ⟨S,a,b,c⟩ := endive_attain k i N
  obtain ⟨A,p,q,r⟩ := endive_attain i j N
  refine le_trans (endive_le (union_subset a p) ?_) ((card_union_le ..).trans (Nat.add_le_add c r))
  intro x l u y w t e
  have f := not_or.mp (mt mem_union.mpr u)
  have g := not_or.mp (mt mem_union.mpr t)
  exact b _ l f.1 _ w g.1 (q _ l f.2 _ w g.2 e)

lemma endive_mark (h : k ≤ j) (N : ℕ) :
    endiveMin k j N ≤ (population (CicelyMark k j) N).card := by
  refine endive_le (fun _ z => (crest_pop.mp z).1) ?_
  intro x a b y c d e
  by_contra f
  rcases cicely_split h f e with p|p
  · exact b (crest_pop.mpr ⟨a,p⟩)
  exact d (crest_pop.mpr ⟨c,p⟩)

end CollatzConjecture.Ceiling.FreeDeletionReserve

namespace CollatzConjecture.Ceiling.FreeDeletionReserve
open Finset Filter Topology InvariantDensity TaoDensity LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def endiveRatio (k j N : ℕ) := (endiveMin k j N:ℝ) / N

lemma endive_nonempty (k : ℕ) : (range (2^k)).Nonempty :=
  ⟨0,mem_range.mpr (by positivity)⟩

/-- Only one step. The maximum is over all prefixes strictly below
the opening ceiling, and the deletion number uses finite sets. -/
noncomputable def endivePrice (k : ℕ) :=
  (range (2^k)).sup' (endive_nonempty k) (endiveRatio k (k+1))

lemma endive_step (s : N < 2^k) : endiveRatio k (k+1) N ≤ endivePrice k :=
  le_sup' (endiveRatio k (k+1)) (mem_range.mpr s)

lemma endive_pos (k : ℕ) : 0 ≤ endivePrice k := by
  refine le_trans ?_ (endive_step (N:=0) (k:=k) (by positivity))
  unfold endiveRatio
  positivity

theorem endive_summable : Summable endivePrice := by
  have v (k : ℕ) : ∃ N < 2^k, endivePrice k ≤ positiveStartsFraction (CicelyMark k (k+1)) N := by
    obtain ⟨N,z,a⟩ := exists_mem_eq_sup' (endive_nonempty k) (endiveRatio k (k+1))
    refine ⟨N,mem_range.mp z,?_⟩
    rw [endivePrice,a,endiveRatio,← population_rate]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (endive_mark (Nat.le_succ k) N))
      (by positivity)
  choose w h t using v
  obtain ⟨C,_,g⟩ := fenugreek_total
  refine summable_of_sum_range_le endive_pos (c:=C) ?_
  intro n
  exact (sum_le_sum (s:=range n) (fun i _ => t i)).trans
    (g id w monotone_id h (range n))

noncomputable def endiveReserve (k : ℕ) :=
  (∑' i, endivePrice i) - ∑ i ∈ range k, endivePrice i

lemma endive_limit : Tendsto endiveReserve atTop (𝓝 0) := by
  have f : Tendsto (fun _ : ℕ => ∑' i, endivePrice i) atTop (𝓝 (∑' i, endivePrice i)) :=
    tendsto_const_nhds
  unfold endiveReserve
  simpa only [sub_self] using f.sub endive_summable.hasSum.tendsto_sum_nat

lemma endive_remaining (k : ℕ) : 0 ≤ endiveReserve k :=
  sub_nonneg.mpr (endive_summable.sum_le_tsum (range k) (fun i _ => endive_pos i))

lemma endive_cost (k : ℕ) :
    endiveReserve k - endiveReserve (k+1) = endivePrice k := by
  unfold endiveReserve
  rw [sum_range_succ]
  ring

end CollatzConjecture.Ceiling.FreeDeletionReserve

namespace CollatzConjecture.Ceiling.FreeDeletionReserve
open Finset Filter Topology InvariantDensity TaoDensity LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma endive_older (h : k ≤ j) (e : cardamomRoot k x = cardamomRoot k y) :
    cardamomRoot j x = cardamomRoot j y := by
  apply cardamom_eq
  apply cardamom_mono h
  apply (cardamom_equiv k).trans (cardamom_true k x)
  rw [e]
  exact (cardamom_equiv k).symm (cardamom_true k y)

lemma endive_final (e : cardamomRoot k x = cardamomRoot k y) :
    ridgeRoot x = ridgeRoot y := by
  obtain ⟨j,l,a,b⟩ := ((eventually_ge_atTop k).and
    ((caper_stable x).and (caper_stable y))).exists
  rw [← a,← b]
  exact endive_older l e

theorem endive_block (h : k ≤ j) (s : N < 2^k) :
    endiveRatio k j N ≤ endiveReserve k - endiveReserve j := by
  induction j, h using Nat.le_induction with
  | base => simp [endiveRatio,endive_zero]
  | succ j l ih =>
    have t := endive_step (s.trans_le (Nat.pow_le_pow_right (by decide) l))
    calc
      _ ≤ endiveRatio k j N + endiveRatio j (j+1) N := by
        unfold endiveRatio
        rw [← add_div,← Nat.cast_add]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (endive_join ..)) (by positivity)
      _ ≤ _ := by linarith only [ih,t,endive_cost j]

/-- One exceptional set for the whole future, for all pairs at once.
This concerns equivalence of starts, not equality of chosen labels. -/
theorem endive_stable (s : N < 2^k) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S.card:ℝ)/N ≤ endiveReserve k ∧
      ∀ x ∈ Icc 1 N, x ∉ S → ∀ y ∈ Icc 1 N, y ∉ S →
        (cardamomRoot k x = cardamomRoot k y ↔ ridgeRoot x = ridgeRoot y) ∧
        ∀ j ≥ k, cardamomRoot k x = cardamomRoot k y ↔
          cardamomRoot j x = cardamomRoot j y := by
  have t : ∀ᶠ j in atTop, ∀ x ∈ Icc 1 N, cardamomRoot j x = ridgeRoot x :=
    (eventually_all_finset _).mpr fun x _ => caper_stable x
  obtain ⟨j,l,a⟩ := ((eventually_ge_atTop k).and t).exists
  obtain ⟨S,u,v,r⟩ := endive_attain k j N
  refine ⟨S,u,?_,?_⟩
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr r) (by positivity : 0 ≤ (N:ℝ))).trans
      ((endive_block l s).trans (sub_le_self _ (endive_remaining j)))
  intro x b c y d e
  have z : ridgeRoot x = ridgeRoot y → cardamomRoot k x = cardamomRoot k y := by
    intro w
    exact v _ b c _ d e (by rw [a x b,a y d,w])
  exact ⟨⟨endive_final,z⟩,fun _ h => ⟨endive_older h,fun q => z (endive_final q)⟩⟩

end CollatzConjecture.Ceiling.FreeDeletionReserve

namespace CollatzConjecture.Ceiling.FreeDeletionReserve
open Finset Filter Topology InvariantDensity TaoDensity LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma endive_count {f g : ℕ → ℕ} (a : FenugreekList f N M)
    (b : FenugreekList g N M) (z : EndiveCover k j M S) :
    (population (FenugreekNew f g k j) N).card ≤ 2*S.card := by
  let A := population (FenugreekNew f g k j) N
  let R := A.filter fun x => f x ∈ S
  have t : R.card ≤ S.card := by
    refine card_le_card_of_injOn f (fun _ w => (mem_filter.mp w).2) ?_
    intro x e y l u
    exact a.2 (crest_pop.mp (mem_filter.mp e).1).1 (crest_pop.mp (mem_filter.mp l).1).1 u
  have v : (A \ R).card ≤ S.card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro x r
      obtain ⟨l,u⟩ := mem_sdiff.mp r
      obtain ⟨e,w,q⟩ := crest_pop.mp l
      by_contra h
      exact w (z _ (a.1 e) (fun d => u (mem_filter.mpr ⟨l,d⟩)) _ (b.1 e) h q)
    intro x e y l u
    exact b.2 (crest_pop.mp (mem_sdiff.mp e).1).1 (crest_pop.mp (mem_sdiff.mp l).1).1 u
  have d : (A \ R).card + R.card = A.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change A.card ≤ _
  omega

theorem endive_lists {f g : ℕ → ℕ} (a : FenugreekList f N M)
    (b : FenugreekList g N M) (l : M ≤ L*N) (s : M < 2^k) (t : k ≤ j) :
    positiveStartsFraction (FenugreekNew f g k j) N ≤
      2*L*(endiveReserve k-endiveReserve j) := by
  have r := endive_block t s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (2:ℝ)*L))
  rw [← population_rate,endiveRatio]
  rcases Nat.eq_zero_or_pos N with rfl|e
  · simp [population]
    positivity
  rcases Nat.eq_zero_or_pos M with rfl|v
  · have w : f 1 ∈ Icc 1 0 := a.1 (show 1 ∈ Icc 1 N from mem_Icc.mpr ⟨le_rfl,e⟩)
    simp at w
  obtain ⟨S,_,z,p⟩ := endive_attain k j M
  have h := (endive_count a b z).trans (Nat.mul_le_mul_left 2 p)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ((Nat.mul_le_mul h l).trans_eq (by ring))

end CollatzConjecture.Ceiling.FreeDeletionReserve

namespace CollatzConjecture.Ceiling.FreeDeletionReserve
open Finset Filter Topology InvariantDensity TaoDensity LinearCallerSavings FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- The project pair uses only the first four multiples in size.
We use its two-step set of representatives n and 4n-1. -/
theorem endive_credit (t : k ≤ j) (s : 9*N ≤ 2^k) :
    positiveStartsFraction (NigellaClosed k j) N ≤
      8*(endiveReserve k-endiveReserve j) := by
  let f (x : ℕ) := x
  let g (x : ℕ) := 4*x-1
  have a : FenugreekList f N (4*N-1) := by
    refine ⟨?_,fun _ _ _ _ e => e⟩
    intro x e
    obtain ⟨u,v⟩ := mem_Icc.mp e
    change x ∈ Icc 1 (4*N-1)
    exact mem_Icc.mpr ⟨u,by omega⟩
  have b : FenugreekList g N (4*N-1) := by
    constructor
    · intro x e
      obtain ⟨u,v⟩ := mem_Icc.mp e
      change 4*x-1 ∈ Icc 1 (4*N-1)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    intro x e y w r
    have := (mem_Icc.mp e).1
    have := (mem_Icc.mp w).1
    unfold g at r
    omega
  have h : population (NigellaClosed k j) N = population (FenugreekNew f g k j) N := by
    ext x
    rw [crest_pop,crest_pop]
    apply and_congr_right
    intro z
    obtain ⟨u,v⟩ := mem_Icc.mp z
    unfold NigellaClosed FenugreekNew f g
    rw [cardamom_nine (L:=k) le_rfl u (by omega),cardamom_nine t u (by omega)]
  have l : 4*N-1 < 2^k := by
    have : 0 < (2:ℕ)^k := by positivity
    omega
  have z := endive_lists (L:=4) a b (Nat.sub_le ..) l t
  rw [← population_rate,h,population_rate]
  norm_num at z
  exact z

theorem endive_single (s : 9*N ≤ 2^k) :
    positiveStartsFraction (NigellaClosed k (k+1)) N ≤ 8*endivePrice k := by
  rw [← endive_cost]
  exact endive_credit (Nat.le_succ k) s

end CollatzConjecture.Ceiling.FreeDeletionReserve
