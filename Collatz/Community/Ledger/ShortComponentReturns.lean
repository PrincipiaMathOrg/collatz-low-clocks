import Collatz.Community.Ledger.NamedEdgeReturns
import Collatz.Community.Ledger.SummableIntervalImbalance
import Collatz.Community.Ledger.CriticalForwardScore
import Collatz.Community.Ledger.LogarithmicRootCuts
import Collatz.Community.Ledger.FeeAgreementBounds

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
# A return-path test with short cycles and a small root table

Each x in [2^k, 2^(k+1)) supplies one edge from its label to the
label of 3*x+2. Keep edge names. Erase loops and split label 1.
Compute the largest packing of edge-disjoint return paths. These
are comparison cycles through 1, not cycles of the Collatz map.

* sycamore_series. From the permanent outward count, subtract the
  maximum packing. The deficit divided by 2^k sqrt(k) sums over k.
  Balance across one cut pays for all missing returns.
* sycamore_criterion. Still enough to bound total packing cost after
  discarding high opening labels. Use s = 150*(k+3) as in rowan_tail.
* pistachio_criterion. Even short paths suffice. With positive integer
  a the length grows with exponent 19(a+1)/(20a) on 1+log k. For
  a = 20 this is 399/400. Each long simple path must use many distinct
  names touching rare roots. See pistachio_power and pistachio_losses.
* tamarind_test. For each requested R take K >= R octaves and a table
  for the small opening labels. At z return the least y <= z whose
  first w(z) shortcut steps meet those of z, comparing arbitrary
  dates including zero. The same table serves the whole sample and
  w(z) >= R. Use only inputs below the opening cutoff on both arms
  by tamarind_table. Bounded discounted short return capacity for
  some such choices at every R is equivalent to both open steps.

The upper bound is open. The reduction does not distinguish the
3x-1 mirror on its own. No pointwise lower input is assumed.
-/

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


def sycamoreRight (x : ℕ) := 3*x+2

noncomputable def sycamoreArrow (x : ℕ) := ridgeRoot (sycamoreRight x)

noncomputable def sycamoreCount (E : Finset ℕ) := sequoiaReturns ridgeRoot sycamoreArrow E

noncomputable def sycamoreRate (k : ℕ) (E : Finset ℕ) :=
  (sycamoreCount E:ℝ) / (2^k * Real.sqrt k)

lemma sycamore_invariant (x : ℕ) : ridgeRoot (shortcutStep x) = ridgeRoot x := by
  have t := endive_final (cardamom_eq (cardamom_segment
    (show x < 2^(x+1) from (Nat.le_succ x).trans_lt Nat.lt_two_pow_self)
    (Nat.le_add_left 1 x)))
  exact t.symm

lemma sycamore_bit (P : ℕ → Prop) :
    BalsamStable (fun x => redwoodBit P (ridgeRoot x)) := by
  intro x
  simp only [sycamore_invariant]
  unfold redwoodBit
  split <;> norm_num

lemma sycamore_out (k : ℕ) :
    sequoiaOut ridgeRoot sycamoreArrow (inputRow k) = spruceRows k := by
  ext x
  rw [sequoiaOut,spruceRows,mem_filter,mem_filter]
  simp only [inputRow,sycamoreArrow,sycamoreRight, ← chicory_central,ReachesOne]

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


noncomputable def sycamoreDeficit (k : ℕ) (E : Finset ℕ) :=
  ((sequoiaOut ridgeRoot sycamoreArrow E).card:ℝ) / (2^k * Real.sqrt k) - sycamoreRate k E

lemma sycamore_pos (k : ℕ) (E : Finset ℕ) : 0 ≤ sycamoreDeficit k E :=
  sub_nonneg.mpr (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (sequoia_upper ..)) (by positivity))

theorem sycamore_interval :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L N, 2^k ≤ L → L ≤ N → N ≤ 2^(k+1) →
      sycamoreDeficit k (Ico L N) ≤ B*dogwoodRate k := by
  obtain ⟨B,b,e⟩ := dogwood_band
  refine ⟨B,b,e.mono fun k h L N l u p => ?_⟩
  obtain ⟨Q,_,y⟩ := sequoia_deficit ridgeRoot sycamoreArrow (Ico L N)
  rw [sycamoreDeficit,sycamoreRate,← sub_div]
  exact (div_le_div_of_nonneg_right y (by positivity)).trans (h L N l u p _ (sycamore_bit Q))

theorem sycamore_series :
    Summable fun k : ℕ => spruceRate k / Real.sqrt k - sycamoreRate k (inputRow k) := by
  obtain ⟨B,_,e⟩ := sycamore_interval
  refine Summable.of_norm_bounded_eventually (dogwood_summable.mul_left B) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [e] with k h
  rw [spruceRate,div_div,← sycamore_out]
  change ‖sycamoreDeficit k (inputRow k)‖ ≤ _
  rw [Real.norm_of_nonneg (sycamore_pos ..)]
  exact h _ _ le_rfl (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) le_rfl

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


/-- Remove every separated edge touching a high minimum already at
the opening resolution. The opening threshold depends only on k. -/
noncomputable def sycamoreKeep (a k : ℕ) :=
  inputRow k \ rowanHigh k (150*(k+3)) (rowanLevel a k)

lemma sycamore_avoid (v : x ∈ inputRow k) (t : cardamomRoot s x ≠ cardamomRoot s (3*x+2))
    (q : x ∉ rowanSelect k s P) :
    ¬P (cardamomRoot s x) ∧ ¬P (cardamomRoot s (3*x+2)) := by
  rw [rowanSelect,mem_filter] at q
  exact ⟨fun z => q ⟨v,t,Or.inl z⟩,fun z => q ⟨v,t,Or.inr z⟩⟩

lemma sycamore_keep_low (e : x ∈ sequoiaEdges ridgeRoot sycamoreArrow (sycamoreKeep a k)) :
    cardamomRoot (150*(k+3)) x < cragH (rowanLevel a k) ∧
    cardamomRoot (150*(k+3)) (3*x+2) < cragH (rowanLevel a k) := by
  obtain ⟨i,p⟩ := mem_filter.mp e
  obtain ⟨v,q⟩ := mem_sdiff.mp i
  have t : cardamomRoot (150*(k+3)) x ≠ cardamomRoot (150*(k+3)) (3*x+2) :=
    fun h => p (endive_final h)
  unfold rowanHigh at q
  have d := sycamore_avoid v t q
  exact ⟨lt_of_not_ge d.1,lt_of_not_ge d.2⟩

lemma sycamore_loss (a k : ℕ) :
    sycamoreRate k (inputRow k) ≤ sycamoreRate k (sycamoreKeep a k) +
      rowanLoss k (150*(k+3)) (rowanLevel a k) := by
  rw [sycamoreRate,sycamoreRate,rowanLoss,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have f : inputRow k ⊆ sycamoreKeep a k ∪ rowanHigh k (150*(k+3)) (rowanLevel a k) := by
    intro x h
    by_cases v : x ∈ rowanHigh k (150*(k+3)) (rowanLevel a k)
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,v⟩)
  unfold sycamoreCount
  exact_mod_cast sequoia_delete f ridgeRoot sycamoreArrow

theorem sycamore_criterion (u : 0 < a) (h : Summable fun k : ℕ =>
    sycamoreRate k (sycamoreKeep a k)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  have t := rowan_tail (s:=fun k => 150*(k+3)) u (Eventually.of_forall fun _ => le_rfl)
  apply spruce_criterion
  refine Summable.of_nonneg_of_le (fun k => by unfold spruceRate; positivity) ?_
    (sycamore_series.add (h.add t))
  intro k
  linarith only [sycamore_loss a k]

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


def pistachioName (z : ℕ) := if z = 1 then 0 else z+2

noncomputable def pistachioTargets (j : ℕ) := (burnetHeads j).image pistachioName

noncomputable def pistachioLength (j : ℕ) := (burnetHeads j).card + 2^(19*j)

def pistachioIndex (a k : ℕ) := (rowanLevel a k+19)/20

lemma pistachio_head (x j : ℕ) (u : ridgeRoot x < cragH j) :
    ridgeRoot x ∈ burnetHeads j := by
  refine mem_filter.mpr ⟨mem_range.mpr u,le_antisymm (cardamom_self ..) ?_⟩
  exact (ridge_same (ridge_true x)).le.trans (caper_le (20*j) (ridgeRoot x))

lemma pistachio_edge (e : x ∈ sequoiaEdges ridgeRoot sycamoreArrow (sycamoreKeep a k))
    (p : x ∉ rowanHigh k (150*(k+3)) j) :
    sequoiaSink sycamoreArrow x ∈ pistachioTargets j := by
  obtain ⟨i,d⟩ := mem_filter.mp e
  have t : cardamomRoot (150*(k+3)) x ≠ cardamomRoot (150*(k+3)) (3*x+2) :=
    fun h => d (endive_final h)
  unfold rowanHigh at p
  have z := (sycamore_avoid (mem_sdiff.mp i).1 t p).2
  have b : ridgeRoot (3*x+2) < cragH j :=
    (caper_le _ _).trans_lt (lt_of_not_ge z)
  exact mem_image_of_mem pistachioName (pistachio_head _ j b)

theorem pistachio_length :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (pistachioLength j:ℝ) ≤ B*2^(19*j) := by
  obtain ⟨B,h,v⟩ := burnet_heads
  refine ⟨B+1,by positivity,fun j => ?_⟩
  rw [pistachioLength,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul,one_mul]
  exact add_le_add (v j) le_rfl

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


lemma pistachio_index (a k : ℕ) :
    rowanLevel a k ≤ 20*pistachioIndex a k ∧
    20*pistachioIndex a k ≤ rowanLevel a k+19 ∧
    20*pistachioIndex a k ≤ 150*(k+3) := by
  have v := rowan_level a k
  unfold pistachioIndex
  omega

noncomputable def pistachioLoss (k j : ℕ) :=
  rowanLoss k (150*(k+3)) j / (2:ℝ)^(19*j)

lemma pistachio_price (m : 0 < k) (v : rowanLevel a k ≤ 20*j) (p : 0 < B) (q : 0 < C)
    (w : rowanLoss k (150*(k+3)) j ≤ B*(1/((k:ℝ)*2^j)) + C*(1/(k:ℝ)^3)) :
    pistachioLoss k j ≤ B*(1/((k:ℝ)*2^(rowanLevel a k))) + C*(1/(k:ℝ)^3) := by
  refine (div_le_div_of_nonneg_right w (by positivity : 0 ≤ (2:ℝ)^(19*j))).trans ?_
  rw [add_div,mul_div_assoc B,div_div, mul_assoc,← pow_add,
    show j+19*j = 20*j by omega]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) v) (Nat.cast_nonneg _))) p.le
  · exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem pistachio_losses (u : 0 < a) :
    Summable fun k : ℕ => pistachioLoss k (pistachioIndex a k) := by
  obtain ⟨L,B,C,b,c,t⟩ := rowan_high
  have g := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  refine Summable.of_norm_bounded_eventually
    (((rowan_condense u).mul_left B).add (g.mul_left C)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (L+1)] with k e
  rw [Real.norm_of_nonneg (by unfold pistachioLoss rowanLoss;positivity)]
  have l := pistachio_index a k
  exact pistachio_price (by omega) l.1 b c (t k _ _ (by omega) le_rfl l.2.2)

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


noncomputable def pistachioCap (f g : ℕ → ℕ) (E : Finset ℕ) (L : ℕ) :=
  mesquiteCap (sequoiaSource f) (sequoiaSink g) 1 0 (sequoiaEdges f g E) L

noncomputable def pistachioRate (a k : ℕ) (f g : ℕ → ℕ) :=
  (pistachioCap f g (sycamoreKeep a k) (pistachioLength (pistachioIndex a k)):ℝ) /
    (2^k * Real.sqrt k)

lemma pistachio_compare (a k j : ℕ) :
    2^(19*j)*sycamoreCount (sycamoreKeep a k) ≤
      2^(19*j)*pistachioCap ridgeRoot sycamoreArrow (sycamoreKeep a k) (pistachioLength j) +
      (rowanHigh k (150*(k+3)) j).card := by
  refine mesquite_discard (U:=pistachioTargets j) (by decide : (1:ℕ) ≠ 0)
    (fun _ e => pistachio_edge e) ?_
  exact Nat.add_le_add_right card_image_le _

lemma pistachio_pay {d p q N : ℕ} (u : 0 < d) (v : d*p ≤ d*q+N)
    (l : 0 ≤ W) : (p:ℝ)/W ≤ q/W + N/W/(d:ℝ) := by
  rw [div_right_comm,← add_div]
  refine div_le_div_of_nonneg_right ?_ l
  have t : (d:ℝ)*p ≤ d*q + N := by exact_mod_cast v
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

theorem pistachio_short (a k : ℕ) :
    sycamoreRate k (sycamoreKeep a k) ≤ pistachioRate a k ridgeRoot sycamoreArrow +
      pistachioLoss k (pistachioIndex a k) := by
  have t := pistachio_pay (W:=(2:ℝ)^k * Real.sqrt k) (by positivity)
    (pistachio_compare a k (pistachioIndex a k)) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  exact t

theorem pistachio_criterion (u : 0 < a)
    (h : Summable fun k : ℕ => pistachioRate a k ridgeRoot sycamoreArrow) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  sycamore_criterion u (Summable.of_nonneg_of_le (fun _ => by unfold sycamoreRate;positivity)
    (pistachio_short a) (h.add (pistachio_losses u)))

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


lemma pistachio_index_cost (a k : ℕ) :
    20*a*pistachioIndex a k ≤ 20*a+(a+1)*rowanBand (Nat.log 2 k) := by
  let d := rowanBand (Nat.log 2 k)
  have t := Nat.mul_le_mul_left a (pistachio_index a k).2.1
  change a*(20*pistachioIndex a k) ≤ a*(d+d/a+1+19) at t
  change 20*a*pistachioIndex a k ≤ 20*a+(a+1)*d
  nlinarith only [t,Nat.mul_div_le d a]

lemma pistachio_log (k : ℕ) :
    2^rowanBand (Nat.log 2 k) ≤ 2*(1+Nat.log 2 k) := by
  rw [rowanBand,pow_succ',add_comm 1]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))

/-- The length allowance grows with exponent 19(a+1)/(20a)
on 1+log k. For a = 20 this is 399/400. -/
theorem pistachio_power (a : ℕ) :
    ∃ C : ℕ, ∀ k : ℕ, (pistachioLength (pistachioIndex a k))^(20*a) ≤
      C*(1+Nat.log 2 k)^(19*(a+1)) := by
  obtain ⟨B,_,t⟩ := pistachio_length
  obtain ⟨A,p⟩ := exists_nat_gt B
  let r := 19*(a+1)
  refine ⟨A^(20*a)*2^(19*(20*a))*2^r,fun k => ?_⟩
  let j := pistachioIndex a k
  let d := rowanBand (Nat.log 2 k)
  have v : pistachioLength j ≤ A*2^(19*j) := by
    exact_mod_cast (t j).trans (mul_le_mul_of_nonneg_right p.le (by positivity))
  have w : 19*j*(20*a) ≤ 19*(20*a)+d*r := by
    unfold r d j
    nlinarith only [pistachio_index_cost a k]
  refine (Nat.pow_le_pow_left v (20*a)).trans ?_
  rw [mul_pow,← pow_mul]
  calc A^(20*a)*2^(19*j*(20*a))
    _ ≤ A^(20*a)*2^(19*(20*a)+d*r) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w)
    _ = A^(20*a)*2^(19*(20*a))*(2^d)^r := by rw [pow_add,pow_mul 2 d,mul_assoc]
    _ ≤ A^(20*a)*2^(19*(20*a))*(2*(1+Nat.log 2 k))^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pistachio_log k) _)
    _ = _ := by rw [mul_pow 2,← mul_assoc]

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


def TamarindMeet (u x y : ℕ) :=
  ∃ i ≤ u, ∃ j ≤ u, shortcutStep^[i] x = shortcutStep^[j] y

/-- Least start whose first u steps, including time zero, meet the
first u steps from x. It suffices to search y in [0,x]. -/
noncomputable def tamarindMin (u x : ℕ) :=
  Nat.find (show ∃ y, TamarindMeet u x y from ⟨x,0,by omega,0,by omega,rfl⟩)

lemma tamarind_spec (u x : ℕ) : TamarindMeet u x (tamarindMin u x) :=
  Nat.find_spec (show ∃ y, TamarindMeet u x y from ⟨x,0,by omega,0,by omega,rfl⟩)

lemma tamarind_le (h : TamarindMeet u x y) : tamarindMin u x ≤ y :=
  Nat.find_min' (show ∃ y, TamarindMeet u x y from ⟨x,0,by omega,0,by omega,rfl⟩) h

lemma tamarind_small (u x : ℕ) : tamarindMin u x ≤ x :=
  tamarind_le ⟨0,by omega,0,by omega,rfl⟩

lemma tamarind_iter (x n : ℕ) :
    ridgeRoot (shortcutStep^[n] x) = ridgeRoot x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',sycamore_invariant,ih]

lemma tamarind_lower (u x : ℕ) : ridgeRoot x ≤ tamarindMin u x := by
  obtain ⟨i,_,j,_,e⟩ := tamarind_spec u x
  have t := congrArg ridgeRoot e
  rw [tamarind_iter,tamarind_iter] at t
  exact ridge_le (ridge_equal.mp t)

lemma tamarind_stable (x : ℕ) : ∀ᶠ u in atTop, tamarindMin u x = ridgeRoot x := by
  obtain ⟨i,j,e⟩ := caper_same (ridge_true x)
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with u a b
  exact le_antisymm (tamarind_le ⟨i,a,j,b,e⟩) (tamarind_lower ..)

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


lemma tamarind_path {f g F G : ℕ → ℕ} (p : RedwoodPath f g s t S)
    (u : ∀ i ∈ S, f i = F i) (v : ∀ i ∈ S, g i = G i) : RedwoodPath F G s t S := by
  induction p with
  | start => exact .start
  | @step i T h x y ih =>
    have a := u i (mem_insert_self ..)
    have b := v i (mem_insert_self ..)
    have w := ih (fun j e => u j (mem_insert_of_mem e)) (fun j e => v j (mem_insert_of_mem e))
    rw [a] at w
    rw [b] at x ⊢
    refine .step w x (fun j e => ?_)
    rw [← b,← v j (mem_insert_of_mem e)]
    exact y j e

lemma tamarind_cap {E : Finset ℕ} {f g F G : ℕ → ℕ} (u : ∀ i ∈ E, f i = F i) (v : ∀ i ∈ E, g i = G i)
    (L : ℕ) : pistachioCap f g E L ≤ pistachioCap F G E L := by
  obtain ⟨A,p,q,w⟩ := mesquite_attain (show (1:ℕ) ≠ 0 by decide)
    (sequoiaSource f) (sequoiaSink g) (sequoiaEdges f g E) L
  rw [pistachioCap,← w,pistachioCap]
  refine mesquite_le (by decide : (1:ℕ) ≠ 0) ⟨?_,p.2⟩ q
  intro T e
  obtain ⟨l,r⟩ := p.1 T e
  have b : T ⊆ E := l.trans (filter_subset ..)
  constructor
  · intro i d
    have j := b d
    exact mem_filter.mpr ⟨j,by rw [← u i j,← v i j];exact (mem_filter.mp (l d)).2⟩
  exact tamarind_path r
    (fun i d => by rw [sequoiaSource,sequoiaSource,u i (b d)])
    (fun i d => by rw [sequoiaSink,sequoiaSink,v i (b d)])

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


noncomputable def tamarindLabel (k : ℕ) (u : ℕ → ℕ) (x : ℕ) :=
  let z := cardamomRoot (150*(k+3)) x
  tamarindMin (u z) z

noncomputable def tamarindRight (k : ℕ) (u : ℕ → ℕ) (x : ℕ) :=
  tamarindLabel k u (3*x+2)

noncomputable def tamarindRate (a k : ℕ) (u : ℕ → ℕ) :=
  pistachioRate a k (tamarindLabel k u) (tamarindRight k u)

/-- Every needed lookup is below the opening cutoff. Edges with equal
opening labels are loops at every table and can be skipped entirely. -/
theorem tamarind_table (a k : ℕ) (u : ℕ → ℕ) :
    sequoiaEdges (tamarindLabel k u) (tamarindRight k u) (sycamoreKeep a k) =
      sequoiaEdges (tamarindLabel k u) (tamarindRight k u)
      ((inputRow k).filter (fun x =>
        cardamomRoot (150*(k+3)) x < cragH (rowanLevel a k) ∧
        cardamomRoot (150*(k+3)) (3*x+2) < cragH (rowanLevel a k))) := by
  ext i
  simp only [sequoiaEdges,mem_filter]
  have z (e : tamarindLabel k u i ≠ tamarindRight k u i) :
      cardamomRoot (150*(k+3)) i ≠ cardamomRoot (150*(k+3)) (3*i+2) := by
    intro w
    apply e
    simp only [tamarindRight,tamarindLabel,w]
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨d,r⟩ := mem_sdiff.mp v
    unfold rowanHigh at r
    have t := sycamore_avoid d (z e) r
    exact ⟨⟨d,lt_of_not_ge t.1,lt_of_not_ge t.2⟩,e⟩
  rintro ⟨⟨d,l,r⟩,e⟩
  refine ⟨mem_sdiff.mpr ⟨d,?_⟩,e⟩
  have t {P : ℕ → Prop} (h : i ∈ rowanSelect k (150*(k+3)) P) :
      P (cardamomRoot (150*(k+3)) i) ∨ P (cardamomRoot (150*(k+3)) (3*i+2)) :=
    (mem_filter.mp h).2.2
  unfold rowanHigh
  exact fun h => (t h).elim l.not_ge r.not_ge

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


lemma tamarind_point (k x : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ → ℕ, (∀ z, n ≤ u z) →
      tamarindLabel k u x = ridgeRoot x := by
  let z := cardamomRoot (150*(k+3)) x
  obtain ⟨N,t⟩ := eventually_atTop.mp (tamarind_stable z)
  filter_upwards [eventually_ge_atTop N] with n b u h
  exact (t _ (b.trans (h z))).trans
    (ridge_same (caper_true (cardamom_true (150*(k+3)) x))).symm

lemma tamarind_octave (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ → ℕ, (∀ z, n ≤ u z) →
      tamarindRate a k u = pistachioRate a k ridgeRoot sycamoreArrow := by
  have v := (eventually_all_finset (sycamoreKeep a k) (p:=fun x n =>
    ∀ u : ℕ → ℕ, (∀ z, n ≤ u z) → tamarindLabel k u x = ridgeRoot x)).mpr
      (fun x _ => tamarind_point k x)
  have w := (eventually_all_finset (sycamoreKeep a k) (p:=fun x n =>
    ∀ u : ℕ → ℕ, (∀ z, n ≤ u z) → tamarindRight k u x = sycamoreArrow x)).mpr
      (fun x _ => tamarind_point k (3*x+2))
  filter_upwards [v,w] with n y b u t
  have g : ∀ i ∈ sycamoreKeep a k, tamarindLabel k u i = ridgeRoot i := fun i r => y i r u t
  have j : ∀ i ∈ sycamoreKeep a k, tamarindRight k u i = sycamoreArrow i := fun i r => b i r u t
  have e := le_antisymm (tamarind_cap g j (pistachioLength (pistachioIndex a k)))
    (tamarind_cap (fun i r => (g i r).symm) (fun i r => (j i r).symm) _)
  rw [tamarindRate,pistachioRate,pistachioRate,e]

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


lemma tamarind_zero (h : NoNontrivialCycle ∧ NoDivergentOrbit) (a k : ℕ) :
    pistachioRate a k ridgeRoot sycamoreArrow = 0 := by
  have v : sequoiaOut ridgeRoot sycamoreArrow (sycamoreKeep a k) = ∅ := by
    refine filter_eq_empty_iff.mpr fun x _ w => w.2 ?_
    exact (chicory_central (3*x+2)).mpr (collatz_of_open_steps h.1 h.2 (3*x+2) (by omega))
  have b := sequoia_upper ridgeRoot sycamoreArrow (sycamoreKeep a k)
  rw [v,card_empty] at b
  have c : pistachioCap ridgeRoot sycamoreArrow (sycamoreKeep a k)
      (pistachioLength (pistachioIndex a k)) = 0 :=
    Nat.eq_zero_of_le_zero ((mesquite_upper (by decide : (1:ℕ) ≠ 0) _ _ _ _).trans b)
  rw [pistachioRate,c,Nat.cast_zero,zero_div]

lemma tamarind_window (a K : ℕ) :
    ∃ n : ℕ, ∀ u : ℕ → ℕ, (∀ z, n ≤ u z) → ∀ k ∈ range K,
      tamarindRate a k u = pistachioRate a k ridgeRoot sycamoreArrow := by
  have b : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range K, ∀ u : ℕ → ℕ, (∀ z, n ≤ u z) →
      tamarindRate a k u = pistachioRate a k ridgeRoot sycamoreArrow :=
    (eventually_all_finset _).mpr fun k _ => tamarind_octave a k
  obtain ⟨n,t⟩ := b.exists
  exact ⟨n,fun u h k r => t k r u h⟩

end CollatzConjecture.Ceiling.ShortComponentReturns

namespace CollatzConjecture.Ceiling.ShortComponentReturns
open Finset Filter Topology InvariantDensity TaoDensity NamedEdgeReturns SummableIntervalImbalance SummableDilationError CriticalForwardScore LogarithmicRootCuts FeeAgreementBounds WholeOctaveBlocks CallerMinimumCharge PermanentComponentFees BulkComponentLaw CommonOrbitTwentieth FreeDeletionReserve SublinearMergerPowers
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


/-- For arbitrarily large requests R, use at least R octaves and a single
table of direct two-trace minima, searching at least R steps on both
traces. The table can be chosen anew on every request. -/
theorem tamarind_test (u : 0 < a) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∃ B : ℝ, ∀ R : ℕ, ∃ K ≥ R, ∃ w : ℕ → ℕ, (∀ z, R ≤ w z) ∧
        ∑ k ∈ range K, tamarindRate a k w ≤ B := by
  constructor
  · intro h
    refine ⟨0,fun R => ?_⟩
    obtain ⟨n,t⟩ := tamarind_window a R
    refine ⟨R,le_rfl,fun _ => n+R,fun _ => Nat.le_add_left R n,le_of_eq ?_⟩
    exact sum_eq_zero fun k e => (t _ (fun _ => Nat.le_add_right n R) k e).trans
      (tamarind_zero h a k)
  rintro ⟨B,h⟩
  apply pistachio_criterion u
  refine summable_of_sum_range_le (c:=B)
    (fun k => by unfold pistachioRate;positivity) ?_
  intro m
  obtain ⟨n,t⟩ := tamarind_window a m
  obtain ⟨K,q,w,p,b⟩ := h (n+m)
  have f : ∀ z, n ≤ w z := fun z => (Nat.le_add_right n m).trans (p z)
  refine le_trans (b:=∑ k ∈ range m, tamarindRate a k w) (le_of_eq ?_) ?_
  · exact sum_congr rfl fun k e => (t w f k e).symm
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m ≤ K))
    (fun _ _ _ => by unfold tamarindRate pistachioRate;positivity)).trans b

end CollatzConjecture.Ceiling.ShortComponentReturns
