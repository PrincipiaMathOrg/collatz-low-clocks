import Collatz.Community.Ledger.FreeDeletionReserve
import Collatz.Community.Ledger.BroadClockOrientation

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
# A square-root gain on genuine mergers

For the forward arms in Anton Shakov n-a9bd8a5d1a and his component
savings program n-9dee0c0f3f. Uses the selected upper comparison
(based on Eric Hou's progression method), the ordinary lower estimate
from SelectedLandingRates, and the deletion price of FreeDeletionReserve.

On 2^k <= x < 2^(k+1), write p for the fraction of x,3x+2 distinct
in the free partition at s and joined at j, where 150*(k+3) <= s <= j.

* cashew_relative. sqrt(k) p <= B delta + C/k^2 for all large k.
  Here delta is the minimum fraction to delete on [1,2^(k+1)] so that
  the two partitions of the remaining vertices agree.
* cashew_reserve. The drop of the deletion reserve pays for delta.
* cashew_uniform. Even counting all later mergers together, the
  left hand side tends to zero uniformly in the opening s.
* cashew_observation. The finite non-equality fraction and the true
  non-equality fraction differ by o(1/sqrt(k)).
* cashew_under_collatz. If both open steps hold, the finite rate
  itself in the same units tends to zero. No converse asserted.

Mark a first entry below 2^(k/2) if its opening class has no surviving
representative in the deletion prefix. A timely ordinary start carrying
the mark is deleted, so skerry_prefix controls the natural density of
this mark. A timely new merger has distinct landings and at least one
mark, so skerry_select applies to the two arms. Late inputs on either
arm cost O(2^k/k^3). No estimate here forces the permanent rate to vanish.
-/

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- The deletion cover may remove only parts of some classes.
We mark a class only when it has no remaining representative. -/
def CashewGone (s N : ℕ) (E : Finset ℕ) (y : ℕ) :=
  ∀ x ∈ Icc 1 N, cardamomRoot s x = cardamomRoot s y → x ∈ E

def CashewMark (k s N : ℕ) (E : Finset ℕ) :=
  SelectedBelow (2^(k/2))
    ((range (2^(k/2))).filter (CashewGone s N E))

lemma cashew_stable (k s N : ℕ) (E : Finset ℕ) :
    facetStable (2^(k/2)) (CashewMark k s N E) := selected_rule _ _

lemma cashew_launch {E : Finset ℕ} (u : 150*(k+3) ≤ s) (a : x < 2^s)
    (b : launch k (k/2) x < 2^(k/2)) :
    cardamomRoot s x = cardamomRoot s (launch k (k/2) x) ∧
    (CashewMark k s N E x ↔ CashewGone s N E x) := by
  have t : cardamomRoot s x = cardamomRoot s (launch k (k/2) x) :=
    cardamom_eq (cardamom_segment a ((lag_bounds _ _ _).1.trans u))
  refine ⟨t,?_⟩
  let A := (range (2^(k/2))).filter (CashewGone s N E)
  have f : DropsBelow (2^(k/2)) (lag (2^(k/2)) (150*(k+3)) x) x (launch k (k/2) x) :=
    lag_drops b
  rw [CashewMark,← UniformPassagePower.DropsBelow.carries f le_rfl (selected_rule _ A),selected_immediate b]
  simp only [A,mem_filter,mem_range,b,true_and,CashewGone,t]

lemma cashew_gone {E : Finset ℕ} (h : EndiveCover s j N E) (l : s ≤ j)
    (f : cardamomRoot s x ≠ cardamomRoot s y) (t : cardamomRoot j x = cardamomRoot j y) :
    CashewGone s N E x ∨ CashewGone s N E y := by
  by_contra! p
  unfold CashewGone at p
  push Not at p
  obtain ⟨⟨a,i,v,b⟩,⟨d,r,w,z⟩⟩ := p
  have g : cardamomRoot j a = cardamomRoot j d :=
    (endive_older l v).trans (t.trans (endive_older l w).symm)
  exact f (v.symm.trans ((h _ i b _ r z g).trans w))

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


noncomputable def cashewLate (k : ℕ) :=
  population (LateThrough (k/2) (k+3)) (2^(k+3)-1)

lemma cashew_half :
    ∃ L : ℕ, ∀ k ≥ L, broadHeight (k^3) ≤ k/2 := by
  obtain ⟨L,h⟩ := broad_height
  refine ⟨L+16,fun k p => ?_⟩
  have v := Nat.le_self_pow (by decide : 3 ≠ 0) k
  have e := h (k^3) (by omega)
  have f : k^3 < (k/2+1)^4 := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℕ) ≤ 2^4 by decide)
    calc
      _ ≤ k * k^3 := Nat.mul_le_mul_right _ (by omega)
      _ = k^4 := (pow_succ' k 3).symm
      _ < (2*(k/2+1))^4 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = _ := mul_pow ..
  exact le_of_not_gt fun r => (e.trans_lt f).not_ge (Nat.pow_le_pow_left r 4)

/-- Missing the broad deadline costs a third inverse power of k 
on the original octave, with room for both arms. -/
theorem cashew_late :
    ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ k ≥ L, (0:ℕ) < k →
      ((cashewLate k).card:ℝ) ≤ B*2^k/(k:ℝ)^3 := by
  obtain ⟨L,h⟩ := cashew_half
  obtain ⟨D,d,t⟩ := late_power
  refine ⟨L,128*D*8,by positivity,fun k s p => ?_⟩
  have w := t (k/2) (k+3) (2^(k+3)-1) (by have := Nat.two_pow_pos (k+3);omega)
  have z : ((k:ℝ)^3) ≤ 128*2^(5*(k/2/350)) := by
    calc
      _ = (↑(k^3:ℕ):ℝ) := by push_cast;rfl
      _ ≤ _ := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (k^3))
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=3*(Nat.log 2 (k^3)/7)))).trans
        ((scale_gap _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
            (Nat.mul_le_mul_left 5 (Nat.div_le_div_right (h k s)))) (by norm_num)))
  have y : (↑(2^(k+3)-1:ℕ):ℝ) ≤ 2^k*8 := by
    refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq ?_
    push_cast
    rw [pow_add]
    norm_num
  rw [le_div_iff₀ (by positivity)]
  unfold cashewLate
  refine (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans ?_
  have e := w.trans (mul_le_mul_of_nonneg_left y d.le)
  linarith only [e]

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


lemma cashew_box (e : x ∈ inputRow k) :
    x ∈ Icc 1 (2^(k+1)) ∧ x ∈ Icc 1 (2^(k+3)-1) ∧ 3*x+2 ∈ Icc 1 (2^(k+3)-1) := by
  obtain ⟨i,j⟩ := mem_Ico.mp e
  have t := Nat.two_pow_pos k
  rw [pow_succ] at j
  simp only [mem_Icc,pow_add]
  omega

lemma cashew_free (a : 150*(k+3) ≤ s) (b : x ∈ Icc 1 (2^(k+3)-1)) :
    x < 2^s := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (by omega : k+3 ≤ s))
  obtain ⟨_,u⟩ := mem_Icc.mp b
  have := Nat.two_pow_pos (k+3)
  omega

lemma cashew_good (b : x ∈ Icc 1 (2^(k+3)-1)) (l : x ∉ cashewLate k) :
    launch k (k/2) x < 2^(k/2) :=
  lt_of_not_ge (fun e => l (crest_pop.mpr ⟨b,lag_none e⟩))

lemma cashew_count (S : Finset ℕ) (p c : ℕ) (P : ℕ → Prop) :
    facetCount S p c P =
      ((S.filter (fun x => P (3^p*x+c))).card:ℝ) := by
  simp only [facetCount,MovingLanding.flag,sum_boole]
  rfl

/-- Every timely ordinary start carrying the mark is deleted. -/
lemma cashew_donor (s : ℕ) (a : 150*(k+3) ≤ s) (E : Finset ℕ) :
    facetCount (inputRow k) 0 0 (CashewMark k s (2^(k+1)) E) ≤
      (E.card:ℝ) + (cashewLate k).card := by
  rw [cashew_count,← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le E (cashewLate k))
  intro x h
  obtain ⟨i,j⟩ := mem_filter.mp h
  by_cases v : x ∈ cashewLate k
  · exact mem_union_right _ v
  obtain ⟨g,b,_⟩ := cashew_box i
  simp only [pow_zero,one_mul,add_zero] at j
  exact mem_union_left _ (((cashew_launch a (cashew_free a b)
    (cashew_good b v)).2.mp j) x g rfl)

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


lemma cashew_all (k : ℕ) :
    facetRows (2^k) 0 (range (2^0)) = inputRow k := by
  ext x
  simp [facetRows,inputRow,pow_succ']
  omega

/-- The selected upper comparison needs the density of a moving event.
The lower half of the same prefix estimate reads it on ordinary starts. -/
lemma cashew_flux :
    ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ k ≥ L, ∀ P ρ, facetStable (2^(k/2)) P →
      facetMean P ρ → 2*(2:ℝ)^k*(scale*ρ) ≤
        facetCount (inputRow k) 0 0 P + B*2^k/(k:ℝ)^3 := by
  obtain ⟨L,D,B,_,t,h⟩ := skerry_prefix (show 0 < 3 by decide)
  refine ⟨D,B,t,fun k e P ρ a b => ?_⟩
  have v := h k 0 0 0 _ e (by simp) (by decide)
    le_rfl _ (Subset.rfl) P ρ a b
  dsimp only at v
  rw [cashew_all,row_size] at v
  push_cast at v
  have y := (abs_le.mp v).1
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [y]

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


noncomputable def cashewRows (k s j : ℕ) :=
  (inputRow k).filter (fun x => cardamomRoot s x ≠ cardamomRoot s (3*x+2) ∧
    cardamomRoot j x = cardamomRoot j (3*x+2))

noncomputable def cashewTimely (k s j : ℕ) :=
  (cashewRows k s j).filter (fun x => x ∉ cashewLate k ∧ 3*x+2 ∉ cashewLate k)

/-- Timely new equalities occur only on the unequal-landing sample.
One of the two first entries is marked. -/
lemma cashew_row {E : Finset ℕ} (a : 150*(k+3) ≤ s) (l : s ≤ j)
    (t : EndiveCover s j (2^(k+1)) E) (i : x ∈ cashewTimely k s j) :
    x ∈ broadRows k (k/2) ∧
      (CashewMark k s (2^(k+1)) E x ∨ CashewMark k s (2^(k+1)) E (3*x+2)) := by
  obtain ⟨e,u,v⟩ := mem_filter.mp i
  obtain ⟨p,z,f⟩ := mem_filter.mp e
  obtain ⟨_,b,d⟩ := cashew_box p
  have y := cashew_good b u
  have w := cashew_good d v
  obtain ⟨a₁,t₁⟩ := cashew_launch (N:=2^(k+1)) (E:=E) a (cashew_free a b) y
  obtain ⟨a₂,t₂⟩ := cashew_launch (N:=2^(k+1)) (E:=E) a (cashew_free a d) w
  rw [t₁,t₂]
  refine ⟨mem_filter.mpr ⟨p,y,w,?_⟩,cashew_gone t l z f⟩
  intro r
  exact z (a₁.trans ((congrArg (cardamomRoot s) r).trans a₂.symm))

lemma cashew_rest (k s j : ℕ) :
    ((cashewRows k s j).card:ℝ) ≤ (cashewTimely k s j).card + 2*(cashewLate k).card := by
  let A := (cashewRows k s j).filter (fun x => 3*x+2 ∈ cashewLate k)
  have f : A.card ≤ (cashewLate k).card :=
    card_le_card_of_injOn (fun x => 3*x+2) (fun _ i => (mem_filter.mp i).2)
      (fun x _ y _ h => by dsimp at h;omega)
  have b : cashewRows k s j ⊆ cashewTimely k s j ∪ cashewLate k ∪ A := by
    intro x h
    by_cases q : x ∈ cashewLate k
    · exact mem_union_left _ (mem_union_right _ q)
    by_cases r : 3*x+2 ∈ cashewLate k
    · exact mem_union_right _ (mem_filter.mpr ⟨h,r⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,q,r⟩))
  have y := (card_le_card b).trans (card_union_le ..)
  have z := card_union_le (cashewTimely k s j) (cashewLate k)
  exact_mod_cast (show (cashewRows k s j).card ≤ (cashewTimely k s j).card +
    2*(cashewLate k).card by omega)

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


lemma cashew_split {E : Finset ℕ} (a : 150*(k+3) ≤ s) (l : s ≤ j)
    (t : EndiveCover s j (2^(k+1)) E) :
    let S := cashewTimely k s j
    let P := CashewMark k s (2^(k+1)) E
    (S.card:ℝ) ≤ facetCount S 0 0 P + facetCount S 1 2 P := by
  intro S P
  rw [cashew_count,cashew_count,← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x i
  simp only [mem_union,mem_filter,i,pow_zero,one_mul,add_zero,pow_one,true_and]
  exact (cashew_row a l t i).2

lemma cashew_charge :
    ∃ (L : ℕ) (B : ℝ), 0 < B ∧ ∀ k s j : ℕ, L ≤ k → 150*(k+3) ≤ s → s ≤ j →
      ∀ E, EndiveCover s j (2^(k+1)) E → ∀ ρ, facetMean (CashewMark k s (2^(k+1)) E) ρ →
        Real.sqrt k * (cashewTimely k s j).card ≤
          2*(B*2^k*(scale*ρ+1/(k:ℝ)^3)) := by
  obtain ⟨L,D,B,_,t,h⟩ := skerry_select (show 0 < 3 by decide)
  refine ⟨L+D,B,t,?_⟩
  intro k s j z a l E w ρ m
  let S := cashewTimely k s j
  have p : S ⊆ broadRows k (k/2) := fun _ i => (cashew_row a l w i).1
  have u := p.trans (broad_subset ..)
  have f (x : ℕ) (i : x ∈ S) : ferryApart (2^(k/2)) x := broad_apart (p i)
  have g (b c : ℕ) (v : L*b ≤ k) (e : c < 3^b) :=
    h k _ _ b c (by omega) v le_rfl le_rfl e S u f _ ρ (cashew_stable k s _ E) m
  refine (mul_le_mul_of_nonneg_left (cashew_split a l w) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add (g 0 0 (by simp) (by decide)) (g 1 2 (by omega) (by decide))

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- Assemble the comparison and the error on slow rows. -/
lemma cashew_scale {B C D X K P Y Z M E : ℝ} (b : 0 < B) (c : 0 < C) (d : 0 < D)
    (x : 0 < X) (k : 1 ≤ K)
    (u : Real.sqrt K * Y ≤ 2*(B*X*(P+1/K^3)))
    (v : 2*X*P ≤ E + Z + C*X/K^3) (z : Z ≤ D*X/K^3) (w : M ≤ Y+2*Z) :
    Real.sqrt K * M ≤ B*E + (B*(D+C+2)+2*D)*X/K^2 := by
  have p := mul_le_mul_of_nonneg_left w (Real.sqrt_nonneg K)
  have l : Real.sqrt K ≤ K := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  have t := mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg K)
  have r : 0 < K := by linarith
  have a : Real.sqrt K * Z ≤ D*X/K^2 := by
    refine t.trans ((mul_le_mul_of_nonneg_right l (by positivity)).trans_eq ?_)
    field_simp
  have g : 0 ≤ B*(D+C+2)*X := by positivity
  have i : B*(D+C+2)*X/K^3 ≤ B*(D+C+2)*X/K^2 :=
    div_le_div_of_nonneg_left g (by positivity) (pow_le_pow_right₀ k (by decide))
  have j := mul_le_mul_of_nonneg_left (v.trans (add_le_add (add_le_add le_rfl z) le_rfl)) b.le
  simp only [div_eq_mul_inv] at u j a i ⊢
  linarith only [u,p,a,i,j]

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- The factor on the left is the square root of the octave index.
The cardinality on the right can use any deletion cover, including
a minimum one. -/
theorem cashew_bound :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s j : ℕ, L ≤ k → 150*(k+3) ≤ s → s ≤ j →
      ∀ E, EndiveCover s j (2^(k+1)) E →
        Real.sqrt k * (cashewRows k s j).card ≤ B*E.card + C*2^k/(k:ℝ)^2 := by
  obtain ⟨L,B,b,t⟩ := cashew_charge
  obtain ⟨J,C,c,d⟩ := cashew_flux
  obtain ⟨I,D,y,z⟩ := cashew_late
  refine ⟨L+J+I+1,B,B*(D+C+2)+2*D,b,by positivity,?_⟩
  intro k s j e a l E h
  have p := cashew_stable k s (2^(k+1)) E
  obtain ⟨ρ,m⟩ := facet_mean p
  have w := t k s j (by omega) a l E h ρ m
  have g := (d k (by omega) _ ρ p m).trans
    (add_le_add (cashew_donor s a E) le_rfl)
  exact cashew_scale b c y (by positivity) (by exact_mod_cast (show 1 ≤ k by omega))
    w g (z k (by omega) (by omega)) (cashew_rest k s j)

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- Fraction on the full octave in units of 1/sqrt(k). -/
noncomputable def cashewRate (k s j : ℕ) :=
  Real.sqrt k * (cashewRows k s j).card / 2^k

lemma cashew_ratio (k s j : ℕ) :
    (endiveMin s j (2^(k+1)):ℝ) / 2^k = 2*endiveRatio s j (2^(k+1)) := by
  rw [endiveRatio,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ)]
  field_simp

theorem cashew_relative :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s j : ℕ, L ≤ k → 150*(k+3) ≤ s → s ≤ j →
        cashewRate k s j ≤ B*endiveRatio s j (2^(k+1)) + C/(k:ℝ)^2 := by
  obtain ⟨L,B,C,b,c,t⟩ := cashew_bound
  refine ⟨L,2*B,C,by positivity,c,?_⟩
  intro k s j e a l
  obtain ⟨E,_,v,w⟩ := endive_attain s j (2^(k+1))
  have g := (t k s j e a l E v).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) b.le) le_rfl)
  refine (div_le_div_of_nonneg_right g (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq ?_
  rw [add_div,mul_div_assoc,cashew_ratio,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  ring

theorem cashew_reserve :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s j : ℕ, L ≤ k → 150*(k+3) ≤ s → s ≤ j →
        cashewRate k s j ≤ B*(endiveReserve s-endiveReserve j) + C/(k:ℝ)^2 := by
  obtain ⟨L,B,C,b,c,t⟩ := cashew_relative
  refine ⟨L,B,C,b,c,fun k s j e a l => (t _ _ _ e a l).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (endive_block l (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k+1 < s))) b.le) le_rfl

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- Distinct in the opening and joined at *some* future date,
equivalently equal in the unrestricted component relation. -/
noncomputable def cashewFuture (k s : ℕ) :=
  (inputRow k).filter (fun x => cardamomRoot s x ≠ cardamomRoot s (3*x+2) ∧
    ridgeRoot x = ridgeRoot (3*x+2))

noncomputable def cashewFutureRate (k s : ℕ) :=
  Real.sqrt k * (cashewFuture k s).card / 2^k

lemma cashew_current (k s : ℕ) :
    ∃ j ≥ s, cashewRows k s j = cashewFuture k s := by
  have v : ∀ᶠ j in atTop, ∀ n ∈ inputRow k, cardamomRoot j n = ridgeRoot n ∧
      cardamomRoot j (3*n+2) = ridgeRoot (3*n+2) :=
    (eventually_all_finset _).mpr fun n _ => (caper_stable n).and (caper_stable _)
  obtain ⟨j,l,e⟩ := ((eventually_ge_atTop s).and v).exists
  refine ⟨j,l,?_⟩
  ext n
  simp only [cashewRows,cashewFuture,mem_filter]
  apply and_congr_right
  intro i
  rw [(e n i).1,(e n i).2]

theorem cashew_future :
    ∃ (L : ℕ) (B C : ℝ), 0 < B ∧ 0 < C ∧
      ∀ k s : ℕ, L ≤ k → 150*(k+3) ≤ s →
        cashewFutureRate k s ≤ B*endiveReserve s + C/(k:ℝ)^2 := by
  obtain ⟨L,B,C,b,c,t⟩ := cashew_reserve
  refine ⟨L,B,C,b,c,fun k s e a => ?_⟩
  obtain ⟨j,l,w⟩ := cashew_current k s
  rw [cashewFutureRate,← w]
  exact (t _ _ _ e a l).trans (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_self _ (endive_remaining _)) b.le) le_rfl)

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- Uniform in every sufficiently long opening clock, including ones
chosen after seeing the entire future. -/
theorem cashew_uniform (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s ≥ 150*(k+3), cashewFutureRate k s < ε := by
  obtain ⟨L,B,C,_,_,t⟩ := cashew_future
  have v : Tendsto (fun s => B*endiveReserve s) atTop (𝓝 0) := by
    simpa using endive_limit.const_mul B
  have w : Tendsto (fun k : ℕ => C*(1/(k:ℝ)^2)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C).tendsto_cofinite_zero
  have g : 0 < ε/2 := by positivity
  obtain ⟨K,b⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds g))
  filter_upwards [eventually_ge_atTop (L+K),w.eventually (gt_mem_nhds g)] with k r y s a
  rw [mul_one_div] at y
  exact (t _ _ (by omega) a).trans_lt (by linarith only [y,b s (by omega)])

theorem cashew_limit {u : ℕ → ℕ} (a : ∀ᶠ k in atTop, 150*(k+3) ≤ u k) :
    Tendsto (fun k => cashewFutureRate k (u k)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [a,cashew_uniform e] with k b t
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold cashewFutureRate;positivity)]
  exact t _ b

end CollatzConjecture.Ceiling.RelativeMergerCost

namespace CollatzConjecture.Ceiling.RelativeMergerCost
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux FreeDeletionReserve BroadClockOrientation SelectedLandingRates SelectedBlockTime WholeOctaveBlocks ApartLandingSquare FirstExitPredecessors ComponentContrast UniformPassagePower DiagonalVisibility CallerMinimumCharge PermanentComponentFees BulkComponentLaw PrefixLandingLaw PassageCount Frontier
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


/-- This finite rate measures failure of *free equality*. It does not
test whether the individual paths terminate. -/
noncomputable def cashewOpen (k s : ℕ) :=
  Real.sqrt k * ((inputRow k).filter (fun x =>
    cardamomRoot s x ≠ cardamomRoot s (3*x+2))).card / 2^k

noncomputable def cashewApart (k : ℕ) :=
  Real.sqrt k * ((inputRow k).filter (fun x =>
    ridgeRoot x ≠ ridgeRoot (3*x+2))).card / 2^k

lemma cashew_read (k s : ℕ) :
    cashewOpen k s - cashewApart k = cashewFutureRate k s := by
  let S := (inputRow k).filter (fun x => cardamomRoot s x ≠ cardamomRoot s (3*x+2))
  let D := (inputRow k).filter (fun x => ridgeRoot x ≠ ridgeRoot (3*x+2))
  have a : D ⊆ S := by
    intro x h
    obtain ⟨i,t⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨i,mt endive_final t⟩
  have b : S \ D = cashewFuture k s := by
    ext x
    rw [Finset.mem_sdiff]
    simp only [S,D,mem_filter,cashewFuture,ne_eq]
    tauto
  have r : (S.card:ℝ) = D.card + ((cashewFuture k s).card:ℝ) := by
    rw [← Nat.cast_add,← b,card_sdiff_of_subset a,Nat.add_sub_of_le (card_le_card a)]
  change Real.sqrt _ * (S.card:ℝ) / _ - Real.sqrt _ * (D.card:ℝ) / _ = _
  rw [cashewFutureRate,r,mul_add,add_div,add_sub_cancel_left]

theorem cashew_observation {u : ℕ → ℕ} (a : ∀ᶠ k in atTop, 150*(k+3) ≤ u k) :
    Tendsto (fun k => cashewOpen k (u k) - cashewApart k) atTop (𝓝 0) := by
  simp_rw [cashew_read]
  exact cashew_limit a

theorem cashew_under_collatz {u : ℕ → ℕ} (a : ∀ᶠ k in atTop, 150*(k+3) ≤ u k)
    (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    Tendsto (fun k => cashewOpen k (u k)) atTop (𝓝 0) := by
  have w (x : ℕ) (p : 0 < x) : ridgeRoot x = ridgeRoot 1 :=
    ridge_same (same_ancestor (collatz_of_open_steps h.1 h.2 x p))
  have t (k : ℕ) : cashewApart k = 0 := by
    have e : (inputRow k).filter (fun x => ridgeRoot x ≠ ridgeRoot (3*x+2)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun x i b => ?_
      exact b ((w x (mem_Icc.mp (cashew_box i).1).1).trans (w _ (by omega)).symm)
    simp [cashewApart,e]
  simpa only [t,sub_zero] using cashew_observation a

end CollatzConjecture.Ceiling.RelativeMergerCost
