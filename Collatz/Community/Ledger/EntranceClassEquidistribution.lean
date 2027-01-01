import Collatz.Community.Ledger.EntranceReadoutErrors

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
# Each entrance chooses a different class of origins

This is the estimate (1) of n-8dce2e2c66 with B=2. Fix the ordinary
graph through N and sample the positive starts through R <= N. Each
payment is either at a first exit or at an entrance to a retained
cycle. Include the home label 4. Starts on cycles have no payment.

For each label z take the largest absolute discrepancy between the
full count and 3^p times the count from one class mod 3^p, maximizing
over every depth p up to d and every class at that depth.

sarcenet_worst gives constants D,Y independent of N,R,d such that,
for d>=1 and 2^(D*d) <= R, the sum of the squares of these individual
maxima is at most Y R^2 / d^4. The maximum is taken before summation.
The constants come from shantung_law. No upper estimate forcing the
unfiltered sum of squares to be small is assumed or proved here.
-/

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma sarcenet_split (A B : Finset ℕ) (p s : ℕ) :
    shantungDifference A p s =
      shantungDifference B p s + shantungDifference (A \ B) p s - shantungDifference (B \ A) p s := by
  let f := fun x : ℕ => (3:ℝ)^p*FourthLevelFlux.flag (x%3^p=s)-1
  have g : (∑ x ∈ A \ B, f x) + ∑ x ∈ B, f x = ∑ x ∈ A ∪ B, f x := by
    rw [← sum_union (sdiff_disjoint),sdiff_union_self_eq_union]
  have h : (∑ x ∈ B \ A, f x) + ∑ x ∈ A, f x = ∑ x ∈ A ∪ B, f x := by
    rw [← sum_union (sdiff_disjoint),sdiff_union_self_eq_union,union_comm]
  simp only [shantungDifference,← shantung_flags]
  unfold f at g h
  linarith only [g,h]

lemma sarcenet_abs (A : Finset ℕ) (e : p ≤ d) (s : ℕ) :
    |shantungDifference A p s| ≤ (3:ℝ)^d*A.card := by
  have b : ((ninonSlice p s A).card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card (filter_subset ..))
  have g : (1:ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
  rw [shantungDifference,abs_le]
  constructor
  · have m := mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (A.card:ℝ))
    linarith only [m,show (0:ℝ) ≤ 3^p*(ninonSlice p s A).card by positivity]
  refine (sub_le_self _ (by positivity)).trans ?_
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) e) b (by positivity) (by positivity)

lemma sarcenet_three (X Y Z : ℝ) :
    (X+Y-Z)^2 ≤ 3*(X^2+Y^2+Z^2) := by
  nlinarith only [sq_nonneg (X-Y),sq_nonneg (X+Z),sq_nonneg (Y+Z)]

end CollatzConjecture.Ceiling.EntranceClassEquidistribution

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma sarcenet_sq (A : Finset ℕ) (e : p ≤ d) (s : ℕ) :
    shantungDifference A p s ^ 2 ≤ ((3:ℝ)^d)^2*(A.card:ℝ)^2 := by
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (sarcenet_abs A e s) 2

lemma sarcenet_compare (G : Finset ℕ) (P₂ : ℕ → ℕ) (N R j t : ℕ) (e : ∀ z, P₁ z ≤ d) :
    (∑ z ∈ G, shantungDifference (bengalineBox N R z) (P₁ z) (P₂ z) ^ 2) ≤ 3*(
      (∑ z ∈ G, |shantungDifference (kashaProxy N R j t z) (P₁ z) (P₂ z)|)^2 +
      ((3:ℝ)^d)^2*(∑ z ∈ G, ((kashaLost N R j t z).card:ℝ)^2) +
      ((3:ℝ)^d)^2*(∑ z ∈ G, ((kashaAdded N R j t z).card:ℝ)^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _))
      le_rfl) le_rfl) (by norm_num))
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [sq_abs,sarcenet_split _ (kashaProxy N R j t z)]
  refine (sarcenet_three ..).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (sarcenet_sq _ (e z) _)) (sarcenet_sq _ (e z) _)) (by norm_num)

end CollatzConjecture.Ceiling.EntranceClassEquidistribution

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

def sarcenetPeriod (H L : ℕ) :=
  max (8+4*(200+L*(H*202))) (200+(3*L+4)*(H*202))

noncomputable def sarcenetCost (Z : ℝ) :=
  (3:ℝ)*((20*Z)^2+1+240^2)

lemma sarcenet_period (H L : ℕ) : 0 < sarcenetPeriod H L := by
  unfold sarcenetPeriod
  omega

lemma sarcenet_cost (Z : ℝ) : 0 < sarcenetCost Z := by
  unfold sarcenetCost
  positivity

lemma sarcenet_clock (a : ShantungLaw H L Z)
    (l : 0 < d) (e : ∀ z, P₁ z ≤ d) (s : 2^(sarcenetPeriod H L*d) ≤ R) :
    ∃ k, d ≤ k ∧ (∀ z, H*(200*d+P₁ z+1) ≤ k) ∧
      2^(200*d+(3*L+4)*k) ≤ R ∧ 2^(8*d+4*(200*d+L*k)) ≤ R := by
  have b := a.scale
  refine ⟨H*202*d,Nat.le_mul_of_pos_left _ (by positivity),?_,?_,?_⟩
  · intro z
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := e z;omega)
  · refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans s
    refine le_trans ?_ (Nat.mul_le_mul_right d (le_max_right ..))
    exact le_of_eq (by ring)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans s
  refine le_trans ?_ (Nat.mul_le_mul_right d (le_max_left ..))
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.EntranceClassEquidistribution

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

lemma sarcenet_proxy (a : ShantungLaw H L Z)
    (l : 0 < d) (u : d ≤ k) (e : ∀ z, H*(j+P₁ z+1) ≤ k)
    (b : ∀ z, P₂ z < 3^(P₁ z)) (s : 2^(j+(3*L+4)*k) ≤ R) (G : Finset ℕ) (N : ℕ) :
    (d:ℝ)^4*(∑ z ∈ G, |shantungDifference
      (kashaProxy N R j (L*k) z) (P₁ z) (P₂ z)|)^2 ≤ (20*Z)^2*(R:ℝ)^2 := by
  have g := a.cost
  have r := ottoman_bound a (l.trans_le u) (kasha_read N (L*k)) e b s G N
  have m := r.trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (d:ℝ)^2) (by gcongr))
  rw [le_div_iff₀ (by positivity),mul_comm] at m
  rw [show 4=2*2 by decide,pow_mul,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) m 2

lemma sarcenet_join (r : (d:ℝ)^4*X^2 ≤ (20*Z)^2*(R:ℝ)^2)
    (p : (d:ℝ)^4*(3^d)^2*Y ≤ (R:ℝ)^2)
    (q : (d:ℝ)^4*(3^d)^2*W ≤ 240^2*(R:ℝ)^2) :
    (d:ℝ)^4 * (3*(X^2+(3^d)^2*Y+(3^d)^2*W)) ≤ sarcenetCost Z*(R:ℝ)^2 := by
  unfold sarcenetCost
  linarith only [r,p,q]

end CollatzConjecture.Ceiling.EntranceClassEquidistribution

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- For every actual entrance z, select a residue P₂ z at its own
depth P₁ z. The cost of the worst selection is quadratic in the sample
size and inverse quartic in the available digit budget. -/
structure SarcenetLaw (A : ℕ) (Y : ℝ) : Prop where
  scale : 0 < A
  cost : 0 < Y
  estimate : ∀ (N R d : ℕ) (P₁ P₂ : ℕ → ℕ) (G : Finset ℕ),
    R ≤ N → 0 < d → 2^(A*d) ≤ R → (∀ z, P₁ z ≤ d) → (∀ z, P₂ z < 3^(P₁ z)) →
    G ⊆ ginghamRange N →
    (d:ℝ)^4*(∑ z ∈ G, shantungDifference (bengalineBox N R z) (P₁ z) (P₂ z) ^ 2)
      ≤ Y*(R:ℝ)^2

theorem sarcenet_law : ∃ A Y, SarcenetLaw A Y := by
  obtain ⟨H,L,Z,a⟩ := shantung_law
  refine ⟨sarcenetPeriod H L,sarcenetCost Z,sarcenet_period ..,sarcenet_cost _,?_⟩
  intro N R d P₁ P₂ G n l s e b v
  obtain ⟨k,u,h,r,g⟩ := sarcenet_clock a l e s
  have c := sarcenet_proxy a l u h b r G N
  obtain ⟨p,q⟩ := kasha_cost n v g
  exact (mul_le_mul_of_nonneg_left (sarcenet_compare G P₂ N R (200*d) (L*k) e)
    (by positivity)).trans (sarcenet_join c p q)

end CollatzConjecture.Ceiling.EntranceClassEquidistribution

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

def sarcenetChoices (d : ℕ) :=
  ((range (d+1)) ×ˢ (range (3^d))).filter (fun w : ℕ × ℕ => w.2 < 3^w.1)

lemma sarcenet_legal {w : ℕ × ℕ} :
    w ∈ sarcenetChoices d ↔ w.1 ≤ d ∧ w.2 < 3^w.1 := by
  simp only [sarcenetChoices,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 3) h.1)⟩,h.2⟩⟩

lemma sarcenet_nonempty (d : ℕ) : (sarcenetChoices d).Nonempty :=
  ⟨(0,0),sarcenet_legal.mpr ⟨Nat.zero_le _,by decide⟩⟩

noncomputable def sarcenetMax (N R d z : ℕ) :=
  (sarcenetChoices d).sup' (sarcenet_nonempty d)
    (fun w => |shantungDifference (bengalineBox N R z) w.1 w.2|)

lemma sarcenet_max (N R d z : ℕ) :
    ∃ p s : ℕ, p ≤ d ∧ s < 3^p ∧
      sarcenetMax N R d z = |shantungDifference (bengalineBox N R z) p s| := by
  obtain ⟨w,h,e⟩ := Finset.exists_mem_eq_sup' (sarcenet_nonempty d)
    (fun w => |shantungDifference (bengalineBox N R z) w.1 w.2|)
  exact ⟨w.1,w.2,(sarcenet_legal.mp h).1,(sarcenet_legal.mp h).2,e⟩

lemma sarcenet_le (e : p ≤ d) (b : s < 3^p) (N R z : ℕ) :
    |shantungDifference (bengalineBox N R z) p s| ≤ sarcenetMax N R d z :=
  by
    unfold sarcenetMax
    exact Finset.le_sup' (fun w : ℕ × ℕ => |shantungDifference (bengalineBox N R z) w.1 w.2|)
      ((sarcenet_legal (w:=(p,s)) (d:=d)).mpr ⟨e,b⟩)

end CollatzConjecture.Ceiling.EntranceClassEquidistribution

namespace CollatzConjecture.Ceiling.EntranceClassEquidistribution
open Finset Filter Topology InvariantDensity TaoDensity Fork Frontier FirstExitPredecessors DiagonalVisibility LinearEntranceBalance SmallEntranceSquares LinearSelectorLaw EntranceSampleMaximal LongRecordResidues AdaptiveProgressionErasure AdaptivePrefixLabels EntranceReadoutErrors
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

variable {P₁ P₂ : ℕ → ℕ}
variable {W₀ : ℕ → ℕ → Prop}

/-- The maximum is taken at each label before summation. The same
ceiling can be used with every smaller sample covered by the scale
condition. -/
theorem SarcenetLaw.worst {D : ℕ} (a : SarcenetLaw D Y)
    (n : R ≤ N) (l : 0 < d) (s : 2^(D*d) ≤ R) (v : G ⊆ ginghamRange N) :
    (d:ℝ)^4*(∑ z ∈ G, sarcenetMax N R d z ^ 2) ≤ Y*(R:ℝ)^2 := by
  choose p r h b m using sarcenet_max N R d
  simp_rw [m,sq_abs]
  exact a.estimate N R d p r G n l s h b v

theorem sarcenet_worst :
    ∃ D : ℕ, ∃ Y : ℝ, 0 < D ∧ 0 < Y ∧ ∀ N R d : ℕ, R ≤ N → 0 < d → 2^(D*d) ≤ R →
      (d:ℝ)^4*(∑ z ∈ ginghamRange N, sarcenetMax N R d z ^ 2) ≤ Y*(R:ℝ)^2 := by
  obtain ⟨D,Y,a⟩ := sarcenet_law
  exact ⟨D,Y,a.scale,a.cost,fun _ _ _ n l s => a.worst n l s (Subset.refl _)⟩

end CollatzConjecture.Ceiling.EntranceClassEquidistribution
