import Collatz.Community.Ledger.OddCountFibres
import Collatz.Community.Ledger.CumulativeSquareRoot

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
# Divergence at the weighted square-root endpoint

This formalizes the label obstruction in Anton Shakov n-221245c85d
using the project AdjSqrt and AffineCriterion results (see also
Matthew Hart n-68676185e9 Part IV). Builds on CumulativeSquareRoot
and OddCountFibres. In particular almond_event, almond_same,
almond_remainder and almond_dilation adapt the community's
AdjSqrtDilation, lean-15b24a1b4fab, retaining the level reached.
The chain uses the community step_le and cell_lower.

Let g be Boolean and invariant for the shortcut above any fixed cutoff.
Assume both colours have positive upper density. Write A_i for
the fraction of x < 2^i with g(x) different from g(x+1).

* tulip_endpoint, tulip_diverges. The sum of A_i / sqrt(i+1) diverges.
* tulip_rate. The same holds for the octave rates.
* tulip_transfer. A prefix comparison against a single orientation
  transfers divergence to the dominating sequence.
* tulip_oriented. For any affine P,Q with distinct normalizations,
  the sum of 1/(n sqrt(1+floor(log2 n))) over positive n with
  g(P(n)) true and g(Q(n)) false diverges.

At log scale k take m^20 <= k <= 4*m^20. Select h between k/4 and
k/3 to pay both the dilation and the nesting error. The rotation and
terminal prices in OddCountFibres have total coefficient O(m^10).
By averaging in h the cost is O(k^(-1/40)+sum_{i<k+5} A_i / sqrt(k)).
For the next log scale j with 16*j <= 15*k, the difference U(k)-U(j)
pays the second term for

  U(k) = 128 sum_{i<k+5} A_i / sqrt(i+1)
          -32 sum_{i<k+5} A_i / sqrt(k).

Subtract a multiple of k^(-1/40) for the first term. If the series
were bounded this gives a bounded-above primitive. Choose a fixed
positive j near its supremum and stop below a fixed scale at least
2*j. Pay the last step against that chosen j. Contradict cell_lower
using the interior density obtained in chive_density.

No pointwise lower bound or saving on permanent separation is asserted.
-/

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma almond_group {V : Finset ℕ} (a : OliveBound h ℓ P Y)
    (q : 0 < c) (u : ∀ x ∈ S, P x)
    (v : ∀ x ∈ S, c*(3^ℓ*x/4^h)+e ∈ V) :
    (S.card:ℝ) ≤ ((↑(4^h/3^ℓ+2 : ℕ)):ℝ) * V.card * Y := by
  let f (x : ℕ) := c*(3^ℓ*x/4^h)+e
  let w : ℝ := ((↑(4^h/3^ℓ+2 : ℕ)):ℝ)
  have s (y : ℕ) (_ : y ∈ V) :
      ∑ _x ∈ S.filter (fun x => f x=y), (1:ℝ) ≤ w*Y := by
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine a ((y-e)/c) _ (fun x hx => u _ (mem_filter.mp hx).1) ?_
    intro x hx
    rw [← (mem_filter.mp hx).2]
    unfold f
    rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ q]
  have d := sum_le_sum s
  rw [sum_fiberwise_of_maps_to (g:=f) v,sum_const,nsmul_eq_mul,mul_one,
    sum_const,nsmul_eq_mul] at d
  exact d.trans_eq (by unfold w; ring)

lemma almond_cost {Z : ℕ} (d : (D+1)*4^h ≤ Z) (q : 3^ℓ ≤ 4^h) :
    ((↑(4^h/3^ℓ+2 : ℕ)):ℝ)*(adjCount χ 0 (2^chiveLog h ℓ Z):ℝ) ≤
      24*chiveAdj χ (chiveLog h ℓ Z)*Z := by
  have hm := Nat.mul_le_mul_left (4^h / 3^ℓ + 2) (chive_room d ℓ).2
  have ht := chive_fib (Z:=Z) q
  have hn : (4^h / 3^ℓ + 2) * 2^chiveLog h ℓ Z ≤ 24*Z := by
    rw [mul_left_comm _ 8] at hm
    omega
  have u := Nat.cast_le (α:=ℝ) |>.mpr hn
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] at u
  have t := mul_le_mul_of_nonneg_right u (chive_pos χ (chiveLog h ℓ Z))
  rw [mul_right_comm _ (Z:ℝ)] at t
  refine le_trans (le_of_eq ?_) t
  unfold chiveAdj
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Weighted adaptation of chive_event and the community event_le. -/
theorem almond_event {Z : ℕ} (a : OliveBound h ℓ P Y) (p : 0 ≤ Y) (c e : ℕ)
    (u : 1 ≤ c) (v : c ≤ 3) (r : e ≤ m) (q : 3^ℓ ≤ 4^h) (d : (m+1)*4^h ≤ Z) :
    (((range Z).filter (fun x => P x ∧ adj χ (c*(3^ℓ*x/4^h)+e))).card:ℝ) ≤
      24*chiveAdj χ (chiveLog h ℓ Z)*Z*Y := by
  let V := (Ico 0 (2^chiveLog h ℓ Z)).filter (fun y => χ y ≠ χ (y+1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (almond_cost d q) p)
  refine almond_group (V:=V) (e:=e) a u (fun x b => (mem_filter.mp b).2.1) ?_
  intro x b
  simp only [mem_filter,mem_range] at b
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,?_⟩,b.2.2⟩
  have g : 3^ℓ*x/4^h ≤ 3^ℓ*Z/4^h :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ b.1.le)
  have f := Nat.mul_le_mul v g
  have s := chive_point d ℓ
  have y := (chive_room d ℓ).1
  change c * (3^ℓ * x / 4^h) ≤ 3 * chivePoint h ℓ Z at f
  omega

noncomputable def almondPay (g : ℕ → Bool) (Z m h ℓ : ℕ) :=
  ginkgoWt m (ginkgoRad ℓ h) * chiveAdj g (chiveLog h ℓ Z)

noncomputable def almondBand (g : ℕ → Bool) (Z m h : ℕ) :=
  ∑ ℓ ∈ Icc (h-m^11) (h+m^11), almondPay g Z m h ℓ

lemma almond_rate (g : ℕ → Bool) (Z m h ℓ : ℕ) : 0 ≤ almondPay g Z m h ℓ :=
  mul_nonneg (ginkgo_pos ..) (chive_pos ..)

lemma almond_pos (g : ℕ → Bool) (Z m h : ℕ) : 0 ≤ almondBand g Z m h :=
  sum_nonneg fun _ _ => almond_rate ..

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def almondPiece (g : ℕ → Bool) (Z h ℓ c e : ℕ) (P : ℕ → Prop) :=
  (range Z).filter (fun x => P x ∧ adj g (c*(3^ℓ*x/4^h)+e))

noncomputable def almondTurn (g : ℕ → Bool) (Z m h l ℓ : ℕ) :=
  let f (c e : ℕ) := almondPiece g Z h ℓ c e (OliveTurn m h l ℓ)
  f 2 0 ∪ f 3 0 ∪ f 3 1

noncomputable def almondEnd (g : ℕ → Bool) (Z m h l ℓ : ℕ) :=
  (range (m+1)).biUnion fun e => almondPiece g Z h ℓ 1 e (OliveEnd m h l ℓ)

lemma almond_pair (A B : Finset ℕ) :
    ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by exact_mod_cast card_union_le A B

lemma almond_turn {Z : ℕ} (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11)
    (q : 3^ℓ ≤ 4^h) (v : (m+1)*4^h ≤ Z) :
    ((almondTurn χ Z m h l ℓ).card:ℝ) ≤ 9504*Z*almondPay χ Z m h ℓ := by
  have a := olive_turn u d
  have b : 0 ≤ 132*ginkgoWt m (ginkgoRad ℓ h) :=
    mul_nonneg (by norm_num) (ginkgo_pos ..)
  have f := almond_event (χ:=χ) a b 2 0 (by decide) (by decide) (Nat.zero_le _) q v
  have g := almond_event (χ:=χ) a b 3 0 (by decide) (by decide) (Nat.zero_le _) q v
  have j := almond_event (χ:=χ) a b 3 1 (by decide) (by decide)
    ((by decide : 1 ≤ 5).trans u.1) q v
  unfold almondTurn
  refine (almond_pair _ _).trans ((add_le_add ((almond_pair _ _).trans
    (add_le_add f g)) j).trans_eq ?_)
  unfold almondPay
  ring

lemma almond_end {Z : ℕ} (u : GinkgoSetup m h l) (d : ginkgoRad ℓ h ≤ m^11)
    (q : 3^ℓ ≤ 4^h) (v : (m+1)*4^h ≤ Z) :
    ((almondEnd χ Z m h l ℓ).card:ℝ) ≤ 1920*Z*almondPay χ Z m h ℓ := by
  have a := olive_end u d
  have b (e : ℕ) (k : e ∈ range (m+1)) :=
    almond_event (χ:=χ) a (by positivity) 1 e (by decide) (by decide)
      (Nat.le_of_lt_succ (mem_range.mp k)) q v
  unfold almondEnd
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum b).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have z := ginkgo_terminal_cost ((by decide : 0 < 5).trans_le u.1) d
  have c := mul_le_mul_of_nonneg_left z
    (mul_nonneg (chive_pos χ (chiveLog h ℓ Z)) (Nat.cast_nonneg Z))
  unfold almondPay
  linarith only [c]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def almondUnion (g : ℕ → Bool) (Z m h l : ℕ) :=
  (Icc (h-m^11) (h+m^11)).biUnion fun ℓ =>
    almondTurn g Z m h l ℓ ∪ almondEnd g Z m h l ℓ

lemma almond_union {Z : ℕ} (u : GinkgoSetup m h l)
    (q : 3^(h+m^11) ≤ 4^h) (v : (m+1)*4^h ≤ Z) :
    ((almondUnion χ Z m h l).card:ℝ) ≤ 11424*Z*almondBand χ Z m h := by
  unfold almondUnion almondBand
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum ?_
  intro ℓ d
  rw [mem_Icc] at d
  have b : ginkgoRad ℓ h ≤ m^11 := by unfold ginkgoRad; omega
  have c := (Nat.pow_le_pow_right (by decide : 0 < 3) d.2).trans q
  exact (almond_pair _ _).trans ((add_le_add (almond_turn u b c v)
    (almond_end u b c v)).trans_eq (by ring))

lemma almond_bad {Z : ℕ} (u : x < Z) (a : OliveGood m h l x)
    (b : x ∉ almondUnion χ Z m h l)
    (d : ginkgoRad ℓ h ≤ ginkgoRad (shortcutOddCount (2*h) x) h) :
    ¬Bad3 χ (3^ℓ*x/4^h) := by
  intro t
  apply b
  have e := d.trans a.2
  unfold ginkgoRad at e
  refine mem_biUnion.mpr ⟨ℓ,mem_Icc.mpr (by omega),mem_union.mpr (Or.inl ?_)⟩
  have c : OliveTurn m h l ℓ x := ⟨a,d⟩
  simp only [almondTurn,almondPiece,mem_union,mem_filter,mem_range,u,c,
    true_and,add_zero]
  exact or_assoc.mpr t

lemma almond_last {Z : ℕ} (u : x < Z) (a : OliveGood m h l x)
    (b : x ∉ almondUnion χ Z m h l) (d : shortcutOddCount (2*h) x = ℓ)
    (v : e ≤ m) : ¬adj χ (3^ℓ*x/4^h+e) := by
  intro t
  apply b
  have g := a.2
  rw [d,ginkgoRad] at g
  refine mem_biUnion.mpr ⟨ℓ,mem_Icc.mpr (by omega),mem_union.mpr (Or.inr ?_)⟩
  exact mem_biUnion.mpr ⟨e,mem_range.mpr (by omega),mem_filter.mpr
    ⟨mem_range.mpr u,⟨a,d⟩,by simpa only [one_mul] using t⟩⟩

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Adapts bad_cases in AdjSqrtDilation, retaining the level reached
by the actual path. -/
theorem almond_same {Z D₀ : ℕ} (hg : FinDefect χ D₀) (hx : D₀ ≤ x/4^h)
    (u : x < Z) (a : OliveGood m h l x)
    (v : AdjSqrtRemainder.R (2*h) (x%4^h) ≤ (m:ℝ)) (b : x ∉ almondUnion χ Z m h l) :
    χ x = χ (3^h*x/4^h) := by
  have hv : AdjSqrtRemainder.rem (2*h) (x%4^h)/4^h ≤ m := by
    apply Nat.div_le_of_le_mul
    have t : (AdjSqrtRemainder.rem (2*h) (x%4^h):ℝ) ≤ m*2^(2*h) := by
      unfold AdjSqrtRemainder.R at v
      rwa [div_le_iff₀ (by positivity)] at v
    rw [show (2:ℝ)^(2*h)=((4^h:ℕ):ℝ) by rw [← two_pow_two_mul]; push_cast; ring] at t
    have d : AdjSqrtRemainder.rem (2*h) (x%4^h) ≤ m*4^h := by exact_mod_cast t
    linarith
  obtain ⟨y,g,s,t⟩ := label_top hg h x hx
  let J := shortcutOddCount (2*h) x
  have e : FairLowBits.oddCount (2*h) (x%4^h) = J := by
    rw [ginkgo_equal,← two_pow_two_mul,shortcutOddCount_mod_pow]
  rw [e] at s t
  have r : χ y = χ (3^J*x/4^h) := by
    by_contra hn
    obtain ⟨j,hj,hb⟩ := exists_adj_change χ (3^J*x/4^h) (y-3^J*x/4^h)
      (by rw [Nat.add_sub_cancel' s]; exact fun f => hn f.symm)
    exact almond_last (ℓ:=J) u a b rfl (by omega : j ≤ m) hb
  have k : D₀ ≤ 2*(x/4^h) := by omega
  rw [g,r]
  rcases le_total J h with p|p
  · refine label_chain hg h x J k h p (fun ℓ w => almond_bad u a b ?_)
    rw [mem_Ico] at w
    change ginkgoRad ℓ h ≤ ginkgoRad J h
    unfold ginkgoRad
    omega
  · symm
    refine label_chain hg h x h k J p (fun ℓ w => almond_bad u a b ?_)
    rw [mem_Ico] at w
    change ginkgoRad ℓ h ≤ ginkgoRad J h
    unfold ginkgoRad
    omega

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The project remainder estimate, as used in chive_dilation. -/
lemma almond_remainder {Z : ℕ} (hZ4 : 4^h ≤ Z) (hD : 0 < D) :
    (((range Z).filter (fun x => (D:ℝ) < AdjSqrtRemainder.R (2*h) (x%4^h))).card:ℝ) ≤
    Z * (40 / Real.sqrt D) := by
  let U2 := (range Z).filter (fun x => (D:ℝ) < AdjSqrtRemainder.R (2*h) (x%4^h))
  have hpos : 0 < 4^h := by positivity
  have hres : ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h ≤ 2 * Z := by
    have : (Z / 4 ^ h + 1) * 4 ^ h ≤ 2 * Z := by
      have := Nat.div_mul_le_self Z (4 ^ h)
      nlinarith
    exact_mod_cast this
  have h4 := two_pow_two_mul h
  have h4r : (2 : ℝ) ^ (2 * h) = 4 ^ h := by rw [pow_mul]; norm_num
  have b2 : (U2.card : ℝ) ≤ Z * (40 / Real.sqrt D) := by
    have hc := card_filter_mod_le (4 ^ h) Z hpos (fun r => (D : ℝ) < AdjSqrtRemainder.R (2 * h) r)
    have mk := card_rem_gt_le (2 * h) (D := (D : ℝ)) (by exact_mod_cast hD)
    rw [h4, h4r] at mk
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    calc (U2.card : ℝ) ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) *
          ((range (4 ^ h)).filter (fun r => (D : ℝ) < AdjSqrtRemainder.R (2 * h) r)).card := by
          exact_mod_cast hc
      _ ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (20 * (4 : ℝ) ^ h / Real.sqrt D) :=
          mul_le_mul_of_nonneg_left mk (by positivity)
      _ = 20 * (((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h) / Real.sqrt D := by ring
      _ ≤ 20 * (2 * Z) / Real.sqrt D := by gcongr
      _ = Z * (40 / Real.sqrt D) := by ring
  exact b2

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Against all rotations, the full remainder and all exceptional
words are paid for only once on the original rows. -/
theorem almond_dilation {Z D₀ : ℕ} (hg : FinDefect χ D₀)
    (u : GinkgoSetup m h l) (a : h ≤ 4*m^20) (b : 4^11*Nat.factorial 11 ≤ m)
    (q : 3^(h+m^11) ≤ 4^h) (v : (m+1)*4^h ≤ Z) :
    (Dis χ h Z:ℝ) ≤ (D₀+1)*4^h + Z * (80 / Real.sqrt m + 11424*almondBand χ Z m h) := by
  let V := (D₀+1)*4^h
  let A := (range Z).filter (fun x => ¬OliveGood m h l x)
  let B := (range Z).filter (fun x => (m:ℝ) < AdjSqrtRemainder.R (2*h) (x%4^h))
  let C := almondUnion χ Z m h l
  have t : (range Z).filter (fun x => χ x ≠ χ (3^h*x/4^h)) ⊆ range V ∪ A ∪ B ∪ C := by
    intro x hx
    obtain ⟨d,y⟩ := mem_filter.mp hx
    by_contra hn
    simp only [mem_union,not_or,A,B,mem_filter,d,true_and,not_not,mem_range,not_lt] at hn
    have e : D₀ ≤ x/4^h := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hn.1.1.1
    exact y (almond_same hg e (mem_range.mp d) hn.1.1.2 hn.1.2 hn.2)
  have f : (Dis χ h Z:ℝ) ≤ (V:ℝ) + A.card + B.card + C.card := by
    have w := (card_le_card t).trans ((card_union_le ..).trans
      (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right
        (card_union_le ..) _)) _))
    rw [card_range] at w
    exact_mod_cast w
  have p := ((by decide : 0 < 5).trans_le u.1)
  have c : 4^h ≤ Z := (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans v
  have g : (A.card:ℝ) ≤ 40*Z/(m:ℝ) := olive_bad p c a b u.2.1
  have j : (B.card:ℝ) ≤ Z*(40/Real.sqrt m) := almond_remainder c p
  have k : (C.card:ℝ) ≤ 11424*Z*almondBand χ Z m h := almond_union u q v
  have hs : Real.sqrt (m:ℝ) ≤ m := by
    apply Real.sqrt_le_iff.mpr
    have d : 1 ≤ (m:ℝ) := by exact_mod_cast p
    exact ⟨by positivity,by nlinarith⟩
  have w : (A.card:ℝ) ≤ Z*(40/Real.sqrt m) :=
    g.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans_eq (by ring))
  have vv : (V:ℝ) = (D₀+1)*4^h := by unfold V; push_cast; ring
  rw [show (80:ℝ)/Real.sqrt m = 2*(40/Real.sqrt m) by ring]
  linarith only [f,w,j,k,vv]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma almond_difference {x : ℝ} (p : 1 ≤ x) :
    1/x^2 ≤ 2*(1/x-1/(x+1)) := by
  have t : 0 < x := by linarith
  field_simp
  linarith

lemma almond_half (p : 0 < m) (t : ℕ) :
    ∑ r ∈ range t, ginkgoWt m r ≤ 2*(m:ℝ)^10 := by
  let f (r : ℕ) := 2*(m:ℝ)^20/((m:ℝ)^10+r)
  have a (r : ℕ) (_ : r ∈ range t) : ginkgoWt m r ≤ f r-f (r+1) := by
    have d : 1 ≤ (m:ℝ)^10 := one_le_pow₀ (by exact_mod_cast p)
    have g := mul_le_mul_of_nonneg_left
      (almond_difference (d.trans (le_add_of_nonneg_right (Nat.cast_nonneg r))))
      (by positivity : 0 ≤ (m:ℝ)^20)
    unfold f ginkgoWt
    push_cast
    rw [← add_assoc]
    exact le_trans (le_of_eq (by ring)) (g.trans_eq (by ring))
  refine (sum_le_sum a).trans ?_
  rw [sum_range_sub']
  refine (sub_le_self _ (show 0 ≤ f t by unfold f; positivity)).trans_eq ?_
  unfold f
  rw [Nat.cast_zero,add_zero]
  field_simp

lemma almond_sum (p : 0 < m) (T : ℕ) :
    (∑ j ∈ range (2*T+1), ginkgoWt m (ginkgoRad j T)) ≤ 4*(m:ℝ)^10 := by
  let f (r : ℕ) := ginkgoWt m (r+1)
  have e : (∑ j ∈ range T, ginkgoWt m (ginkgoRad j T)) = ∑ j ∈ range T, f j := by
    rw [← sum_range_reflect f T]
    refine sum_congr rfl fun j b => ?_
    have a := mem_range.mp b
    unfold f
    rw [show ginkgoRad j T=T-1-j+1 by unfold ginkgoRad; omega]
  have d : (∑ j ∈ range (T+1), ginkgoWt m (ginkgoRad (T+j) T)) =
      ∑ j ∈ range (T+1), ginkgoWt m j := by
    refine sum_congr rfl fun j _ => ?_
    rw [show ginkgoRad (T+j) T=j by unfold ginkgoRad; omega]
  have q : ∑ j ∈ range T, f j ≤ 2*(m:ℝ)^10 := by
    have h := almond_half p (T+1)
    rw [sum_range_succ'] at h
    exact (le_add_of_nonneg_right (ginkgo_pos ..)).trans h
  rw [show 2*T+1 = T+(T+1) by omega,sum_range_add,e,d]
  linarith only [q,almond_half p (T+1)]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma almond_slide (g : ℕ → Bool) (Z h m : ℕ) (u : m^11 ≤ h) :
    almondBand g Z m h = ∑ j ∈ range (2*m^11+1),
      ginkgoWt m (ginkgoRad j (m^11)) * chiveAdj g (chiveLog h (h-m^11+j) Z) := by
  have e : Icc (h-m^11) (h+m^11) = Ico (h-m^11) (h+m^11+1) := by
    ext x; simp only [mem_Icc,mem_Ico]; omega
  unfold almondBand almondPay
  rw [e,sum_Ico_eq_sum_range,show h+m^11+1-(h-m^11)=2*m^11+1 by omega]
  exact sum_congr rfl fun j _ => by
    rw [show ginkgoRad (h-m^11+j) h = ginkgoRad j (m^11) by unfold ginkgoRad; omega]

lemma almond_average {Z : ℕ} (g : ℕ → Bool) (a : 2^k ≤ Z) (b : Z < 2^(k+2))
    (p : 0 < m) (v : 20*m^11 ≤ k) :
    ∑ i ∈ range (k/36), almondBand g Z m (chiveTry k i) ≤
      4*(m:ℝ)^10 * ∑ n ∈ range (k+5), chiveAdj g n := by
  calc _ = ∑ i ∈ range (k/36), ∑ j ∈ range (2*m^11+1),
        ginkgoWt m (ginkgoRad j (m^11)) *
          chiveAdj g (chiveLog (chiveTry k i) (chiveTry k i-m^11+j) Z) :=
          sum_congr rfl fun i e => almond_slide _ _ _ _ (by have := chive_try e;omega)
    _ ≤ ∑ j ∈ range (2*m^11+1), ginkgoWt m (ginkgoRad j (m^11)) *
          ∑ n ∈ range (k+5), chiveAdj g n := by
          rw [sum_comm]
          refine sum_le_sum fun j e => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (chive_stripe g a b v e) (ginkgo_pos ..)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (almond_sum p _)
        (sum_nonneg fun _ _ => chive_pos ..)

theorem almond_choose {Z : ℕ} (g : ℕ → Bool) (a : 2^k ≤ Z) (b : Z < 2^(k+2))
    (p : 0 < m) (v : 20*m^11 ≤ k) (s : 72 ≤ k) :
    ∃ h : ℕ, k/4 ≤ h ∧ 3*h ≤ k ∧
      (k:ℝ) * almondBand g Z m h ≤
        288*(m:ℝ)^10 * ∑ n ∈ range (k+5), chiveAdj g n := by
  let f := fun i => almondBand g Z m (chiveTry k i)
  have t := almond_average g a b p v
  obtain ⟨i,u,l⟩ := exists_min_image (range (k/36)) f (nonempty_range_iff.mpr (by omega))
  have w : (k:ℝ) ≤ 72 * ((k/36:ℕ):ℝ) := by exact_mod_cast (show k ≤ 72 * (k/36) by omega)
  refine ⟨chiveTry k i,(chive_try u).1,(chive_try u).2,?_⟩
  have c := sum_le_sum (s:=range (k/36)) (fun j e => l j e)
  rw [sum_const,card_range,nsmul_eq_mul] at c
  have d := mul_le_mul_of_nonneg_right w (almond_pos g Z m (chiveTry k i))
  change ((k/36:ℕ):ℝ) * almondBand g Z m (chiveTry k i) ≤ _ at c
  linarith only [c.trans t,d]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma almond_twenty {m : ℕ} (a : 20 ≤ m) : (m+1)^20 ≤ 4*m^20 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (20:ℕ)^20)
  calc
    _ = (20*(m+1))^20 := by rw [mul_pow]
    _ ≤ (21*m)^20 := Nat.pow_le_pow_left (by omega) _
    _ = 21^20*m^20 := mul_pow ..
    _ ≤ (20^20*4)*m^20 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := Nat.mul_assoc ..

lemma almond_scale (q : 20 ≤ L) (a : L^20 ≤ k) :
    ∃ m : ℕ, L ≤ m ∧ m^20 ≤ k ∧ k ≤ 4*m^20 := by
  let S := (range (k+1)).filter (fun x => x^20 ≤ k)
  have f (i : ℕ) (u : i^20 ≤ k) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow
      (by decide : 20 ≠ 0) i).trans u)),u⟩
  have b : S.Nonempty := ⟨L,f L a⟩
  let m := S.max' b
  have t : L ≤ m := le_max' S L (f L a)
  have v : k < (m+1)^20 := lt_of_not_ge (fun e => Nat.not_succ_le_self m (le_max' S _ (f _ e)))
  exact ⟨m,t,(mem_filter.mp (max'_mem S b)).2,v.le.trans (almond_twenty (q.trans t))⟩

lemma almond_ratios (p : 20 ≤ m) (a : m^20 ≤ k) :
    20*m^11 ≤ k ∧ 5*m ≤ k ∧ 200 ≤ k ∧ 16*(m^13+1) ≤ k := by
  have t : 32*m^13 ≤ m^20 := by
    have d : 32 ≤ m^7 := (by decide : 32 ≤ 20^7).trans (Nat.pow_le_pow_left p _)
    exact (Nat.mul_le_mul_right _ d).trans_eq (by rw [← pow_add])
  have e : m ≤ m^11 := Nat.le_self_pow (by decide) _
  have f : m^11 ≤ m^13 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def almondScale (g : ℕ → Bool) (k : ℕ) :=
  (∑ i ∈ range (k+5), chiveAdj g i) / Real.sqrt k

lemma almond_scale_pos (g : ℕ → Bool) (k : ℕ) : 0 ≤ almondScale g k :=
  div_nonneg (sum_nonneg fun _ _ => chive_pos ..) (Real.sqrt_nonneg _)

lemma almond_root (f : m^20 ≤ k) :
    (m:ℝ)^10 ≤ Real.sqrt k := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [← pow_mul]
  exact_mod_cast f

lemma almond_price {Z : ℕ} (p : 0 < k) (f : m^20 ≤ k)
    (w : (k:ℝ)*almondBand χ Z m h ≤
      288*(m:ℝ)^10*∑ i ∈ range (k+5), chiveAdj χ i) :
    almondBand χ Z m h ≤ 288*almondScale χ k := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast p)
  let s := ∑ i ∈ range (k+5), chiveAdj χ i
  have t : 0 ≤ s := sum_nonneg fun _ _ => chive_pos ..
  have r : 0 < Real.sqrt k := by positivity
  refine w.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (almond_root f) (by norm_num : (0:ℝ) ≤ 288)) t).trans_eq ?_)
  change 288*Real.sqrt k*s = (k:ℝ)*(288*(s/Real.sqrt k))
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma almond_center {Z : ℕ} (p : 0 < m) : chiveAdj χ (chiveLog h h Z) ≤ almondBand χ Z m h := by
  have a : h ∈ Icc (h-m^11) (h+m^11) := mem_Icc.mpr ⟨Nat.sub_le ..,Nat.le_add_right ..⟩
  have d : ginkgoWt m (ginkgoRad h h) = 1 := by
    simp only [ginkgoRad,Nat.sub_self,ginkgoWt,Nat.cast_zero,add_zero,← pow_mul]
    exact div_self (by positivity)
  have f := single_le_sum (f:=almondPay χ Z m h) (fun _ _ => almond_rate ..) a
  rw [almondPay,d,one_mul] at f
  exact f

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma almond_decay (p : 0 < m) (q : 0 < k) (t : k ≤ 4*m^20) :
    1 / Real.sqrt m ≤ 2*(k:ℝ)^(-(1/40:ℝ)) := by
  have v : (k:ℝ)^(1/40:ℝ) ≤ 2*Real.sqrt m := by
    apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    rw [show (1/40:ℝ)*(↑(40:ℕ):ℝ)=1 by norm_num,Real.rpow_one,mul_pow]
    rw [show (Real.sqrt m)^40 = (m:ℝ)^20 by
      rw [show 40=2*20 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
    exact (show (k:ℝ) ≤ 4*m^20 by exact_mod_cast t).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact v

lemma almond_first {Z : ℕ} (p : 0 < m) (d : (m+1)*4^h ≤ Z) (D₀ : ℕ) :
    ((D₀:ℝ)+1)*4^h ≤ ((D₀:ℝ)+1)*(1/Real.sqrt m)*Z := by
  have c : Real.sqrt m ≤ m := by
    have e : (1:ℝ) ≤ m := by exact_mod_cast p
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have u : Real.sqrt m*4^h ≤ Z := (mul_le_mul_of_nonneg_right c
    (by positivity : 0 ≤ (4:ℝ)^h)).trans (by exact_mod_cast
      ((Nat.mul_le_mul_right (4^h) (Nat.le_succ m)).trans d))
  have g : (4:ℝ)^h ≤ 1/Real.sqrt m*Z := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact u
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g (by positivity)

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def almondDue (g : ℕ → Bool) (D₀ k : ℕ) :=
  (2*((D₀:ℝ)+81))*(k:ℝ)^(-(1/40:ℝ))+(11424*288)*almondScale g k

lemma almond_due (g : ℕ → Bool) (D₀ k : ℕ) : 0 ≤ almondDue g D₀ k := by
  have t := almond_scale_pos g k
  unfold almondDue
  positivity

theorem almond_select {Z D₀ : ℕ} (hg : FinDefect χ D₀) (a : 2^k ≤ Z) (b : Z < 2^(k+2))
    (p : 20 ≤ m) (t : m^20 ≤ k) (v : k ≤ 4*m^20)
    (w : 4^11*Nat.factorial 11 ≤ m) (g : GinkgoLaw m) :
    ∃ h : ℕ, k/4 ≤ h ∧ 3*h ≤ k ∧
      (Dis χ h Z:ℝ) ≤ almondDue χ D₀ k * Z ∧
      chiveAdj χ (chiveLog h h Z) ≤ 288*almondScale χ k := by
  obtain ⟨i,j,r,c⟩ := almond_ratios p t
  have m₀ : 0 < m := by omega
  obtain ⟨h,z,q,hb⟩ := almond_choose χ a b m₀ i (by omega)
  let l := h-m^13
  have u : GinkgoSetup m h l := by
    refine ⟨by omega,?_,?_,?_,g⟩ <;> unfold l <;> omega
  have e := almond_price (by omega : 0 < k) t hb
  refine ⟨h,z,q,?_,(almond_center m₀).trans e⟩
  have f := chive_cover a z q j
  have d := almond_dilation hg u (by omega) w (three_pow_le_four_pow (by omega)) f
  have s := almond_first m₀ f D₀
  have y := almond_decay m₀ (by omega : 0 < k) v
  have y₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left y (show 0 ≤ (D₀:ℝ)+81 by positivity)) (Nat.cast_nonneg Z)
  rw [show (80:ℝ)/Real.sqrt m=80*(1/Real.sqrt m) by ring] at d
  unfold almondDue
  linarith only [s,d,y₁,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg Z)]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def almondCost (D₀ : ℕ) := 12*((D₀:ℝ)+81)
noncomputable def almondFactor : ℝ := 6*11424*288+48*288

/-- Each step costs a summable power of the changing log scale
plus a constant times the cumulative adjacent mass divided by its
square root. The additive power is independent of the rates. -/
theorem almond_step {D₀ : ℕ} (hg : FinDefect χ D₀) :
    ∀ᶠ k : ℕ in atTop, ∀ H X : ℕ, Nat.log 2 (Q H X) = k →
    ∃ h : ℕ, 16*Nat.log 2 (Q (H+h) X) ≤ 15*k ∧
      (Dis χ (H+h) X : ℝ) ≤ Dis χ H X +
        (almondCost D₀*(k:ℝ)^(-(1/40:ℝ))+almondFactor*almondScale χ k)*X := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (ginkgo_law.and
    ((eventually_ge_atTop (4^11*Nat.factorial 11)).and (eventually_ge_atTop 20)))
  have l := (hL L le_rfl).2.2
  filter_upwards [eventually_ge_atTop (L^20),eventually_ge_atTop 200] with k v p
  intro H X e
  obtain ⟨m,j,d,r⟩ := almond_scale l v
  obtain ⟨g,w,y⟩ := hL m j
  have t : Q H X ≠ 0 := by intro z;rw [z,Nat.log_zero_right] at e;omega
  have a : 2^k ≤ Q H X := by rw [← e];exact Nat.pow_log_le_self _ t
  have b : Q H X + 1 < 2^(k+2) := by
    have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q H X)
    rw [e] at d
    exact (Nat.succ_le_of_lt d).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show k+1 < k+2 by omega))
  obtain ⟨h,h₁,h₂,u,f⟩ := almond_select hg (a.trans (Nat.le_succ _)) b y d r w g
  refine ⟨h,by rw [← e];exact chive_shrink H X (by omega) (by omega),?_⟩
  have c : 4^h ≤ Q H X := by
    rw [← two_pow_two_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*h ≤ k)).trans a
  obtain ⟨o,z⟩ := chive_nest H X h c
  have v1 := chive_toll (H:=H) (d:=2) (X:=X) (almond_due ..) u (by omega)
  have v2 := chive_toll (mul_nonneg (by norm_num) (almond_scale_pos ..)) (chive_count o f) z
  have y₁ := Nat.cast_le (α:=ℝ) |>.mpr (step_le χ H h X)
  rw [Nat.cast_add,Nat.cast_add] at y₁
  rw [Nat.cast_ofNat] at v1 v2
  unfold almondDue at v1
  unfold almondFactor almondCost
  linarith only [y₁,v1,v2]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def tulipWeight (f : ℕ → ℝ) (i : ℕ) :=
  f i / Real.sqrt ((i:ℝ)+1)

noncomputable def tulipSum (g : ℕ → Bool) (n : ℕ) :=
  ∑ i ∈ range n, tulipWeight (chiveAdj g) i

noncomputable def tulipU (g : ℕ → Bool) (k : ℕ) :=
  128*tulipSum g (k+5)-32*almondScale g k

lemma tulip_root (v : 16*j ≤ 15*k) :
    33*Real.sqrt j ≤ 32*Real.sqrt k := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have t : 16*(j:ℝ) ≤ 15*k := by exact_mod_cast v
  linarith only [t,Nat.cast_nonneg k (α:=ℝ)]

lemma tulip_price_old (q : 0 < j) (v : 16*j ≤ 15*k) :
    33*((∑ i ∈ range (j+5), chiveAdj χ i)/Real.sqrt k) ≤ 32*almondScale χ j := by
  have t : 0 < k := by omega
  unfold almondScale
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm,mul_right_comm (32:ℝ)]
  exact mul_le_mul_of_nonneg_right (tulip_root v) (sum_nonneg fun _ _ => chive_pos ..)

lemma tulip_price_new (p : 5 ≤ k) (v : i < k+5) :
    33*(chiveAdj χ i / Real.sqrt k) ≤ 128*tulipWeight (chiveAdj χ) i := by
  have h : 0 < k := by omega
  have b : Real.sqrt ((i:ℝ)+1) ≤ 2*Real.sqrt k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast (show i+1 ≤ 2^2*k by omega)
  rw [tulipWeight,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,mul_right_comm (128:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [b,Real.sqrt_nonneg (k:ℝ)]) (chive_pos ..)

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The change of denominator pays for terms that were already
included at the smaller scale. The full sum pays for the new terms. -/
theorem tulip_gain (g : ℕ → Bool) (p : 5 ≤ k) (q : 0 < j) (v : 16*j ≤ 15*k) :
    almondScale g k ≤ tulipU g k-tulipU g j := by
  have a := tulip_price_old (χ:=g) q v
  have b := sum_le_sum (s:=Ico (j+5) (k+5)) fun i u =>
    tulip_price_new (χ:=g) p (mem_Ico.mp u).2
  rw [← mul_sum,← mul_sum,← sum_div] at b
  have t : j+5 ≤ k+5 := by omega
  have c := sum_range_add_sum_Ico (chiveAdj g) t
  have d := sum_range_add_sum_Ico (tulipWeight (chiveAdj g)) t
  unfold tulipU tulipSum
  rw [← d]
  have e : almondScale g k =
      (∑ i ∈ range (j+5), chiveAdj g i)/Real.sqrt k +
        (∑ i ∈ Ico (j+5) (k+5), chiveAdj g i)/Real.sqrt k := by
    rw [almondScale,← c,add_div]
  rw [e]
  linarith only [a,b]

noncomputable def tulipRho := (16/15:ℝ)^(1/40:ℝ)
lemma tulip_rho : 1 < tulipRho := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma tulip_geometric (q : 0 < j) (v : 16*j ≤ 15*k) :
    tulipRho*(k:ℝ)^(-(1/40:ℝ)) ≤ (j:ℝ)^(-(1/40:ℝ)) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast q
  have w : (16/15:ℝ)*j ≤ k := by
    have d : 16*(j:ℝ) ≤ 15*k := by exact_mod_cast v
    linarith only [d]
  have e := rpow_neg_anti (by norm_num : (0:ℝ) ≤ 1/40) (by positivity) w
  rw [Real.mul_rpow (by norm_num) p.le] at e
  have r : 0 ≤ tulipRho := zero_le_one.trans tulip_rho.le
  refine (mul_le_mul_of_nonneg_left e r).trans_eq ?_
  unfold tulipRho
  rw [← mul_assoc,← Real.rpow_add (by norm_num),add_neg_cancel,Real.rpow_zero,one_mul]

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def tulipCost (D₀ : ℕ) := almondCost D₀/(tulipRho-1)

lemma tulip_cost (D₀ : ℕ) : 0 ≤ tulipCost D₀ := by
  have v : 0 < tulipRho-1 := sub_pos.mpr tulip_rho
  unfold tulipCost almondCost
  positivity

lemma tulip_factor : 0 ≤ almondFactor := by unfold almondFactor; norm_num

noncomputable def tulipP (g : ℕ → Bool) (D₀ k : ℕ) :=
  almondFactor*tulipU g k-tulipCost D₀*(k:ℝ)^(-(1/40:ℝ))

theorem tulip_raise (g : ℕ → Bool) (D₀ : ℕ) (p : 5 ≤ k) (q : 0 < j) (v : 16*j ≤ 15*k) :
    almondCost D₀*(k:ℝ)^(-(1/40:ℝ))+almondFactor*almondScale g k ≤
      tulipP g D₀ k-tulipP g D₀ j := by
  have t := mul_le_mul_of_nonneg_left (tulip_gain g p q v) tulip_factor
  have w := mul_le_mul_of_nonneg_left (tulip_geometric q v) (tulip_cost D₀)
  have e : tulipCost D₀*(tulipRho-1) = almondCost D₀ :=
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr tulip_rho))
  unfold tulipP
  rw [← e]
  linarith only [t,w]

lemma tulip_top {D₀ : ℕ} (a : ∀ n : ℕ, tulipSum χ n ≤ C) (k : ℕ) :
    tulipP χ D₀ k ≤ almondFactor*(128*C) := by
  have t := sub_le_self (almondFactor*tulipU χ k)
    (mul_nonneg (tulip_cost D₀) (Real.rpow_nonneg (Nat.cast_nonneg k) (-(1/40:ℝ))))
  refine t.trans (mul_le_mul_of_nonneg_left ?_ tulip_factor)
  exact (sub_le_self _ (mul_nonneg (by norm_num) (almond_scale_pos χ k))).trans
    (mul_le_mul_of_nonneg_left (a _) (by norm_num))

lemma tulip_near (P : ℕ → ℝ) (u : ∀ n, P n ≤ C) (v : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∀ k : ℕ, 0 < k → P k - P j ≤ ε := by
  let S := P '' Set.Ioi 0
  have a : BddAbove S := ⟨C,by rintro _ ⟨n,_,rfl⟩;exact u n⟩
  have b : S.Nonempty := ⟨P 1,1,by exact Nat.zero_lt_one,rfl⟩
  obtain ⟨_,⟨j,hj,rfl⟩,d⟩ := exists_lt_of_lt_csSup b
    (show sSup S-ε < sSup S by linarith)
  refine ⟨j,hj,fun k p => ?_⟩
  have r : P k ≤ sSup S := le_csSup a ⟨k,p,rfl⟩
  linarith

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- A telescope for every payment controlled by a bounded primitive.
At the final step charge down to the chosen j, even if the actual
terminal scale is smaller. -/
theorem tulip_chain {g : ℕ → Bool} (P : ℕ → ℝ) (u : ∀ n, P n ≤ C)
    (step : ∀ᶠ k : ℕ in atTop, ∀ H X : ℕ, Nat.log 2 (Q H X) = k →
      ∃ h : ℕ, 16*Nat.log 2 (Q (H+h) X) ≤ 15*k ∧
        ∀ j : ℕ, 0 < j → 16*j ≤ 15*k →
          (Dis g (H+h) X:ℝ) ≤ Dis g H X + (P k-P j)*X)
    (v : 0 < ε) :
    ∃ L : ℕ, ∀ X : ℕ, ∃ H, Q H X < 2 ^ L ∧ (Dis g H X : ℝ) ≤ ε * X := by
  obtain ⟨j,p,t⟩ := tulip_near P u v
  obtain ⟨K,b⟩ := eventually_atTop.mp step
  let L := K+2*j+5
  have r : 2*j ≤ L := by unfold L; omega
  have a : K ≤ L := by unfold L; omega
  have key (k : ℕ) : ∀ H X, Nat.log 2 (Q H X) = k → L ≤ k →
      ∃ H', Q H' X < 2^L ∧ (Dis g H' X:ℝ) ≤ Dis g H X + (P k-P j)*X := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H X e z
      obtain ⟨h,c,d⟩ := b k (a.trans z) H X e
      rcases lt_or_ge (Nat.log 2 (Q (H+h) X)) L with s|s
      · refine ⟨H+h,?_,d j p (by omega)⟩
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
          (Nat.pow_le_pow_right (by decide) s)
      · obtain ⟨Y,f,w⟩ := ih _ (by omega) (H+h) X rfl s
        refine ⟨Y,f,?_⟩
        linarith only [w,d _ (by omega) c]
  refine ⟨L,fun X => ?_⟩
  rcases lt_or_ge X (2^L) with h|h
  · exact ⟨0,by rwa [Q_zero],by rw [Dis_zero,Nat.cast_zero]; positivity⟩
  have z : L ≤ Nat.log 2 (Q 0 X) := by
    rw [Q_zero]
    exact Nat.le_log_of_pow_le (by decide) h
  obtain ⟨Y,l,d⟩ := key _ 0 X rfl z
  rw [Dis_zero,Nat.cast_zero,zero_add] at d
  exact ⟨Y,l,d.trans (mul_le_mul_of_nonneg_right (t _ (by omega)) (Nat.cast_nonneg _))⟩

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


lemma tulip_small {D₀ : ℕ} (hg : FinDefect χ D₀) (a : ∀ n : ℕ, tulipSum χ n ≤ C) :
    ∀ ε > 0, ∃ L : ℕ, ∀ X : ℕ, ∃ H, Q H X < 2 ^ L ∧ (Dis χ H X : ℝ) ≤ ε * X := by
  intro ε v
  refine tulip_chain (tulipP χ D₀) (tulip_top a) ?_ v
  filter_upwards [almond_step hg,eventually_ge_atTop (5:ℕ)] with k b p
  intro H X e
  obtain ⟨h,c,d⟩ := b H X e
  refine ⟨h,c,fun j q w => ?_⟩
  exact d.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (tulip_raise χ D₀ p q w) (Nat.cast_nonneg X)) _)

/-- The weighted square-root endpoint for prefix adjacency rates.
The two colours need only have positive upper density. -/
theorem tulip_endpoint {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false) (C : ℝ) :
    ∃ n : ℕ, C < tulipSum χ n := by
  by_contra! v
  obtain ⟨d,l,r,w⟩ := chive_density hg p q
  let m := min d (1-d)
  have f : 0 < m := lt_min l (sub_pos.mpr r)
  obtain ⟨L,u⟩ := tulip_small hg v (m/4) (by positivity)
  let Y : ℕ := 2^L
  let η := m/(4*((Y:ℝ)+1))
  have j : 0 < η := by unfold η;positivity
  obtain ⟨X,z,t⟩ := ((eventually_gt_atTop 0).and (chive_linear l r w j)).exists
  obtain ⟨H,h,o⟩ := u X
  have g : m*X - 2*η*X*((Y:ℝ)+1) ≤ (Dis χ H X:ℝ) :=
    cell_lower χ H X Y h.le t
  have e : 2*η*X*((Y:ℝ)+1) = m/2*X := by
    unfold η
    field_simp
    ring
  have s : 0 < (X:ℝ) := by exact_mod_cast z
  linarith only [e,g,o,mul_pos f s]


/-- Any bounded sum of the weighted adjacent rates forces
the failure of a positive upper density hypothesis. -/
theorem tulip_diverges {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false) :
    ¬Summable (tulipWeight (chiveAdj χ)) := by
  intro v
  obtain ⟨n,d⟩ := tulip_endpoint hg p q (∑' i, tulipWeight (chiveAdj χ) i)
  exact d.not_ge (v.sum_le_tsum (range n) (fun i _ =>
    div_nonneg (chive_pos ..) (Real.sqrt_nonneg _)))

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- Weighted prefix comparison, with the same additive constant
for every nonincreasing nonnegative discount starting at one. -/
theorem tulip_abel {f g w : ℕ → ℝ} (p : w 0 = 1) (q : ∀ i, 0 ≤ w i)
    (r : ∀ i, w (i+1) ≤ w i) (a : ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C + ∑ i ∈ range n, g i)
    (n : ℕ) :
    ∑ i ∈ range n, w i*f i ≤ C + ∑ i ∈ range n, w i*g i := by
  let d (k : ℕ) := C + ∑ i ∈ range k, g i - ∑ i ∈ range k, f i
  have b (k : ℕ) : 0 ≤ d k := sub_nonneg.mpr (a k)
  have c (k : ℕ) : ∑ i ∈ range k, w i*f i + w k*d k ≤ C + ∑ i ∈ range k, w i*g i := by
    induction k with
    | zero => simp [d,p]
    | succ k ih =>
      have v := mul_le_mul_of_nonneg_right (r k) (b (k+1))
      have e : d (k+1) = d k+g k-f k := by unfold d; rw [sum_range_succ,sum_range_succ];ring
      rw [e] at v ⊢
      rw [sum_range_succ,sum_range_succ]
      linarith only [v,ih]
  exact (le_add_of_nonneg_right (mul_nonneg (q n) (b n))).trans (c n)

lemma tulip_compare {f g : ℕ → ℝ}
    (a : ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C+W*∑ i ∈ range n, g i)
    (n : ℕ) :
    ∑ i ∈ range n, tulipWeight f i ≤ C+W*∑ i ∈ range n, tulipWeight g i := by
  let w (i : ℕ) := 1/Real.sqrt ((i:ℝ)+1)
  have u (i : ℕ) : w (i+1) ≤ w i := by
    unfold w
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (by push_cast; linarith))
  have b (k : ℕ) : ∑ i ∈ range k, f i ≤ C + ∑ i ∈ range k, W*g i := by
    rw [← mul_sum]
    exact a k
  have v := tulip_abel (w:=w) (by simp [w]) (fun i => by unfold w; positivity) u b n
  rw [mul_sum]
  have e (i : ℕ) : w i*f i = tulipWeight f i := by unfold w tulipWeight; ring
  have d (i : ℕ) : w i*(W*g i) = W*tulipWeight g i := by unfold w tulipWeight; ring
  simp only [e,d] at v
  exact v

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


/-- The weighted square-root endpoint for whole adjacent octaves. -/
theorem tulip_rate {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false) (B : ℝ) :
    ∃ n : ℕ, B < ∑ i ∈ range n, tulipWeight (adjRate χ) i := by
  let c := 2*maceAll χ 0 + 4
  have a (k : ℕ) : ∑ i ∈ range k, chiveAdj χ i ≤ c+1*∑ i ∈ range k, adjRate χ i := by
    rw [one_mul,add_comm]
    exact chive_sum χ k
  obtain ⟨n,d⟩ := tulip_endpoint hg p q (c+B)
  have f := (tulip_compare a n)
  rw [one_mul] at f
  exact ⟨n,lt_of_add_lt_add_left (d.trans_le f)⟩

/-- Prefix domination by any sequence carries the endpoint divergence
over to that sequence. No uniformity in the affine parameters is needed. -/
theorem tulip_transfer {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) (w : 0 ≤ W)
    (a : ∀ n : ℕ, marjMass χ P₁ Q₁ (2^n) ≤ C+W*∑ i ∈ range n, f i) (B : ℝ) :
    ∃ n : ℕ, B < ∑ i ∈ range n, tulipWeight f i := by
  obtain ⟨c,d,_,v,t⟩ := marj_transfer hg h
  have b (n : ℕ) : ∑ i ∈ range n, adjRate χ i ≤ c+d*C+(d*W)*∑ i ∈ range n, f i := by
    refine (t n).trans ?_
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (a n) v) c).trans_eq (by ring)
  obtain ⟨n,j⟩ := tulip_rate hg p q (c+d*C+(d*W)*B)
  refine ⟨n,?_⟩
  by_contra! e
  exact j.not_ge ((tulip_compare b n).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left e (mul_nonneg v w)) _))

end CollatzConjecture.Ceiling.WeightedSquareRoot

namespace CollatzConjecture.Ceiling.WeightedSquareRoot
open Finset Filter Topology OddCountFibres CumulativeSquareRoot AffineOctaveSums OrientedHarmonicMass PassageCount DiagonalVisibility Frontier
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

open Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion
  CollatzConjecture.AdjSqrtDilation CollatzConjecture.AdjSqrtChain
  CollatzConjecture.AdjSqrtRate CollatzConjecture.AdjSqrtCells
  CollatzConjecture.AffineCriterion.HartFinal

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J h ℓ c Z₀ : ℕ}


noncomputable def tulipBlock (f : ℕ → ℝ) (i : ℕ) :=
  ∑ n ∈ Ico (2^i) (2^(i+1)), f n

lemma tulip_blocks (f : ℕ → ℝ) (a : f 0 = 0) (k : ℕ) :
    ∑ i ∈ range k, tulipBlock f i = ∑ n ∈ range (2^k), f n := by
  induction k with
  | zero => simp [a]
  | succ k ih =>
    rw [sum_range_succ,ih]
    exact sum_range_add_sum_Ico f (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))

lemma tulip_one (g : ℕ → Bool) (P Q : AffineForm) (i : ℕ) :
    tulipWeight (tulipBlock (marjPay g P Q)) i = tulipBlock (chiveWeight g P Q (1/2)) i := by
  rw [tulipWeight,tulipBlock,sum_div,tulipBlock]
  refine sum_congr rfl fun n s => ?_
  have t := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp s).1 (mem_Ico.mp s).2
  rw [chiveWeight,t,Real.sqrt_eq_rpow]

/-- Every orientation has divergent mass with the full square-root
discount. The affine hypotheses and finite boundary are as in
CumulativeSquareRoot. -/
theorem tulip_oriented {D₀ : ℕ} (hg : FinDefect χ D₀)
    (p : HasPosUpperDensity χ true) (q : HasPosUpperDensity χ false)
    (h : P₁.norm ≠ Q₁.norm) :
    ¬Summable (chiveWeight χ P₁ Q₁ (1/2)) := by
  let f := marjPay χ P₁ Q₁
  have a : ∀ k : ℕ, marjMass χ P₁ Q₁ (2^k) ≤ 0+1*∑ i ∈ range k, tulipBlock f i := by
    intro k
    rw [zero_add,one_mul,tulip_blocks f (marj_zero ..)]
    exact le_rfl
  intro t
  obtain ⟨k,d⟩ := tulip_transfer hg p q h (by norm_num) a (∑' i, chiveWeight χ P₁ Q₁ (1/2) i)
  unfold f at d
  simp_rw [tulip_one] at d
  rw [tulip_blocks _ (by simp [chiveWeight,marj_zero])] at d
  exact d.not_ge (t.sum_le_tsum (range (2^k)) fun _ _ => chive_weight ..)

end CollatzConjecture.Ceiling.WeightedSquareRoot
