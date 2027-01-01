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
# The common-set law for selected pairs at pair-dependent heights

Choose a set of ordered pairs W and a ceiling A(x,y) at least N on W.
At early depth J retain the selected pairs for which both paths stay
under this individual ceiling for J steps. Along each horizontal and
vertical arithmetic progression of step m this early selection must
be an interval, possibly empty. No such restriction is made on the
actual set of pairs that meet.

* yarrow_bias and yarrow_cross extend the community initial-column
  estimate to these selections, one coordinate at a time.
* yarrow_estimate reads arbitrary unrestricted common-set events on
  selected meetings, up to a single geometric factor.
* yarrow_select and yarrow_conditional eliminate that factor. On a
  positive fraction of meetings in the whole square, the common-set
  law conditioned on the selected meetings tends to the same law as
  for unrestricted agreement.

The order of choices is tolerance, sufficiently large fixed depth,
fixed positive modulus, sufficiently large N. Then W, A and the event
may be chosen freely subject to the given hypotheses. This extends
ConditionalCeilingLaw. It establishes neither open Collatz step.
-/

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

/-- Each residue column cuts out an interval, possibly empty. -/
def YarrowRow (m : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ x a b : ℕ, P x → P (x+m*a+m*b) → P (x+m*a)

lemma yarrow_and {Q : ℕ → Prop} (p : YarrowRow m P) (q : YarrowRow m Q) :
    YarrowRow m (fun x => P x ∧ Q x) :=
  fun x a b l r => ⟨p x a b l.1 r.1,q x a b l.2 r.2⟩

noncomputable def yarrowHull (N m : ℕ) (P : ℕ → Prop) :=
  (Icc 1 N).filter fun x => ∃ a : ℕ, x+m*a ≤ N ∧ P (x+m*a)

lemma yarrow_hull (N m : ℕ) (P : ℕ → Prop) : Initial m (yarrowHull N m P) := by
  intro r _ u v h g
  obtain ⟨p,a,b,d⟩ := mem_filter.mp g
  have e : m*u+r+1+m*(v-u+a) = m*v+r+1+m*a := by
    rw [mul_add,Nat.mul_sub]
    have := Nat.mul_le_mul_left m h
    omega
  have t := (mem_Icc.mp p).2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := Nat.mul_le_mul_left m h;omega⟩,
    v-u+a,by rw [e];exact b,by rw [e];exact d⟩

lemma yarrow_gap (N : ℕ) (p : YarrowRow m P) :
    Initial m (yarrowHull N m P \ (Icc 1 N).filter P) := by
  intro r l u v h g
  obtain ⟨a,b⟩ := mem_sdiff.mp g
  have d := yarrow_hull N m P r l u v h a
  refine mem_sdiff.mpr ⟨d,fun k => b (mem_filter.mpr ⟨(mem_filter.mp a).1,?_⟩)⟩
  obtain ⟨j,_,z⟩ := (mem_filter.mp a).2
  have e : m*u+r+1 + m*(v-u) = m*v+r+1 := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left m h
    omega
  have t := p _ (v-u) j (mem_filter.mp k).2
  rw [e] at t
  exact t z

lemma yarrow_sub (N m : ℕ) (P : ℕ → Prop) :
    (Icc 1 N).filter P ⊆ yarrowHull N m P := by
  intro x a
  obtain ⟨l,r⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨l,0,by simpa using (mem_Icc.mp l).2,by simpa using r⟩

end CollatzConjecture.Ceiling.SelectedCeilingLaw

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop}

lemma yarrow_bias (hp : Calm P) (hd : HasDensity P X) (hm : 0 < m) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ A : ℕ → Prop, YarrowRow m A →
      |∑ x ∈ Icc 1 N, (flag (A x ∧ P x) - flag (A x)*X)| ≤ ε*N := by
  obtain ⟨B,h⟩ := calm_bias hp hd hm _ (half_pos e)
  filter_upwards [eventually_ge_atTop B] with N u A q
  have t := h N u _ (filter_subset ..) (yarrow_hull N m A)
  have f := h N u _ ((sdiff_subset).trans (filter_subset ..)) (yarrow_gap N q)
  have l : (∑ x ∈ Icc 1 N, (flag (A x ∧ P x) - flag (A x)*X)) =
      bias P X (yarrowHull N m A) - bias P X (yarrowHull N m A \ (Icc 1 N).filter A) := by
    rw [eq_sub_iff_add_eq,add_comm]
    refine Eq.trans ?_ (sum_sdiff (yarrow_sub N m A))
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases b : A x <;> simp [b,flag,centered]
  rw [l]
  exact (abs_sub ..).trans ((add_le_add t f).trans_eq (by ring))

/-- The arithmetic fibres of a selection in either direction are intervals. -/
def YarrowMask (m : ℕ) (W : ℕ → ℕ → Prop) : Prop :=
  (∀ y, YarrowRow m (fun x => W x y)) ∧ (∀ x, YarrowRow m (W x))

lemma yarrow_const (A : Prop) (m : ℕ) : YarrowRow m (fun _ => A) :=
  fun _ _ _ l _ => l

lemma yarrow_slice (q : ∀ A : ℕ → Prop, YarrowRow m A →
      |∑ x ∈ Icc 1 N, (flag (A x ∧ P x) - flag (A x)*X)| ≤ ε*N)
    (e : 0 ≤ ε) (w : ∀ y, YarrowRow m (fun x => W₀ x y)) :
    |pairFraction (fun x y => W₀ x y ∧ P x) N - pairFraction W₀ N * X| ≤ ε := by
  rcases Nat.eq_zero_or_pos N with rfl|u
  · simpa [heath_pair_sum] using e
  rw [heath_pair_sum,heath_pair_sum,div_mul_eq_mul_div,← sub_div,abs_div,
    abs_of_nonneg (sq_nonneg (N:ℝ)),div_le_iff₀ (by positivity : 0 < (N:ℝ)^2),
    sum_mul,← sum_sub_distrib,square,sum_product,sum_comm]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    fun y _ => q _ (w y)).trans_eq (by simp;ring))

end CollatzConjecture.Ceiling.SelectedCeilingLaw

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop}

lemma yarrow_flip (N : ℕ) (W : ℕ → ℕ → Prop) :
    pairFraction (fun x y => W y x) N = pairFraction W N := by
  rw [heath_pair_sum,heath_pair_sum,square,sum_product,sum_product,sum_comm]

lemma yarrow_cross (c : CellLaw g) (hm : 0 < m) (R a b : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ W : ℕ → ℕ → Prop, YarrowMask m W →
      |pairFraction (fun x y => (W x y ∧ Land R b y) ∧ Land R a x) N -
        pairFraction W N * (g R a * g R b)| ≤ ε := by
  have t := heath_calm R a
  have f := heath_calm R b
  filter_upwards [yarrow_bias t (calm_density t (c R a)) hm (half_pos e),
    yarrow_bias f (calm_density f (c R b)) hm (half_pos e)] with N h k W w
  have l := yarrow_slice (W₀:=fun x y => W x y ∧ Land R b y) h (half_pos e).le
    (fun y => yarrow_and (w.1 y) (yarrow_const (Land R b y) m))
  have r := yarrow_slice (W₀:=fun x y => W y x) k (half_pos e).le w.2
  rw [yarrow_flip N W,yarrow_flip N (fun x y => W x y ∧ Land R b y)] at r
  refine (abs_sub_le _ (pairFraction (fun x y => W x y ∧ Land R b y) N * g R a) _).trans ?_
  refine (add_le_add l ?_).trans_eq (add_halves ε)
  rw [mul_comm (g R a),← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (heath_unit c R a).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (heath_unit c R a).2).trans r

end CollatzConjecture.Ceiling.SelectedCeilingLaw

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop}

def YarrowRead (W : ℕ → ℕ → Prop) (R : ℕ) (Q : Set ℕ → Prop) (x y : ℕ) :=
  W x y ∧ Ceiling.Through R Q x y

lemma yarrow_bit (W : ℕ → ℕ → Prop) (R : ℕ) (Q : Set ℕ → Prop) (x y : ℕ) :
    Ceiling.bit (YarrowRead W R Q x y) = ∑ p ∈ tests R Q,
      Ceiling.bit ((W x y ∧ Land R p.2 y) ∧ Land R p.1 x) := by
  by_cases a : W x y
  · simpa only [YarrowRead,a,true_and,and_comm] using through_bit R Q x y
  simp [YarrowRead,a,Ceiling.bit]

lemma yarrow_query (N : ℕ) (W : ℕ → ℕ → Prop) (R : ℕ) (Q : Set ℕ → Prop) :
    pairFraction (YarrowRead W R Q) N =
      ∑ p ∈ tests R Q, pairFraction (fun x y => (W x y ∧ Land R p.2 y) ∧ Land R p.1 x) N := by
  rw [pair_sum]
  simp only [yarrow_bit]
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun p _ => (pair_sum (fun x y => (W x y ∧ Land R p.2 y) ∧ Land R p.1 x) N).symm

lemma yarrow_matrix (c : CellLaw g) (hm : 0 < m) (R : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ W : ℕ → ℕ → Prop, YarrowMask m W → ∀ Q : Set ℕ → Prop,
      |pairFraction (YarrowRead W R Q) N - pairFraction W N *
        readMatrix R Q (g R)| ≤ ε := by
  let S := range (R+1) ×ˢ range (R+1)
  have f : 0 < (S.card:ℝ) := by simp [S,card_product]; positivity
  let δ := ε / (S.card:ℝ)
  have t : 0 < δ := by unfold δ; positivity
  have v : ∀ᶠ N in atTop, ∀ p ∈ S, ∀ W : ℕ → ℕ → Prop, YarrowMask m W →
      |pairFraction (fun x y => (W x y ∧ Land R p.2 y) ∧ Land R p.1 x) N -
        pairFraction W N * (g R p.1 * g R p.2)| ≤ δ :=
    S.eventually_all.mpr fun p _ => yarrow_cross c hm R p.1 p.2 t
  filter_upwards [v] with N h W w Q
  rw [yarrow_query,readMatrix,mul_sum,← sum_sub_distrib]
  have z : tests R Q ⊆ S := filter_subset ..
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    fun p hp => h p (z hp) W w).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card z)) t.le).trans_eq
    (mul_div_cancel₀ _ f.ne')

end CollatzConjecture.Ceiling.SelectedCeilingLaw

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Only selected pairs must have a ceiling at or above the top of
the sample. Both the selection and the ceiling may vary with N. -/
def YarrowOK (N : ℕ) (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ) :=
  ∀ x y, W x y → N ≤ A x y

def YarrowEarly (J : ℕ) (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ) (x y : ℕ) :=
  W x y ∧ Visible J (A x y) x ∧ Visible J (A x y) y

def YarrowHit (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ) (x y : ℕ) :=
  W x y ∧ Join (A x y) x y

noncomputable def yarrowLaw (N : ℕ) (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ)
    (Q : Set ℕ → Prop) :=
  pairFraction (fun x y => YarrowHit W A x y ∧ Q (Common x y)) N

lemma yarrow_reduce (E : Finset (ℕ × ℕ)) (u : YarrowOK N W₀ A₀) (e : 0 ≤ ε)
    (w : ((mistakes N J).card:ℝ) ≤ ε * (N:ℝ)^2) (l : (E.card:ℝ) ≤ ε * (N:ℝ)^2)
    (r : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → CutPair R R x y)
    (Q : Set ℕ → Prop) :
    |yarrowLaw N W₀ A₀ Q -
      pairFraction (YarrowRead (YarrowEarly J W₀ A₀) R (HeathSome Q)) N| ≤ 2*ε := by
  refine pair_error (E:=mistakes N J ∪ E) (by positivity) ?_ ?_
  · have t := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (mistakes N J) E)
    rw [Nat.cast_add] at t
    linarith only [t,w,l]
  intro x a y b z
  have v := not_or.mp (mt mem_union.mpr z)
  by_cases q : W₀ x y
  · have t := heath_pair v.1 a b (u x y q) (r x a y b v.2) Q
    rw [YarrowHit,YarrowRead,YarrowEarly,iff_true_intro q,true_and,true_and,t,HeathRead,and_comm]
  simp [YarrowHit,YarrowRead,YarrowEarly,q]

end CollatzConjecture.Ceiling.SelectedCeilingLaw

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma yarrow_scale (N : ℕ) (W : ℕ → ℕ → Prop) (u : |X-Y| ≤ ε) :
    |pairFraction W N * X - pairFraction W N * Y| ≤ ε := by
  obtain ⟨p,q⟩ := heath_pair_unit N W
  rw [← mul_sub,abs_mul,abs_of_nonneg p]
  exact (mul_le_of_le_one_left (abs_nonneg _) q).trans u

/-- Two losses for exceptional pairs, one for the arithmetic
fibres of the visible selection, one for the finite landing law.
The resolution of the landing table is independent of J and m. -/
theorem yarrow_estimate (h : CommonLaw μ) (e : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ m : ℕ, 0 < m → ∀ᶠ N in atTop,
      ∀ (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ), YarrowOK N W A →
      YarrowMask m (YarrowEarly J W A) → ∀ Q : Set ℕ → Prop,
      |yarrowLaw N W A Q - pairFraction (YarrowEarly J W A) N * μ (HeathSome Q)| ≤ ε := by
  let δ := ε/4
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨g,c⟩ := has_cell_law
  obtain ⟨K,b⟩ := matrix_limit c h δ d
  obtain ⟨R,k,w⟩ := heath_cut d K
  obtain ⟨J₀,a⟩ := matrix_filtration δ d
  refine ⟨J₀,fun J z m l => ?_⟩
  obtain ⟨B,t⟩ := a J z
  filter_upwards [w,eventually_ge_atTop B,yarrow_matrix c l R d] with N f r o W A u v Q
  obtain ⟨E,b₀,s⟩ := f
  have c₀ := yarrow_reduce E u d.le (t N r) b₀ s Q
  have c₁ := o _ v (HeathSome Q)
  have c₂ := yarrow_scale N (YarrowEarly J W A) (b R k (HeathSome Q))
  rw [abs_sub_comm] at c₂
  refine (abs_sub_le _ (pairFraction (YarrowRead (YarrowEarly J W A) R
    (HeathSome Q)) N) _).trans ?_
  refine (add_le_add c₀ ((abs_sub_le _ (pairFraction (YarrowEarly J W A) N *
    readMatrix R (HeathSome Q) (g R)) _).trans (add_le_add c₁ c₂))).trans ?_
  unfold δ
  linarith

end CollatzConjecture.Ceiling.SelectedCeilingLaw

namespace CollatzConjecture.Ceiling.SelectedCeilingLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower CommonOrbitTwentieth DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Selection and ceiling may be chosen after observing the graph.
The common-set question may be chosen last of all. At each fixed J,
the modulus must be fixed before taking the sample to infinity. -/
theorem yarrow_select (g : CommonLaw μ) (e : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ m : ℕ, 0 < m → ∀ᶠ N in atTop,
      ∀ (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ), YarrowOK N W A →
      YarrowMask m (YarrowEarly J W A) → ∀ Q : Set ℕ → Prop,
      |yarrowLaw N W A Q - pairFraction (YarrowHit W A) N * heathPick μ Q| ≤ ε := by
  obtain ⟨J₀,z⟩ := yarrow_estimate g (half_pos e)
  refine ⟨J₀,fun J h m p => ?_⟩
  filter_upwards [z J h m p] with N l W A u v Q
  have t := l W A u v (fun _ => True)
  have f : HeathSome (fun _ => True) = Set.Nonempty := by
    funext s
    exact propext (by simp [HeathSome])
  rw [f] at t
  simp only [yarrowLaw,and_true] at t
  have b := heath_lip g Q t
  rw [mul_assoc (pairFraction (YarrowEarly J W A) N),heath_mul g Q,abs_sub_comm] at b
  exact (abs_sub_le _ (pairFraction (YarrowEarly J W A) N * μ (HeathSome Q)) _).trans
    ((add_le_add (l W A u v Q) b).trans_eq (add_halves ε))

theorem yarrow_conditional (g : CommonLaw μ) (c : 0 < C) (e : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ m : ℕ, 0 < m → ∀ᶠ N in atTop,
      ∀ (W : ℕ → ℕ → Prop) (A : ℕ → ℕ → ℕ), YarrowOK N W A →
      YarrowMask m (YarrowEarly J W A) → C ≤ pairFraction (YarrowHit W A) N →
      ∀ Q : Set ℕ → Prop,
      |yarrowLaw N W A Q / pairFraction (YarrowHit W A) N - heathPick μ Q| ≤ ε := by
  obtain ⟨J₀,z⟩ := yarrow_select g (mul_pos e c)
  refine ⟨J₀,fun J h m p => ?_⟩
  filter_upwards [z J h m p] with N l W A u v t Q
  have f := c.trans_le t
  rw [div_sub' f.ne',abs_div,abs_of_pos f,div_le_iff₀ f]
  exact (l W A u v Q).trans (mul_le_mul_of_nonneg_left t e.le)

end CollatzConjecture.Ceiling.SelectedCeilingLaw
