import Collatz.Community.Ledger.LocalDescentCones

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
# Inverse-square cost of descent past a clock cutoff

For Section 1 of n-42a6b1e1af and Matthew Hart's local comparison.
Use the box estimate in LocalDescentCones. Starts in a descent cone
which require at least k steps have total inverse-square mass at most
a constant times C^k/y^2. The target need not be a unit modulo three.
The last theorem sums over all target layers through a cutoff b.
The origin's clock need only be at most the target's clock plus the
elapsed shortcut time. Application to actual first exits requires a
separate uniform bound per early layer and a covering argument.
-/

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The box count of LocalDescentCones is sufficient. There is no
unit hypothesis at the target. -/
def BaftCount (C Y : ℝ) :=
  ∀ N y : ℕ, 0 < y → ((descentOrigins C N y).card:ℝ)*y ≤ Y*N

/-- Cost of one annulus, allowing any subset of the origins. -/
lemma baft_area (d : BaftCount C Y) (l : 0 < y) (m : 0 < k)
    (g : ∀ x ∈ S, DescentCone C y x) (h : ∀ x ∈ S, k ≤ x ∧ x ≤ 2*k) :
    (∑ x ∈ S, (1:ℝ)/(x:ℝ)^2)*y ≤ 2*Y/k := by
  have p : S ⊆ descentOrigins C (2*k) y := by
    intro x e
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨m.trans_le (h x e).1,(h x e).2⟩,g x e⟩
  have a : (S.card:ℝ)*y ≤ Y*(2*k) := by
    have q : (S.card:ℝ) ≤ (descentOrigins C (2*k) y).card := by
      exact_mod_cast card_le_card p
    have z := (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg y)).trans (d _ _ l)
    push_cast at z
    exact z
  have e : (∑ x ∈ S, (1:ℝ)/(x:ℝ)^2) ≤ (S.card:ℝ)*(1/(k:ℝ)^2) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x u
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (h x u).1) _)
  apply le_trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg y))
  calc
    _ = ((S.card:ℝ)*y)*(1/(k:ℝ)^2) := by ring
    _ ≤ (Y*(2*k))*(1/(k:ℝ)^2) := mul_le_mul_of_nonneg_right a (by positivity)
    _ = _ := by field_simp

end CollatzConjecture.Ceiling.DescentSquareTail

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

/-- The factor 4 comes from geometric summation over the successive
annuli starting at the actual minimum. No rounding of the lower cutoff. -/
lemma baft_radii (d : BaftCount C Y) (p : 0 < Y) (l : 0 < y)
    (g : ∀ x ∈ S, DescentCone C y x) (q : 0 < X)
    (v : ∀ x ∈ S, X ≤ (x:ℝ)) :
    (∑ x ∈ S, (1:ℝ)/(x:ℝ)^2)*y ≤ 4*Y/X := by
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty,zero_mul]
      positivity
    let a := S.min' h
    have e : a ∈ S := S.min'_mem h
    have u := v a e
    have z : 0 < a := by exact_mod_cast q.trans_le u
    let D := S.filter fun x => x ≤ 2*a
    let E := S.filter fun x => ¬x ≤ 2*a
    have z₁ : E ⊂ S := by
      refine ⟨filter_subset ..,fun r => ?_⟩
      exact (mem_filter.mp (r e)).2 (by omega)
    have r := baft_area (S:=D) d l z (fun x f => g x (mem_filter.mp f).1)
      (fun x f => ⟨S.min'_le x (mem_filter.mp f).1,(mem_filter.mp f).2⟩)
    have t := ih E z₁ (fun x f => g x (mem_filter.mp f).1)
      (X:=2*(a:ℝ)) (by positivity)
      (fun x f => by exact_mod_cast le_of_not_ge (mem_filter.mp f).2)
    rw [← sum_filter_add_sum_filter_not S (fun x => x ≤ 2*a),add_mul]
    refine le_trans (add_le_add r t) ?_
    rw [show 2*Y/(a:ℝ)+4*Y/(2*a)=4*Y/a by ring]
    exact div_le_div_of_nonneg_left (by positivity) q u

end CollatzConjecture.Ceiling.DescentSquareTail

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Cover any set of restarts with a prescribed minimum elapsed time. -/
def BaftAfter (C : ℝ) (k y x : ℕ) :=
  ∃ t ≥ k, LocalDescent C t x y

lemma BaftAfter.lower (c : 0 < C) (p : C < 1) (g : BaftAfter C k y x) :
    (y:ℝ)/C^k ≤ x := by
  obtain ⟨t,a,h⟩ := g
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  rcases Nat.eq_zero_or_pos t with r|r
  · subst t
    have d := h.endpt
    change x = y at d
    rw [show k = 0 by omega,pow_zero,one_mul,d]
  exact (LocalDescent.initial c h r).le.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c.le p.le a) (Nat.cast_nonneg x))

theorem baft_decay (d : BaftCount C Y) (p : 0 < Y) (c : 0 < C) (u : C < 1)
    (l : 0 < y) (g : ∀ x ∈ S, BaftAfter C k y x) :
    ∑ x ∈ S, (1:ℝ)/(x:ℝ)^2 ≤ 4*Y*C^k/(y:ℝ)^2 := by
  have v : ∀ x ∈ S, DescentCone C y x := by
    intro x h
    obtain ⟨_,_,a⟩ := g x h
    exact ⟨_,a⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<y by positivity)
  have f : 0 < (y:ℝ)/C^k := by positivity
  refine le_trans (baft_radii d p l v f fun x e => BaftAfter.lower c u (g x e)) ?_
  exact le_of_eq (by field_simp)

end CollatzConjecture.Ceiling.DescentSquareTail

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def baftMass (S : Finset ℕ) := ∑ x ∈ S, (1:ℝ)/(x:ℝ)^2

lemma baft_cover (S I : Finset ℕ) (w : ℕ → ℕ → Prop) (F : ℕ → ℝ)
    (h : ∀ x ∈ S, ∃ i ∈ I, w i x)
    (v : ∀ i ∈ I, baftMass (S.filter (w i)) ≤ F i) :
    baftMass S ≤ ∑ i ∈ I, F i := by
  apply le_trans _ (sum_le_sum v)
  unfold baftMass
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x e
  obtain ⟨i,r,a⟩ := h x e
  have b := single_le_sum (f:=fun i => if w i x then (1:ℝ)/(x:ℝ)^2 else 0)
    (fun j (_ : j ∈ I) => by split <;> positivity) r
  simpa only [ite_eq_left a] using b

def BaftRow (C : ℝ) (k : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ y ∈ A, BaftAfter C k y x

lemma baft_targets (d : BaftCount C Y) (p : 0 < Y) (c : 0 < C) (u : C < 1)
    (l : ∀ y ∈ A, 0 < y) (g : ∀ x ∈ S, BaftRow C k A x) :
    baftMass S ≤ 4*Y*C^k*baftMass A := by
  unfold baftMass
  rw [mul_sum]
  apply baft_cover S A (BaftAfter C k) _ g
  intro y f
  rw [← mul_div_assoc,mul_one]
  exact baft_decay d p c u (l y f) (fun _ z => (mem_filter.mp z).2)

end CollatzConjecture.Ceiling.DescentSquareTail

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Number the terminal rows backwards from the last allowed layer.
For an origin at least k layers past the cutoff, a target in row i
requires at least i+k completed shortcut steps. -/
theorem baft_layers (d : BaftCount C Y) (p : 0 < Y) (c : 0 < C) (u : C < 1)
    (J : ℕ → Finset ℕ) (l : ∀ i < n, ∀ y ∈ J i, 0 < y)
    (q : 0 ≤ X) (v : ∀ i < n, baftMass (J i) ≤ X)
    (g : ∀ x ∈ S, ∃ i < n, BaftRow C (k+i) (J i) x) :
    baftMass S ≤ 4*Y*C^k*X/(1-C) := by
  refine le_trans (baft_cover S (range n) (fun i => BaftRow C (k+i) (J i))
    (fun i => 4*Y*C^k*X*C^i) ?_ ?_) ?_
  · simpa only [mem_range] using g
  · intro i e
    have a := mem_range.mp e
    refine le_trans (baft_targets d p c u (l i a) (fun _ z => (mem_filter.mp z).2)) ?_
    rw [pow_add]
    calc
      _ = 4*Y*C^k*C^i*baftMass (J i) := by ring
      _ ≤ 4*Y*C^k*C^i*X := mul_le_mul_of_nonneg_left (v i a) (by positivity)
      _ = _ := by ring
  rw [← mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f := hasSum_geometric_of_lt_one c.le u
  exact f.summable.sum_le_tsum (range n) (fun i _ => pow_nonneg c.le i) |>.trans_eq f.tsum_eq

end CollatzConjecture.Ceiling.DescentSquareTail

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

/-- k is the excess on the origin's clock.  The clock can advance by
at most one per shortcut step.  We only ask for that bound across the
completed segment, so the clock need not be defined from a global orbit. -/
theorem baft_weighted (d : BaftCount C Y) (p : 0 < Y) (c : 0 < C) (u : C < 1)
    (J : ℕ → ℕ) (h : 0 < H) (q : 0 ≤ Z) (a : 0 ≤ W)
    (l : ∀ y ∈ A, 0 < y)
    (v : ∀ i ≤ b, H * baftMass (A.filter fun y => J y = i) ≤ Z)
    (r : ∀ x ∈ S, f x ≤ W)
    (g : ∀ x ∈ S, b+k ≤ J x ∧ ∃ y ∈ A, J y ≤ b ∧
      ∃ t, LocalDescent C t x y ∧ J x ≤ J y + t) :
    H * (∑ x ∈ S, f x / (x:ℝ)^2) ≤ 4*Y*W*Z*C^k/(1-C) := by
  let R (i : ℕ) := A.filter fun y => J y = b-i
  have s : baftMass S ≤ 4*Y*C^k*(Z/H)/(1-C) := by
    refine baft_layers d p c u (n:=b+1) R
      (fun i _ y w => l y (mem_filter.mp w).1) (by positivity) ?_ ?_
    · intro i _
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact v _ (Nat.sub_le b i)
    intro x e
    obtain ⟨z,y,m,j,t,w,o⟩ := g x e
    exact ⟨b-J y,by omega,y,mem_filter.mpr ⟨m,by omega⟩,t,by omega,w⟩
  have z : (∑ x ∈ S, f x / (x:ℝ)^2) ≤ W * baftMass S := by
    unfold baftMass
    rw [mul_sum]
    apply sum_le_sum
    intro x e
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (r x e) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_left s a)) (Nat.cast_nonneg H)) ?_
  have h' : (0:ℝ) < H := by positivity
  exact le_of_eq (by field_simp)

end CollatzConjecture.Ceiling.DescentSquareTail

namespace CollatzConjecture.Ceiling.DescentSquareTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones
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

variable {W₀ : ℕ → ℕ → Prop}

/-- One constant for every ceiling, every cutoff and every clock.
The hypothesis on early layers is independent of descent. -/
theorem descent_square_tail (c : 0 < C) (u : C < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H b k : ℕ) (S A : Finset ℕ) (J : ℕ → ℕ)
      (f : ℕ → ℝ) (Z W : ℝ), 0 < H → 0 ≤ Z → 0 ≤ W →
      (∀ y ∈ A, 0 < y) →
      (∀ i ≤ b, H * baftMass (A.filter fun y => J y = i) ≤ Z) →
      (∀ x ∈ S, f x ≤ W) →
      (∀ x ∈ S, b+k ≤ J x ∧ ∃ y ∈ A, J y ≤ b ∧
        ∃ t, LocalDescent C t x y ∧ J x ≤ J y + t) →
      H * (∑ x ∈ S, f x / (x:ℝ)^2) ≤ D*W*Z*C^k := by
  obtain ⟨Y,p,d⟩ := nainsook_upper c u
  refine ⟨4*Y/(1-C),div_pos (by positivity) (sub_pos.mpr u),?_⟩
  intro H b k S A J f Z W h q a l v r g
  exact (baft_weighted d p c u J h q a l v r g).trans_eq (by ring)

end CollatzConjecture.Ceiling.DescentSquareTail
