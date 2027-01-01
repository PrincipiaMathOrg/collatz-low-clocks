import Collatz.Community.Ledger.ShortcutBasics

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
# Exact fees at free minima for n versus 9n-1

For Anton's induction campaign, Principia Findings n-9dee0c0f3f and
n-2f8cc9159b. This formalizes the finite identity given in #general
on 27 December 2026. Definitions here are self-contained because the
campaign modules were separate research checks. Only the start of
each free segment is subject to the strict ceiling.

* cardamom_spec, cardamom_min, cardamom_formula. For L <= j the
  noncentral incident components are exactly the free minima a > 1
  with 9*(a+1) <= 4*2^L. Each costs 4/(a+1) exactly.
* cardamom_saving. Holding eligibility fixed, the whole saving
  is the sum of those fees at old minima finding a smaller member.
* cardamom_pivot, cardamom_equal. Process callers by increasing n.
  Every pivot opens at its own minimum 4*n-1. Thus this order
  attains the full component sum at all stages simultaneously.
  This proof uses strong induction on the free minimum.

The key identity shortcutIterate_two_four_mul_sub_one comes from
ShortcutBasics. No claim that every minimum eventually clears.
-/

namespace CollatzConjecture.Ceiling.CallerMinimumCharge
open Finset Filter Topology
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

/-- The free graph at stage j. Only the starting vertex of a segment
has to be below the ceiling. Equivalence closure permits renewal. -/
def CardamomFree (j : ℕ) := Relation.EqvGen (fun x y : ℕ =>
  x < 2^j ∧ ∃ i ≤ j, shortcutStep^[i] x = y)

lemma cardamom_equiv (j : ℕ) : Equivalence (CardamomFree j) :=
  Relation.EqvGen.is_equivalence _

lemma cardamom_segment (h : x < 2^j) (b : i ≤ j) :
    CardamomFree j x (shortcutStep^[i] x) :=
  Relation.EqvGen.rel _ _ ⟨h,i,b,rfl⟩

lemma cardamom_mono (g : k ≤ j) (p : CardamomFree k x y) : CardamomFree j x y := by
  apply Relation.EqvGen.mono _ _ _ p
  intro u v e
  obtain ⟨h,d,b,rfl⟩ := e
  exact ⟨h.trans_le (Nat.pow_le_pow_right (by decide) g),d,b.trans g,rfl⟩

lemma cardamom_pos (p : CardamomFree j x y) : 0 < x ↔ 0 < y := by
  induction p with
  | rel x y e =>
    obtain ⟨_,i,_,rfl⟩ := e
    by_cases h : 0 < x
    · exact iff_of_true h (shortcutIterate_pos h i)
    have z : x = 0 := by omega
    rw [z,Function.iterate_fixed shortcutStep_zero i]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih h => exact ih.trans h

noncomputable def cardamomRoot (j x : ℕ) :=
  Nat.find (show ∃ a, CardamomFree j x a from ⟨x,(cardamom_equiv j).refl x⟩)

lemma cardamom_true (j x : ℕ) : CardamomFree j x (cardamomRoot j x) :=
  Nat.find_spec (show ∃ a, CardamomFree j x a from ⟨x,(cardamom_equiv j).refl x⟩)

lemma cardamom_le (p : CardamomFree j x y) : cardamomRoot j x ≤ y :=
  Nat.find_min' (show ∃ a, CardamomFree j x a from ⟨x,(cardamom_equiv j).refl x⟩) p

lemma cardamom_self (j x : ℕ) : cardamomRoot j x ≤ x :=
  cardamom_le ((cardamom_equiv j).refl x)

lemma cardamom_eq (p : CardamomFree j x y) : cardamomRoot j x = cardamomRoot j y :=
  le_antisymm (cardamom_le ((cardamom_equiv j).trans p (cardamom_true j y)))
    (cardamom_le ((cardamom_equiv j).trans ((cardamom_equiv j).symm p) (cardamom_true j x)))

lemma cardamom_fixed (j x : ℕ) : cardamomRoot j (cardamomRoot j x) = cardamomRoot j x :=
  (cardamom_eq (cardamom_true j x)).symm

lemma cardamom_low (g : k ≤ j) (p : cardamomRoot j x = x) : cardamomRoot k x = x :=
  le_antisymm (cardamom_self k x) (p.ge.trans (cardamom_le (cardamom_mono g (cardamom_true k x))))

lemma cardamom_one (j : ℕ) : cardamomRoot j 1 = 1 := by
  have t := (cardamom_pos (cardamom_true j 1)).mp (by decide)
  have := cardamom_self j 1
  omega

end CollatzConjecture.Ceiling.CallerMinimumCharge

namespace CollatzConjecture.Ceiling.CallerMinimumCharge
open Finset Filter Topology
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

/-- Eligible nonloops incident at a given component, indexed by caller. -/
noncomputable def cardamomCalls (L j a : ℕ) :=
  (Icc 1 (2^L/9)).filter fun n =>
    cardamomRoot j n ≠ cardamomRoot j (9*n-1) ∧
    (cardamomRoot j n = a ∨ cardamomRoot j (9*n-1) = a)

noncomputable def cardamomClasses (L j : ℕ) :=
  (range (2^L)).filter fun a =>
    a ≠ cardamomRoot j 1 ∧ (cardamomCalls L j a).Nonempty

lemma cardamom_call : n ∈ cardamomCalls L j a ↔
    0 < n ∧ 9*n ≤ 2^L ∧ cardamomRoot j n ≠ cardamomRoot j (9*n-1) ∧
    (cardamomRoot j n = a ∨ cardamomRoot j (9*n-1) = a) := by
  simp only [cardamomCalls,mem_filter,mem_Icc]
  omega

lemma cardamom_two (h : 9 ≤ 2^L) : 2 ≤ L := by
  by_contra! p
  have t := Nat.pow_le_pow_right (n:=2) (by decide) p.le
  norm_num at t
  omega

lemma cardamom_nine (s : L ≤ j) (p : 0 < n) (h : 9*n ≤ 2^L) :
    cardamomRoot j (4*n-1) = cardamomRoot j (9*n-1) := by
  have w := Nat.pow_le_pow_right (n:=2) (by decide) s
  have f := cardamom_segment (x:=4*n-1) (j:=j) (by omega)
    ((cardamom_two (L:=L) (by omega)).trans s)
  rw [shortcutIterate_two_four_mul_sub_one] at f
  exact cardamom_eq f

lemma cardamom_incident (s : L ≤ j) (v : n ∈ cardamomCalls L j a) :
    0 < a ∧ cardamomRoot j a = a ∧ a+1 ≤ 4*n := by
  obtain ⟨p,h,_,l|l⟩ := cardamom_call.mp v
  · subst a
    have := cardamom_self j n
    exact ⟨(cardamom_pos (cardamom_true j n)).mp p,cardamom_fixed ..,by omega⟩
  rw [← cardamom_nine s p h] at l
  subst a
  have := cardamom_self j (4*n-1)
  exact ⟨(cardamom_pos (cardamom_true j _)).mp (by omega),cardamom_fixed ..,by omega⟩

lemma cardamom_before (s : L ≤ j) (v : n ∈ cardamomCalls L j a) : a < 2^L := by
  have := (cardamom_incident s v).2.2
  have := (cardamom_call.mp v).2.1
  omega

end CollatzConjecture.Ceiling.CallerMinimumCharge

namespace CollatzConjecture.Ceiling.CallerMinimumCharge
open Finset Filter Topology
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

lemma cardamom_shape (b : 2 ≤ j) (u : a < 2^j) (l : 1 < a) (p : cardamomRoot j a = a) :
    4*((a+1)/4) = a+1 := by
  have v := cardamom_le (cardamom_segment u (i:=1) (by omega))
  have w := cardamom_le (cardamom_segment u b)
  rw [p,Function.iterate_one] at v
  rw [p,Function.iterate_succ_apply',Function.iterate_one] at w
  by_cases h : a % 2 = 0
  · rw [shortcutStep_of_mod_two_eq_zero h] at v
    omega
  rw [shortcutStep_of_mod_two_eq_one (n:=a) (by omega)] at w
  by_cases t : (3*a+1)/2 % 2 = 0
  · rw [shortcutStep_of_mod_two_eq_zero t] at w
    omega
  omega

lemma cardamom_first (s : L ≤ j) (l : 1 < a) (p : cardamomRoot j a = a)
    (u : 9*(a+1) ≤ 4*2^L) :
    (a+1)/4 ∈ cardamomCalls L j a ∧ 4*((a+1)/4) = a+1 := by
  have b : 2 ≤ L := by
    by_contra! e
    have := Nat.pow_le_pow_right (n:=2) (by decide) e.le
    norm_num at this
    omega
  have t := Nat.pow_le_pow_right (n:=2) (by decide) s
  have h := cardamom_shape (b.trans s) (by omega) l p
  have v := cardamom_nine s (n:=(a+1)/4) (by omega) (by omega)
  rw [h,Nat.add_sub_cancel,p] at v
  have := cardamom_self j ((a+1)/4)
  exact ⟨cardamom_call.mpr ⟨by omega,by omega,by omega,Or.inr v.symm⟩,h⟩

theorem cardamom_spec (s : L ≤ j) :
    a ∈ cardamomClasses L j ↔
      1 < a ∧ cardamomRoot j a = a ∧ 9*(a+1) ≤ 4*2^L := by
  simp only [cardamomClasses,mem_filter,cardamom_one,mem_range]
  constructor
  · rintro ⟨_,m,n,e⟩
    obtain ⟨v,p,t⟩ := cardamom_incident s e
    have := (cardamom_call.mp e).2.1
    exact ⟨by omega,p,by omega⟩
  rintro ⟨l,p,u⟩
  exact ⟨by omega,by omega,_,(cardamom_first s l p u).1⟩

end CollatzConjecture.Ceiling.CallerMinimumCharge

namespace CollatzConjecture.Ceiling.CallerMinimumCharge
open Finset Filter Topology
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

/-- The actual charge by smallest incident eligible nonloop. -/
noncomputable def cardamomWeight (L j a : ℕ) : ℝ :=
  if v : (cardamomCalls L j a).Nonempty then 1 / ((cardamomCalls L j a).min' v : ℝ)
  else 0

noncomputable def cardamomC (L j : ℕ) : ℝ :=
  ∑ a ∈ cardamomClasses L j, cardamomWeight L j a

noncomputable def cardamomFee (a : ℕ) : ℝ := 4 / ((a:ℝ)+1)

theorem cardamom_min (s : L ≤ j) (h : a ∈ cardamomClasses L j)
    (v : (cardamomCalls L j a).Nonempty) :
    4*((cardamomCalls L j a).min' v) = a+1 := by
  obtain ⟨l,p,u⟩ := (cardamom_spec s).mp h
  obtain ⟨g,b⟩ := cardamom_first s l p u
  have t := min'_le (cardamomCalls L j a) _ g
  have r := (cardamom_incident s (min'_mem _ v)).2.2
  omega

theorem cardamom_cost (s : L ≤ j) (h : a ∈ cardamomClasses L j) :
    cardamomWeight L j a = cardamomFee a := by
  have v := (mem_filter.mp h).2.2
  have u : (4:ℝ)*((cardamomCalls L j a).min' v : ℝ) = (a:ℝ)+1 := by
    exact_mod_cast cardamom_min s h v
  rw [cardamomWeight,dite_eq_left v,cardamomFee,← u,← div_div]
  norm_num

theorem cardamom_sum (s : L ≤ j) :
    cardamomC L j = ∑ a ∈ cardamomClasses L j, cardamomFee a :=
  sum_congr rfl fun _ h => cardamom_cost s h

theorem cardamom_formula (s : L ≤ j) :
    cardamomC L j = ∑ a ∈ (range (2^L)).filter (fun a =>
      1 < a ∧ cardamomRoot j a = a ∧ 9*(a+1) ≤ 4*2^L), 4/((a:ℝ)+1) := by
  rw [cardamom_sum s]
  apply sum_congr _ fun _ _ => rfl
  ext a
  rw [cardamom_spec s,mem_filter,mem_range]
  omega

lemma cardamom_decrease (s : L ≤ k) (t : k ≤ j) :
    cardamomClasses L j ⊆ cardamomClasses L k := by
  intro a m
  obtain ⟨l,p,u⟩ := (cardamom_spec (s.trans t)).mp m
  exact (cardamom_spec s).mpr ⟨l,cardamom_low t p,u⟩

lemma cardamom_increase (s : L ≤ k) (t : k ≤ j) :
    cardamomClasses L j ⊆ cardamomClasses k j := by
  intro a m
  obtain ⟨l,p,u⟩ := (cardamom_spec (s.trans t)).mp m
  have := Nat.pow_le_pow_right (n:=2) (by decide) s
  exact (cardamom_spec t).mpr ⟨l,p,by omega⟩

/-- Keeping the opening fixed, each minimum that finds any smaller
member in its class pays its full old charge. -/
theorem cardamom_saving (s : L ≤ k) (t : k ≤ j) :
    cardamomC L k - cardamomC L j =
      ∑ a ∈ (cardamomClasses L k).filter (fun a => cardamomRoot j a < a), cardamomFee a := by
  rw [cardamom_sum s,cardamom_sum (s.trans t),sub_eq_iff_eq_add]
  have r : (cardamomClasses L k).filter (fun a => cardamomRoot j a < a) =
      cardamomClasses L k \ cardamomClasses L j := by
    ext a
    rw [mem_filter,Finset.mem_sdiff,cardamom_spec s,cardamom_spec (s.trans t)]
    have := cardamom_self j a
    omega
  rw [r,sum_sdiff (cardamom_decrease s t)]

end CollatzConjecture.Ceiling.CallerMinimumCharge

namespace CollatzConjecture.Ceiling.CallerMinimumCharge
open Finset Filter Topology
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

/-- Connectivity of free-class labels after processing all earlier
callers in increasing order. When n is eligible all of them are. -/
def CardamomOld (j n : ℕ) := Relation.EqvGen (fun u v =>
  ∃ m : ℕ, 0 < m ∧ m < n ∧ cardamomRoot j m = u ∧ cardamomRoot j (9*m-1) = v)

lemma cardamom_old_equiv (j n : ℕ) : Equivalence (CardamomOld j n) :=
  Relation.EqvGen.is_equivalence _

lemma cardamom_order (h : 9*n ≤ 2^j) (l : 0 < a) (v : a < 4*n-1)
    (p : cardamomRoot j a = a) : CardamomOld j n a 1 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases b : a=1
    · subst a
      exact (cardamom_old_equiv j n).refl _
    obtain ⟨_,w⟩ := cardamom_first (j:=j) (L:=j) le_rfl (a:=a) (by omega) p (by omega)
    let m := (a+1)/4
    change 4*m=a+1 at w
    have e := cardamom_nine (L:=j) (j:=j) le_rfl (n:=m) (by omega) (by omega)
    rw [w,Nat.add_sub_cancel,p] at e
    have u : CardamomOld j n (cardamomRoot j m) a :=
      Relation.EqvGen.rel _ _ ⟨m,by omega,by omega,rfl,e.symm⟩
    have := cardamom_self j m
    have t := (cardamom_pos (cardamom_true j m)).mp (by omega)
    exact (cardamom_old_equiv j n).trans ((cardamom_old_equiv j n).symm u)
      (ih _ (by omega) t (by omega) (cardamom_fixed j m))

lemma cardamom_isolated (h : 9*n ≤ 2^j) (e : CardamomOld j n x y) :
    x < 4*n-1 ↔ y < 4*n-1 := by
  induction e with
  | rel x y m =>
    obtain ⟨d,l,v,rfl,rfl⟩ := m
    rw [← cardamom_nine (L:=j) le_rfl l (show 9*d ≤ 2^j by omega)]
    have := cardamom_self j d
    have := cardamom_self j (4*d-1)
    omega
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih g => exact ih.trans g

def CardamomPivot (j n : ℕ) :=
  ¬ CardamomOld j n (cardamomRoot j n) (cardamomRoot j (9*n-1))

theorem cardamom_pivot (p : 0 < n) (h : 9*n ≤ 2^j) :
    CardamomPivot j n ↔ cardamomRoot j (4*n-1) = 4*n-1 := by
  rw [CardamomPivot,← cardamom_nine (L:=j) le_rfl p h]
  have u := cardamom_self j n
  constructor
  · intro f
    by_contra b
    have := cardamom_self j (4*n-1)
    have l := cardamom_order h ((cardamom_pos (cardamom_true j n)).mp p)
      (by omega) (cardamom_fixed j n)
    have t := cardamom_order h ((cardamom_pos (cardamom_true j (4*n-1))).mp (by omega))
      (by omega) (cardamom_fixed j (4*n-1))
    exact f ((cardamom_old_equiv j n).trans l ((cardamom_old_equiv j n).symm t))
  intro e t
  have := (cardamom_isolated h t).mp (by omega)
  omega

end CollatzConjecture.Ceiling.CallerMinimumCharge

namespace CollatzConjecture.Ceiling.CallerMinimumCharge
open Finset Filter Topology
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

noncomputable def cardamomPivots (L j : ℕ) :=
  (Icc 1 (2^L/9)).filter (CardamomPivot j)

lemma cardamom_pivots (s : L ≤ j) :
    n ∈ cardamomPivots L j ↔
      0 < n ∧ 9*n ≤ 2^L ∧ cardamomRoot j (4*n-1) = 4*n-1 := by
  rw [cardamomPivots,mem_filter,mem_Icc]
  have g := Nat.pow_le_pow_right (n:=2) (by decide) s
  constructor
  · rintro ⟨⟨p,h⟩,v⟩
    exact ⟨p,by omega,(cardamom_pivot p (by omega)).mp v⟩
  rintro ⟨p,h,v⟩
  exact ⟨⟨p,by omega⟩,(cardamom_pivot p (by omega)).mpr v⟩

lemma cardamom_survive (s : L ≤ j) :
    cardamomPivots L j ⊆ cardamomPivots L L := by
  intro n h
  obtain ⟨p,v,e⟩ := (cardamom_pivots s).mp h
  exact (cardamom_pivots le_rfl).mpr ⟨p,v,cardamom_low s e⟩

/-- For increasing caller order, the component upper bound is attained
at every closing resolution, simultaneously for every earlier opening. -/
theorem cardamom_equal (s : L ≤ j) :
    ∑ n ∈ cardamomPivots L j, 1/(n:ℝ) = cardamomC L j := by
  rw [cardamom_sum s]
  apply sum_bij (fun n _ => 4*n-1)
  · intro n h
    obtain ⟨p,v,e⟩ := (cardamom_pivots s).mp h
    exact (cardamom_spec s).mpr ⟨by omega,e,by omega⟩
  · intro n h m w l
    have := ((cardamom_pivots s).mp h).1
    have := ((cardamom_pivots s).mp w).1
    omega
  · intro a h
    obtain ⟨l,p,u⟩ := (cardamom_spec s).mp h
    have e := (cardamom_first s l p u).2
    have b : 4*((a+1)/4)-1 = a := by omega
    exact ⟨(a+1)/4,(cardamom_pivots s).mpr ⟨by omega,by omega,by rw [b,p]⟩,b⟩
  intro n h
  have p := ((cardamom_pivots s).mp h).1
  have t : ((4*n-1:ℕ):ℝ)+1 = 4*(n:ℝ) := by
    exact_mod_cast (show 4*n-1+1=4*n by omega)
  rw [cardamomFee,t,← div_div]
  norm_num

end CollatzConjecture.Ceiling.CallerMinimumCharge
