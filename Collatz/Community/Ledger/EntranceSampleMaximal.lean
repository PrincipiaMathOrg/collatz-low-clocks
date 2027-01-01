import Collatz.Community.Ledger.LinearEntranceLimits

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
# All sample sizes and all labels, with an explicit inverse hypothesis

This formalizes n-85ba10cc0a. It builds on the paper argument
of Alfred Rossi (35de41e5 in general) using the retained inverse
word estimates of Matthew Hart (n-9e47fd45b3).

BengalineFloor C, the one analytic hypothesis here, is a finite
ordinary inverse bound. For every odd positive unit u <= R there
are at least R/(C*u) starts visiting u inside [1,R]. This differs
from the asymptotic first-entry bound of UniformLandingFloor.
The paper input is NOT proved in this file.

Unconditionally, bengaline_select associates to the small odd
unit payers at least as many new odd units within a factor 22
that are pairwise incomparable even for unrestricted reach.
bengaline_packing sums their disjoint ordinary cones.

Under the stated hypothesis, fix one graph [1,N] and let L_z(H)
be payments through H. For H <= R <= N, organza_maximal gives

  L_z(H)/H <= 1648 C (L_z(R)+1_E(z)L_(4z)(R))/R.

The exception E consists of active interior rows z = 1 mod 9,
where the odd parent is a multiple of 3. organza_four checks
the cycle step. The proof restores even and nonunit starts
by two halving recurrences.

organza_maxima bounds the sum of L_z(f z)/f z over ALL z by
3296 C for any choice of individual sample sizes f z <= R.
This is one-sided and does not imply decay of a single label.
-/

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

/-- The ceiling is N, and the number of sampled starts can
be any H no larger than N. -/
noncomputable def bengalineBox (N H z : ℕ) :=
  population (fun x => 0 < velvetAt N x z) H

lemma bengaline_mem :
    x ∈ bengalineBox N H z ↔ x ∈ Icc 1 H ∧ 0 < velvetAt N x z := mem_filter

lemma bengaline_monotone (h : H ≤ R) : bengalineBox N H z ⊆ bengalineBox N R z := by
  intro x m
  obtain ⟨p,q⟩ := bengaline_mem.mp m
  exact bengaline_mem.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp p).1,(mem_Icc.mp p).2.trans h⟩,q⟩

lemma bengaline_paid (v : 0 < velvetAt N x z) : 1 ≤ velvetAt N x z := by
  have t := velvet_live v
  apply le_trans _ (le_max_left _ _)
  rw [velvet_read]
  by_cases a : z ∈ path N x
  · rw [marked a] at t ⊢
    have d : 1 < (incoming (path N x) z).card := by exact_mod_cast t
    have e : (2:ℝ) ≤ (incoming (path N x) z).card := by exact_mod_cast d
    linarith
  rw [Frontier.unmarked a] at t ⊢
  rw [sub_zero]
  exact_mod_cast Nat.cast_pos.mp t

theorem bengaline_count (a : H ≤ N) (z : ℕ) :
    ginghamBill H N z = ((bengalineBox N H z).card:ℝ) := by
  rw [velvet_column,← taffeta_marker (show bengalineBox N H z ⊆ Icc 1 H from filter_subset ..)]
  refine sum_congr rfl fun x u => ?_
  by_cases t : 0 < velvetAt N x z
  · rw [marked (bengaline_mem.mpr ⟨u,t⟩)]
    obtain ⟨i,f,e⟩ := taffeta_parent t
    have k : z ∈ ginghamRange N := by
      have := f i le_rfl
      rw [collatzStep] at e
      apply mem_range.mpr
      split at e <;> omega
    have g := velvet_once ((mem_Icc.mp u).2.trans a) (singleton_subset_iff.mpr k)
    rw [sum_singleton] at g
    exact le_antisymm g (bengaline_paid t)
  rw [Frontier.unmarked (fun m => t (bengaline_mem.mp m).2)]
  exact le_antisymm (le_of_not_gt t) (velvet_nonneg ..)

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma bengaline_ancestor (q : 0 < velvetAt N y z) (v : Inside N x y) :
    0 < velvetAt N x z := by
  have b : incoming (path N y) z ⊆ incoming (path N x) z := by
    intro u m
    obtain ⟨t,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_path.mpr (v.trans (mem_path.mp t)),e⟩
  have e : mark (path N x) z = mark (path N y) z := by
    by_cases h : z ≤ N
    · have a : z ∈ core N y y := by
        by_contra r
        simp [velvetAt,net_out h r] at q
      have u := (mem_core.mp a).1
      rw [marked (mem_path.mpr (v.trans u)),marked (mem_path.mpr u)]
    rw [Frontier.unmarked (fun a => h (inside_end (mem_path.mp a))),
      Frontier.unmarked (fun a => h (inside_end (mem_path.mp a)))]
  rw [velvetAt,velvet_read,e]
  exact lt_max_of_lt_left (sub_pos.mpr ((velvet_live q).trans_le
    (Nat.cast_le.mpr (card_le_card b))))

lemma bengaline_tail (t : 0 < velvetAt N x z) (p : x ≤ N)
    (d : collatzStep x ≤ N) (e : collatzStep x ≠ z) :
    0 < velvetAt N (collatzStep x) z := by
  apply velvet_inherit t (Inside.step p d)
  intro u m
  obtain ⟨h,a⟩ := mem_filter.mp m
  obtain ⟨i,rfl,b⟩ := mem_path.mp h
  cases i with
  | zero => exact False.elim (e a)
  | succ i =>
    have g : Inside N (collatzStep x) (collatzStep^[i+1] x) :=
      suffix_inside (by omega : 1 ≤ i+1) b
    exact mem_filter.mpr ⟨mem_path.mpr g,a⟩

/-- Finite ordinary inverse bound. The ceiling *and* the
sample limit in this analytic input are Y. -/
def BengalineFloor (C : ℝ) :=
  1 ≤ C ∧ ∀ Y y : ℕ, y ≤ Y → Odd y → ¬3 ∣ y →
    (Y:ℝ) ≤ C*y*((population (fun x => Inside Y x y) Y).card:ℝ)

noncomputable def bengalineUnits (N H z : ℕ) :=
  (bengalineBox N H z).filter (fun x => Odd x ∧ ¬3 ∣ x)

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

/-- Every selected child has its next odd vertex in A. The
first return to S is read only after reaching A. -/
def BengalineNext (S A : Finset ℕ) :=
  ∀ x ∈ S, Odd x ∧ ∃ d, 0 < d ∧ collatzStep^[d] x ∈ A ∧
    ∀ j, 0 < j → j < d → ¬Odd (collatzStep^[j] x)

noncomputable def bengalineFirst (S : Finset ℕ) (x : ℕ) :=
  if h : ∃ t, collatzStep^[t] x ∈ S then collatzStep^[Nat.find h] x else 0

lemma bengaline_return (g : BengalineNext S A) (b : x ∈ S) (p : 0 < i)
    (u : collatzStep^[i] x ∈ S) :
    collatzStep^[i] x ∈ A.image (bengalineFirst S) := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    obtain ⟨_,d,v,t,a⟩ := g x b
    have l : d ≤ i := le_of_not_gt fun h => a i p h (g _ u).1
    let y := collatzStep^[d] x
    have e : collatzStep^[i-d] y = collatzStep^[i] x := by
      unfold y
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]
    have w : ∃ j, collatzStep^[j] y ∈ S := ⟨i-d,e.symm ▸ u⟩
    have q : Nat.find w ≤ i-d := Nat.find_min' w (e.symm ▸ u)
    rcases lt_or_eq_of_le q with h|h
    · have r : 0 < i-d-Nat.find w := by omega
      have m : collatzStep^[i-d-Nat.find w] (collatzStep^[Nat.find w] y) = collatzStep^[i] x := by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel q,e]
      exact m ▸ ih _ (by omega) (Nat.find_spec w) r (m.symm ▸ u)
    refine mem_image.mpr ⟨y,t,?_⟩
    rw [bengalineFirst,dite_eq_left w,h,e]

noncomputable def bengalineTips (S A : Finset ℕ) := S \ A.image (bengalineFirst S)

lemma bengaline_tips (g : BengalineNext S A) (t : x ∈ bengalineTips S A)
    (v : y ∈ bengalineTips S A) (q : reachesTarget y x) : x = y := by
  obtain ⟨i,rfl⟩ := q
  rcases Nat.eq_zero_or_pos i with a|a
  · rw [a,Function.iterate_zero_apply]
  exact False.elim ((mem_sdiff.mp v).2 (bengaline_return g (mem_sdiff.mp t).1 a (mem_sdiff.mp v).1))

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

def BengalineChild (u x : ℕ) :=
  Odd x ∧ ¬3 ∣ x ∧ ∃ i ≤ 6, 3*x+1 = 2^i*u

noncomputable def bengalineChildren (u : ℕ) :=
  (Icc 1 (22*u)).filter (BengalineChild u)

lemma bengaline_cover (o : Odd x) (t : 3*x+1 = 2^i*u) (a : i ≤ 6) (p : ¬3 ∣ x) :
    x ∈ bengalineChildren u := by
  have v := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) a)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨o.pos,by norm_num at v;omega⟩,o,p,i,a,t⟩

lemma bengaline_two (d : ¬3 ∣ u) : 2 ≤ (bengalineChildren u).card := by
  have f : ∃ i ≤ 2, 1 ≤ i ∧ 2^i*u % 3 = 1 := by
    by_cases h : u % 3 = 1
    · exact ⟨2,le_rfl,by decide,by norm_num;omega⟩
    exact ⟨1,by decide,le_rfl,by norm_num;omega⟩
  obtain ⟨i,a,b,h⟩ := f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  change 2^(j+1)*u % 3 = 1 at h
  let x := (2^(j+1)*u-1)/3
  have o : Odd x := by
    unfold x
    rw [pow_succ',mul_assoc]
    rw [pow_succ',mul_assoc] at h
    exact Nat.odd_iff.mpr (by omega)
  have e : 3*x+1=2^(j+1)*u := by unfold x;omega
  have p := bengaline_cover o e (by omega : j+1≤6)
  have q := bengaline_cover (show Odd (4*x+1) from Nat.odd_iff.mpr (by omega))
    (show 3*(4*x+1)+1 = 2^(j+1+2)*u by rw [pow_add];linarith only [e]) (by omega)
  have g := bengaline_cover (show Odd (16*x+5) from Nat.odd_iff.mpr (by omega))
    (show 3*(16*x+5)+1 = 2^(j+1+4)*u by rw [pow_add];linarith only [e]) (by omega)
  apply one_lt_card.mpr
  by_cases c : 3 ∣ x
  · exact ⟨_,q (by omega),_,g (by omega),by omega⟩
  by_cases r : 3 ∣ 4*x+1
  · exact ⟨_,p c,_,g (by omega),by omega⟩
  exact ⟨_,p c,_,q r,by omega⟩

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma bengaline_even (x : ℕ) : collatzStep (2*x) = x := by simp [collatzStep]

lemma bengaline_halve (p : j ≤ i) :
    collatzStep^[j] (2^i*u) = 2^(i-j)*u := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,bengaline_even,
      ih (by omega),Nat.succ_sub_succ_eq_sub]

lemma bengaline_chain (o : Odd x) (t : 3*x+1 = 2^i*u) :
    collatzStep^[i+1] x = u ∧ (∀ j, 0 < j → j < i+1 → ¬ Odd (collatzStep^[j] x)) ∧
    Inside (2^i*u) x u := by
  have b : collatzStep x = 2^i*u := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),t]
  have e : collatzStep^[i+1] x = u := by
    rw [Function.iterate_succ_apply,b,bengaline_halve le_rfl,Nat.sub_self,pow_zero,one_mul]
  refine ⟨e,?_,i+1,e,?_⟩
  · rintro (_|j) p h
    · omega
    rw [Function.iterate_succ_apply,b,bengaline_halve (by omega)]
    obtain ⟨a,u₀⟩ := Nat.exists_eq_succ_of_ne_zero (show i-j ≠ 0 by omega)
    rw [u₀,pow_succ',mul_assoc]
    exact Nat.not_odd_iff_even.mpr (even_two_mul _)
  rintro (_|j) p
  · simp only [Function.iterate_zero_apply];omega
  rw [Function.iterate_succ_apply,b,bengaline_halve (by omega)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

lemma bengaline_unique (o : Odd u) (b : Odd v)
    (p : x ∈ bengalineChildren u) (q : x ∈ bengalineChildren v) : u=v := by
  obtain ⟨a,_,i,_,e⟩ := (mem_filter.mp p).2
  obtain ⟨_,_,j,_,f⟩ := (mem_filter.mp q).2
  obtain ⟨g,y,_⟩ := bengaline_chain a e
  obtain ⟨h,z,_⟩ := bengaline_chain a f
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (z (i+1) (by omega) (by omega) (g.symm ▸ o))
  · subst j;exact g.symm.trans h
  exact False.elim (y (j+1) (by omega) (by omega) (h.symm ▸ b))

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma bengaline_sub (m : u ∈ bengalineUnits N H z) :
    u ≤ H ∧ 0 < velvetAt N u z ∧ Odd u ∧ ¬3 ∣ u :=
  let v := mem_filter.mp m
  let a := bengaline_mem.mp v.1
  ⟨(mem_Icc.mp a.1).2,a.2,v.2⟩

lemma bengaline_expand (a : 64*H ≤ N) (b : u ∈ bengalineUnits N H z)
    (t : x ∈ bengalineChildren u) : x ∈ bengalineUnits N (22*H) z := by
  obtain ⟨l,p,_⟩ := bengaline_sub b
  obtain ⟨m,o,q,i,e,r⟩ := mem_filter.mp t
  have v := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) e) l
  have d := (bengaline_chain o r).2.2.mono
    (v.trans (by norm_num;exact a))
  exact mem_filter.mpr ⟨bengaline_mem.mpr ⟨mem_Icc.mpr
    ⟨o.pos,(mem_Icc.mp m).2.trans (Nat.mul_le_mul_left 22 l)⟩,bengaline_ancestor p d⟩,o,q⟩

/-- At least as many pairwise incomparable unit payers occur
within a factor 22 as the number of original unit payers. -/
theorem bengaline_select (a : 64*H ≤ N) (z : ℕ) :
    ∃ T : Finset ℕ, T ⊆ bengalineUnits N (22*H) z ∧
      (bengalineUnits N H z).card ≤ T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, reachesTarget y x → x=y := by
  let A := bengalineUnits N H z
  let S := A.biUnion bengalineChildren
  have w : BengalineNext S A := by
    intro x m
    obtain ⟨u,b,t⟩ := mem_biUnion.mp m
    obtain ⟨o,_,i,_,e⟩ := (mem_filter.mp t).2
    obtain ⟨d,y,_⟩ := bengaline_chain o e
    exact ⟨o,i+1,by omega,d.symm ▸ b,y⟩
  have v : A.card*2 ≤ S.card := by
    have d : Set.PairwiseDisjoint (A: Set ℕ) bengalineChildren := by
      intro u p y q h
      exact disjoint_left.mpr fun x m n => h (bengaline_unique
        (bengaline_sub p).2.2.1 (bengaline_sub q).2.2.1 m n)
    rw [show S=A.biUnion bengalineChildren from rfl,card_biUnion d]
    simpa using sum_le_sum (s:=A) fun u p => bengaline_two (bengaline_sub p).2.2.2
  refine ⟨bengalineTips S A,?_,?_,fun _ p _ q e => bengaline_tips w p q e⟩
  · intro x m
    obtain ⟨u,b,t⟩ := mem_biUnion.mp (mem_sdiff.mp m).1
    exact bengaline_expand a b t
  have e := card_sdiff_add_card_inter S (A.image (bengalineFirst S))
  have g : (S ∩ A.image (bengalineFirst S)).card ≤ A.card :=
    (card_le_card inter_subset_right).trans card_image_le
  change A.card ≤ (S \ A.image (bengalineFirst S)).card
  omega

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

noncomputable def bengalineCone (R u : ℕ) :=
  population (fun x => Inside R x u) R

lemma bengaline_cone (c : R ≤ N) (t : 0 < velvetAt N u z) :
    bengalineCone R u ⊆ bengalineBox N R z := by
  intro x m
  obtain ⟨b,v⟩ := crest_pop.mp m
  exact bengaline_mem.mpr ⟨b,bengaline_ancestor t (Inside.mono v c)⟩

lemma bengaline_packing (c : R ≤ N) (w : S ⊆ bengalineUnits N H z)
    (d : ∀ x ∈ S, ∀ y ∈ S, reachesTarget y x → x=y) :
    ∑ u ∈ S, (bengalineCone R u).card ≤ (bengalineBox N R z).card := by
  have v : Set.PairwiseDisjoint (S : Set ℕ) (bengalineCone R) := by
    intro x p y q b
    refine disjoint_left.mpr fun i a h => b ?_
    rcases inside_order (crest_pop.mp a).2 (crest_pop.mp h).2 with e|e
    · obtain ⟨s,t,_⟩ := e
      exact d x p y q ⟨s,t⟩
    obtain ⟨s,t,_⟩ := e
    exact (d y q x p ⟨s,t⟩).symm
  rw [← card_biUnion v]
  apply card_le_card
  intro x m
  obtain ⟨u,t,g⟩ := mem_biUnion.mp m
  exact bengaline_cone c (bengaline_sub (w t)).2.1 g

lemma bengaline_total (p : BengalineFloor C) (k : H ≤ R) (c : R ≤ N)
    (w : S ⊆ bengalineUnits N H z)
    (d : ∀ x ∈ S, ∀ y ∈ S, reachesTarget y x → x=y) :
    (S.card:ℝ)*R ≤ C*H*(bengalineBox N R z).card := by
  have f : 0 ≤ C := zero_le_one.trans p.1
  calc
    _ = ∑ _u ∈ S, (R:ℝ) := by simp
    _ ≤ ∑ u ∈ S, C*H*(bengalineCone R u).card := by
      refine sum_le_sum fun u t => ?_
      obtain ⟨l,_,o,q⟩ := bengaline_sub (w t)
      exact (p.2 _ _ (l.trans k) o q).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) f)
          (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast bengaline_packing c w d) (by positivity)

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

/-- The antichain and the packing are unconditional. To get
growth from H to R, the only external assumption is the
one-target finite ordinary in-box lower bound. -/
theorem bengaline_units (p : BengalineFloor C) (h : H ≤ R) (c : R ≤ N) (z : ℕ) :
    ((bengalineUnits N H z).card:ℝ)*R ≤ 64*C*H*(bengalineBox N R z).card := by
  have f : 0 ≤ C := zero_le_one.trans p.1
  rcases le_total (64*H) R with a|a
  · obtain ⟨S,u,w,d⟩ := bengaline_select (a.trans c) z
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr w) (Nat.cast_nonneg (α:=ℝ) R)).trans ?_
    have e := bengaline_total p (by omega : 22*H ≤ R) c u d
    push_cast at e
    exact e.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_nonneg f (Nat.cast_nonneg (α:=ℝ) H)]) (Nat.cast_nonneg _))
  have g : (bengalineUnits N H z).card ≤ (bengalineBox N R z).card :=
    card_le_card ((filter_subset ..).trans (bengaline_monotone h))
  have e : (R:ℝ) ≤ 64*C*H := by
    refine (show (R:ℝ) ≤ 64*H by exact_mod_cast a).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) p.1) (by positivity)
  rw [mul_comm _ ((bengalineBox ..).card:ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr g) e (by positivity) (by positivity)

lemma bengaline_individual (p : BengalineFloor C) (c : R ≤ N)
    (u : x ≤ R) (o : Odd x) (q : ¬3 ∣ x) (a : 0 < velvetAt N x z) :
    (R:ℝ) ≤ C*x*(bengalineBox N R z).card := by
  have f : 0 ≤ C := zero_le_one.trans p.1
  exact (p.2 _ _ u o q).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (bengaline_cone c a))) (by positivity))

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma organza_mark (a : R ≤ N) (t : Inside N x y) :
    ((bengalineCone R x).card:ℝ) ≤ visits R N y := by
  have v : bengalineCone R x ⊆ Icc 1 R := filter_subset ..
  rw [← taffeta_marker v]
  refine sum_le_sum fun u _ => ?_
  by_cases q : u ∈ bengalineCone R x
  · have g := ((Inside.mono (crest_pop.mp q).2 a).trans t)
    rw [marked q,marked (mem_path.mpr g)]
  rw [Frontier.unmarked q]
  exact taffeta_nn ..

lemma organza_input (p : BengalineFloor C) (a : R ≤ N)
    (l : x ≤ R) (o : Odd x) (q : ¬3 ∣ x) (t : Inside N x y) (d : x ≤ b) :
    (R:ℝ) ≤ C*b*visits R N y := by
  have f : 0 ≤ C := zero_le_one.trans p.1
  apply (p.2 _ _ l o q).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) f)
    (organza_mark a t) (Nat.cast_nonneg _) (by positivity)

lemma organza_even (p : BengalineFloor C) (a : R ≤ N)
    (k : 16*(3*m+1) ≤ R) :
    (R:ℝ) ≤ C*(6*(3*m+1):ℕ)*visits R N (2*(3*m+1)) := by
  by_cases v : 3 ∣ 4*m+1
  · have o : Odd (16*m+5) := Nat.odd_iff.mpr (by omega)
    have t := (bengaline_chain o (show 3*(16*m+5)+1 = 2^3*(2*(3*m+1)) by ring)).2.2
    exact organza_input p a (by omega) o (by omega) (t.mono (by norm_num;omega)) (by omega)
  have o : Odd (4*m+1) := Nat.odd_iff.mpr (by omega)
  have t := (bengaline_chain o (show 3*(4*m+1)+1 = 2^1*(2*(3*m+1)) by ring)).2.2
  exact organza_input p a (by omega) o v (t.mono (by norm_num;omega)) (by omega)

lemma organza_unit (p : BengalineFloor C) (a : R ≤ N)
    (k : 16*(3*m+1) ≤ R) (o : Odd m) (q : ¬3 ∣ m) (b : TarnBack N (3*m+1)) :
    (R:ℝ) ≤ C*(6*(3*m+1):ℕ)*ginghamBill R N (3*m+1) := by
  rw [gingham_linear R N o]
  rcases gingham_back R (by omega) b o with v|v
  · rw [v,add_sub_cancel_left,max_eq_left (visits_nonneg ..)]
    exact organza_even p a k
  rw [v,add_sub_cancel_right,max_eq_left (visits_nonneg ..)]
  exact organza_input p a (by omega) o q (Inside.refl (by omega)) (by omega)

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma organza_preserve (p : ¬3 ∣ x) (t : ℕ) : ¬3 ∣ collatzStep^[t] x := by
  induction t with
  | zero => exact p
  | succ t ih =>
    simp only [Function.iterate_succ_apply',collatzStep,Nat.even_iff]
    split <;> omega

/-- If the odd parent is a multiple of 3 then the two doubled
vertices remain on the same retained cycle. -/
lemma organza_double (b : TarnBack N (3*m+1)) (q : 3 ∣ m) :
    Inside N (3*m+1) (2*(3*m+1)) := by
  obtain ⟨x,⟨i,rfl,a⟩,e⟩ := b
  have p := organza_preserve (x:=3*m+1) (by omega) i
  have g : collatzStep^[i] (3*m+1) = 2*(3*m+1) := by
    simp only [collatzStep,Nat.even_iff] at e
    split at e <;> omega
  exact ⟨i,g,a⟩

lemma organza_four (b : TarnBack N (3*m+1)) (q : 3 ∣ m) :
    TarnBack N (4*(3*m+1)) := by
  obtain ⟨i,e,p⟩ := organza_double b q
  let z := 3*m+1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show i ≠ 0 from fun d => by rw [d,Function.iterate_zero_apply] at e;omega)
  have f : collatzStep^[i] z = 4*z := by
    change collatzStep^[i+1] z = 2*z at e
    simp only [Function.iterate_succ_apply',collatzStep,Nat.even_iff] at e
    have d : z = 3*m+1 := rfl
    split at e <;> omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show i ≠ 0 from fun d => by rw [d,Function.iterate_zero_apply] at f;unfold z at f;omega)
  have l : Inside N z (collatzStep^[i] z) := ⟨i,rfl,fun _ a => p _ (by omega)⟩
  have k : 4*z ≤ N := f ▸ p (i+1) (by omega)
  have a : Inside N (4*z) z := by
    have h : collatzStep (4*z) = 2*z := by rw [show 4*z=2*(2*z) by omega,bengaline_even]
    have v := Inside.step k (show collatzStep (4*z) ≤ N by rw [h];omega)
    have s := Inside.step (show 2*z ≤ N by omega) (show collatzStep (2*z) ≤ N by rw [bengaline_even];omega)
    rw [h] at v
    rw [bengaline_even] at s
    exact v.trans s
  refine ⟨_,a.trans l,?_⟩
  rwa [Function.iterate_succ_apply'] at f

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

def OrganzaThin (N z : ℕ) := z ≤ N ∧ z%9=1 ∧ 0 < ginghamBill N N z

noncomputable def organzaWeight (N R z : ℕ) :=
  ginghamBill R N z + if OrganzaThin N z then ginghamBill R N (4*z) else 0

lemma organza_main (N R z : ℕ) : ginghamBill R N z ≤ organzaWeight N R z :=
  le_add_of_nonneg_right (ite_nonneg (gingham_nonneg ..) le_rfl)

lemma organza_other (R : ℕ) (g : OrganzaThin N z) :
    ginghamBill R N (4*z) ≤ organzaWeight N R z := by
  rw [organzaWeight,ite_eq_left g]
  exact le_add_of_nonneg_left (gingham_nonneg ..)

lemma organza_nn (N R z : ℕ) : 0 ≤ organzaWeight N R z :=
  (gingham_nonneg ..).trans (organza_main ..)

lemma organza_label (p : BengalineFloor C) (a : R ≤ N) (k : 64*z ≤ R)
    (q : 0 < ginghamBill N N z) :
    (R:ℝ) ≤ 24*C*z*organzaWeight N R z := by
  have v : 0 ≤ C := zero_le_one.trans p.1
  have e : ∃ m, Odd m ∧ z = 3*m+1 := by
    by_contra r
    exact q.ne' (gingham_single N N r).1
  have b : TarnBack N z := by
    by_contra r
    exact q.ne' (gingham_plain N (by omega) r).1
  obtain ⟨m,o,rfl⟩ := e
  by_cases t : 3 ∣ m
  · have g : OrganzaThin N (3*m+1) := ⟨by omega,by omega,q⟩
    have d := organza_four b t
    rw [show 4*(3*m+1) = 3*(4*m+1)+1 by ring] at d
    have f := organza_unit p a (by omega) (show Odd (4*m+1) from Nat.odd_iff.mpr (by omega))
      (by omega) d
    rw [show 3*(4*m+1)+1 = 4*(3*m+1) by ring] at f
    apply f.trans
    exact mul_le_mul (by push_cast;exact le_of_eq (by ring)) (organza_other R g)
      (gingham_nonneg ..) (by positivity)
  have f := organza_unit p a (by omega) o t b
  apply f.trans
  refine mul_le_mul ?_ (organza_main ..) (gingham_nonneg ..) (by positivity)
  push_cast
  linarith only [mul_nonneg v (Nat.cast_nonneg (α:=ℝ) m),v]

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

noncomputable def organzaEnd (N H z : ℕ) :=
  if z ≤ H ∧ 0 < ginghamBill N N z then ({z}:Finset ℕ) else ∅

noncomputable def organzaUnit (N H z : ℕ) := (bengalineBox N H z).filter (fun x => ¬3 ∣ x)
noncomputable def organzaOdd (N H z : ℕ) := (bengalineBox N H z).filter Odd

lemma organza_hit (a : H ≤ N) (t : x ∈ bengalineBox N H z) :
    0 < ginghamBill N N z := by
  rw [bengaline_count le_rfl]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,bengaline_monotone a t⟩)

lemma organza_halves [DecidablePred P] (a : H ≤ N) (b : ∀ u, P (2*u) → P u) :
    ((bengalineBox N H z).filter P).card ≤
    ((bengalineBox N H z).filter (fun x => Odd x ∧ P x)).card +
    (((bengalineBox N (H/2) z).filter P).card + (organzaEnd N H z).card) := by
  let A := (bengalineBox N H z).filter (fun x => Odd x ∧ P x)
  let B := (bengalineBox N (H/2) z).filter P
  have v : (bengalineBox N H z).filter P ⊆
      A ∪ ((B ∪ organzaEnd N H z).image (fun u => 2*u)) := by
    intro x m
    obtain ⟨t,p⟩ := mem_filter.mp m
    rcases Nat.even_or_odd x with e|o
    · obtain ⟨u,rfl⟩ := even_iff_exists_two_mul.mp e
      refine mem_union_right _ (mem_image.mpr ⟨u,?_,rfl⟩)
      obtain ⟨d,q⟩ := bengaline_mem.mp t
      obtain ⟨l,g⟩ := mem_Icc.mp d
      by_cases h : u=z
      · subst u
        exact mem_union_right _ (by rw [organzaEnd,ite_eq_left ⟨by omega,organza_hit a t⟩];simp)
      have f := bengaline_tail q (g.trans a) (by rw [bengaline_even];omega)
        (by rwa [bengaline_even])
      rw [bengaline_even] at f
      exact mem_union_left _ (mem_filter.mpr
        ⟨bengaline_mem.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,f⟩,b u p⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨t,o,p⟩)
  exact (card_le_card v).trans ((card_union_le ..).trans
    (Nat.add_le_add (le_refl _) (card_image_le.trans (card_union_le ..))))

lemma organza_half (a : H ≤ N) (z : ℕ) :
    (bengalineBox N H z).card ≤ (organzaOdd N H z).card +
      ((bengalineBox N (H/2) z).card + (organzaEnd N H z).card) := by
  simpa [organzaOdd] using organza_halves (z:=z) (P:=fun _ => True) a (by simp)

lemma organza_trit (a : H ≤ N) (z : ℕ) :
    (organzaUnit N H z).card ≤ (bengalineUnits N H z).card +
      ((organzaUnit N (H/2) z).card + (organzaEnd N H z).card) :=
  organza_halves (z:=z) (P:=fun x => ¬3 ∣ x) a (fun u => by omega)

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma organza_next (a : 4*H ≤ N) (z : ℕ) :
    (organzaOdd N H z).card ≤ (organzaUnit N (4*H) z).card +
      (organzaEnd N (4*H) z).card := by
  have v : organzaOdd N H z ⊆
      (organzaUnit N (4*H) z ∪ organzaEnd N (4*H) z).image (fun u => (u-1)/3) := by
    intro x m
    obtain ⟨t,o⟩ := mem_filter.mp m
    obtain ⟨d,q⟩ := bengaline_mem.mp t
    obtain ⟨l,g⟩ := mem_Icc.mp d
    refine mem_image.mpr ⟨3*x+1,?_,by omega⟩
    by_cases h : 3*x+1=z
    · subst z
      refine mem_union_right _ ?_
      rw [organzaEnd,ite_eq_left ⟨by omega,organza_hit (by omega) t⟩]
      simp
    have e : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    have f := bengaline_tail q (by omega) (by omega) (by omega)
    rw [e] at f
    exact mem_union_left _ (mem_filter.mpr
      ⟨bengaline_mem.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,f⟩,by omega⟩)
  exact (card_le_card v).trans (card_image_le.trans (card_union_le ..))

lemma organza_cost (p : BengalineFloor C) (a : R ≤ N) (k : 64*H ≤ R) (z : ℕ) :
    ((organzaEnd N H z).card:ℝ)*R ≤ 24*C*H*organzaWeight N R z := by
  have v : 0 ≤ C := zero_le_one.trans p.1
  have t := organza_nn N R z
  rw [organzaEnd]
  split
  · next b =>
      rw [card_singleton,Nat.cast_one,one_mul]
      exact (organza_label p a (by omega) b.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr b.1) (by positivity)) t)
  rw [card_empty,Nat.cast_zero,zero_mul]
  positivity

lemma organza_base (p : BengalineFloor C) (a : R ≤ N) (k : H ≤ R) (z : ℕ) :
    ((bengalineUnits N H z).card:ℝ)*R ≤ 64*C*H*organzaWeight N R z := by
  have v : 0 ≤ C := zero_le_one.trans p.1
  have g := bengaline_units p k a z
  rw [← bengaline_count a] at g
  exact g.trans (mul_le_mul_of_nonneg_left (organza_main ..) (by positivity))

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma organza_add {b i j k : ℕ} (u : b ≤ i + (j+k)) (w : 0 ≤ W)
    (t : (i:ℝ)*R ≤ X*H) (d : (j:ℝ)*R ≤ 2*W*(↑(H/2:ℕ):ℝ))
    (e : (k:ℝ)*R ≤ Z*H) (f : W = X+Z) : (b:ℝ)*R ≤ 2*W*H := by
  have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr u) (Nat.cast_nonneg (α:=ℝ) R)
  push_cast at v
  have l : (2:ℝ)*↑(H/2:ℕ) ≤ H := by exact_mod_cast (show 2*(H/2) ≤ H by omega)
  linarith only [v,t,d,e,mul_le_mul_of_nonneg_left l w,congrArg (fun u : ℝ => u*H) f]

lemma organza_units (p : BengalineFloor C) (a : R ≤ N) (k : 64*H ≤ R) (z : ℕ) :
    ((organzaUnit N H z).card:ℝ)*R ≤ 176*C*H*organzaWeight N R z := by
  have v : 0 ≤ C := zero_le_one.trans p.1
  have t := organza_nn N R z
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    by_cases q : H=0
    · simp [q,organzaUnit,bengalineBox,population]
    have b := organza_trit (by omega : H ≤ N) z
    have d := ih (H/2) (by omega) (by omega)
    have g := organza_base p a (by omega : H ≤ R) z
    have f := organza_cost p a k z
    rw [mul_right_comm _ (H:ℝ)] at g f
    rw [mul_right_comm _ (↑(H/2:ℕ):ℝ),show 176*C=2*(88*C) by ring,mul_assoc 2] at d
    have e := organza_add b (by positivity) g d f (by ring)
    exact e.trans_eq (by ring)

lemma organza_odds (p : BengalineFloor C) (a : R ≤ N) (k : 256*H ≤ R) (z : ℕ) :
    ((organzaOdd N H z).card:ℝ)*R ≤ 800*C*H*organzaWeight N R z := by
  have v := organza_next (by omega : 4*H ≤ N) z
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr v) (Nat.cast_nonneg (α:=ℝ) R)
  have f := organza_units p a (by omega : 64*(4*H) ≤ R) z
  have g := organza_cost p a (by omega : 64*(4*H) ≤ R) z
  push_cast at b f g
  linarith only [b,f,g]

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma organza_all (p : BengalineFloor C) (a : R ≤ N) (k : 256*H ≤ R) (z : ℕ) :
    ((bengalineBox N H z).card:ℝ)*R ≤ 1648*C*H*organzaWeight N R z := by
  have v : 0 ≤ C := zero_le_one.trans p.1
  have t := organza_nn N R z
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    by_cases q : H=0
    · simp [q,bengalineBox,population]
    have b := organza_half (by omega : H ≤ N) z
    have d := ih (H/2) (by omega) (by omega)
    have g := organza_odds p a k z
    have f := organza_cost p a (by omega : 64*H ≤ R) z
    rw [mul_right_comm _ (H:ℝ)] at g f
    rw [mul_right_comm _ (↑(H/2:ℕ):ℝ),show 1648*C=2*(824*C) by ring,mul_assoc 2] at d
    have e := organza_add b (by positivity) g d f (by ring)
    exact e.trans_eq (by ring)

/-- Compare every earlier frequency to one common later sample.
If z is exterior no correction is needed. -/
theorem organza_bound (p : BengalineFloor C) (a : R ≤ N) (h : H ≤ R) (z : ℕ) :
    ginghamBill H N z*R ≤ 1648*C*H*organzaWeight N R z := by
  rw [bengaline_count (h.trans a)]
  rcases le_total (256*H) R with k|k
  · exact organza_all p a k z
  have f : (R:ℝ) ≤ 1648*C*H :=
    (show (R:ℝ) ≤ 256*H by exact_mod_cast k).trans
      (mul_le_mul_of_nonneg_right (by linarith only [p.1]) (Nat.cast_nonneg _))
  have g : ((bengalineBox N H z).card:ℝ) ≤ organzaWeight N R z := by
    refine le_trans ?_ (organza_main ..)
    rw [bengaline_count a]
    exact Nat.cast_le.mpr (card_le_card (bengaline_monotone h))
  rw [mul_comm _ (organzaWeight ..)]
  exact mul_le_mul g f (Nat.cast_nonneg _) (organza_nn ..)

theorem organza_maximal (p : BengalineFloor C) (a : R ≤ N) (h : H ≤ R) (z : ℕ) :
    ginghamBill H N z/H ≤ 1648*C*organzaWeight N R z/R := by
  have t : 0 ≤ C := zero_le_one.trans p.1
  have v := organza_nn N R z
  by_cases e : H=0
  · simp only [e,Nat.cast_zero,div_zero]
    positivity
  have b : 0<R := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm (1648*C)]
  exact organza_bound p a h z

end CollatzConjecture.Ceiling.EntranceSampleMaximal

namespace CollatzConjecture.Ceiling.EntranceSampleMaximal
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits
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

lemma organza_small (p : OrganzaThin N z) : 4*z ≤ N := by
  obtain ⟨k,d,q⟩ := p
  have e : ∃ m, Odd m ∧ z=3*m+1 := by
    by_contra r
    exact q.ne' (gingham_single N N r).1
  have b : TarnBack N z := by
    by_contra r
    exact q.ne' (gingham_plain N k r).1
  obtain ⟨m,_,rfl⟩ := e
  obtain ⟨_,⟨_,_,a⟩,_⟩ := organza_four b (by omega)
  exact a 0 (Nat.zero_le _)

lemma organza_total (a : R ≤ N) :
    (∑ z ∈ ginghamRange N, organzaWeight N R z) ≤ 2*R := by
  let S := (ginghamRange N).filter (OrganzaThin N)
  have d : S.image (fun z => 4*z) ⊆ ginghamRange N := by
    intro x m
    obtain ⟨z,t,rfl⟩ := mem_image.mp m
    exact gingham_include N (mem_range.mpr (Nat.lt_succ_of_le
      (organza_small (mem_filter.mp t).2)))
  have g : (∑ z ∈ S, ginghamBill R N (4*z)) ≤ R := by
    have e : Set.InjOn (fun z : ℕ => 4*z) (S : Set ℕ) := by
      intro x _ y _ u
      change 4*x=4*y at u
      omega
    have u := sum_le_sum_of_subset_of_nonneg (f:=ginghamBill R N) d
      (fun _ _ _ => gingham_nonneg ..)
    rw [sum_image e] at u
    exact u.trans (gingham_budget a)
  unfold organzaWeight
  rw [sum_add_distrib,← sum_filter,two_mul]
  exact add_le_add (gingham_budget a) g

/-- Each row may choose its own sample size, with a common graph
ceiling and no lower bound on those sizes. -/
theorem organza_maxima (p : BengalineFloor C) (a : R ≤ N) (f : ℕ → ℕ)
    (b : ∀ z ∈ ginghamRange N, f z ≤ R) :
    (∑ z ∈ ginghamRange N, ginghamBill (f z) N z/f z) ≤ 3296*C := by
  have t : 0 ≤ C := zero_le_one.trans p.1
  refine (sum_le_sum fun z m => organza_maximal p a (b z m) z).trans ?_
  rw [← sum_div,← mul_sum]
  by_cases q : R=0
  · rw [q,Nat.cast_zero,div_zero]
    positivity
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (organza_total a) (by positivity : 0 ≤ 1648*C)).trans_eq (by ring)

end CollatzConjecture.Ceiling.EntranceSampleMaximal
