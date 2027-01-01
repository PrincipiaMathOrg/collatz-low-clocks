import Collatz.Community.Ledger.SmallEntranceCoverage
import Collatz.Community.Ledger.AnyDateVisit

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
# A joint bound on all entrances missed by small starts

Formalizes the main argument of n-6ef3a35972, following Matthew
Hart's proposal in #general (82b259ccf2b34044be0311fbfd7ee3c6).
Use LocalVisitTests, AnyDateVisit, BareCycleBalance and the three
steps of n-16ba4bef50. Use one ceiling H. For any sample size R
select those rows, other than 4, with positive linear charge.

* velvet_column, velvet_once. Each charge is a sum over starts.
  A single start pays at most one over the whole extended graph.
* velvet_first, velvet_mass. A start paying on an omitted row
  reaches a parent before any visit to [1,R]. Bound a whole
  selection of omitted rows by a single set in AnyDateVisit.
* velvet_sparse. For R >= 2^(175n+1), the sum on any 2^(140n)
  omitted rows for any sample N <= H is O(N / 2^(5n)).
* velvet_joint. The sum of squares over ALL omitted rows is
  O(N^2 / 2^(10n)). This gives exponent 2/35 in R, with no
  effective value for the absolute constant. The proof squares
  the aggregate bound for large rows and uses the linear budget
  for the remaining rows.
* velvet_escape, velvet_foreign and velvet_weighted. On H=N,
  take any second sample size going to infinity. The selected
  list has the same two limits and weighted obstruction.
* velvet_open_iff, velvet_closed_iff and velvet_both_iff. The
  cofinal upper for the retained maximum tests the two community
  goals separately or together. This upper remains open.
-/

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

/-- One start at one target, including exits. -/
noncomputable def velvetAt (H x z : ℕ) := max (-net H x x z) 0

lemma velvet_nonneg (H x z : ℕ) : 0 ≤ velvetAt H x z := le_max_right _ _

lemma velvet_read (H x z : ℕ) : -net H x x z =
    ((incoming (path H x) z).card:ℝ) - mark (path H x) z := by
  simp only [net,core,inter_self,neg_sub]

lemma velvet_high (k : H < z) (x : ℕ) : 0 ≤ -net H x x z := by
  rw [velvet_read,Frontier.unmarked (fun a => k.not_ge (inside_end (mem_path.mp a))),
    sub_zero]
  positivity

lemma velvet_same (H z : ℕ) :
    (∀ x, 0 ≤ -net H x x z) ∨ ∀ x, -net H x x z ≤ 0 := by
  by_cases k : z ≤ H
  · by_cases g : TarnBack H z
    · exact Or.inl fun x => neg_nonneg.mpr (tarn_minus g k x x)
    exact Or.inr fun x => neg_nonpos.mpr (tarn_plus g k x x)
  exact Or.inl (velvet_high (lt_of_not_ge k))

theorem velvet_column (N H z : ℕ) :
    ginghamBill N H z = ∑ x ∈ Icc 1 N, velvetAt H x z := by
  have t : (∑ u ∈ parents H z, visits N H u) - visits N H z =
      ∑ x ∈ Icc 1 N, -net H x x z := by
    unfold visits
    rw [sum_comm]
    simp only [velvet_read,sum_sub_distrib,parent_marks (Frontier.path_limit H _)]
  rw [ginghamBill,t]
  rcases velvet_same H z with a|a
  · rw [max_eq_left (sum_nonneg fun x _ => a x)]
    exact sum_congr rfl fun x _ => (max_eq_left (a x)).symm
  rw [max_eq_right (sum_nonpos fun x _ => a x)]
  exact (sum_eq_zero fun x _ => max_eq_right (a x)).symm

lemma velvet_low (p : x ∈ Icc 1 R) (t : ginghamBill R H z = 0) : velvetAt H x z = 0 := by
  refine le_antisymm ?_ (velvet_nonneg ..)
  rw [← t,velvet_column]
  exact single_le_sum (f:=fun a => velvetAt H a z) (fun _ _ => velvet_nonneg ..) p

lemma velvet_charge (H x z : ℕ) : velvetAt H x z ≤ Frontier.surplus H x z := by
  have q : 0 ≤ flag (z=x) := by unfold flag;split <;> norm_num
  have e : Frontier.surplus H x z = -net H x x z + flag (z=x) := by
    rw [velvet_read,Frontier.surplus]
    ring
  apply max_le
  · rw [e]
    exact le_add_of_nonneg_right q
  by_cases k : z ≤ H
  · exact Frontier.surplus_nonneg k
  rw [e]
  exact add_nonneg (velvet_high (lt_of_not_ge k) x) q

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

lemma velvet_parents (H x : ℕ) :
    (∑ z ∈ ginghamRange H, ((incoming (path H x) z).card:ℝ)) = ((path H x).card:ℝ) := by
  have a : ∀ u ∈ path H x, collatzStep u ∈ ginghamRange H := by
    intro u e
    have := inside_end (mem_path.mp e)
    rw [ginghamRange,mem_range,collatzStep]
    split <;> omega
  simpa only [incoming,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to a (fun _ => (1:ℝ))

lemma velvet_surplus (p : x ≤ H) :
    (∑ z ∈ ginghamRange H, Frontier.surplus H x z) = 1 := by
  have a : (∑ z ∈ ginghamRange H, flag (z=x)) = 1 := by
    have e : x ∈ ginghamRange H := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem x e]
    · simp [flag]
    exact fun z _ d => by simp [flag,d]
  have b : (∑ z ∈ ginghamRange H, mark (path H x) z) = ((path H x).card:ℝ) := by
    have l := (Frontier.path_limit H x).trans (gingham_include H)
    rw [← sum_subset l (fun z _ d => Frontier.unmarked d)]
    simp [sum_congr rfl (fun z (d : z ∈ path H x) => marked d)]
  unfold Frontier.surplus
  rw [sum_sub_distrib,sum_add_distrib,velvet_parents,a,b,add_sub_cancel_left]

theorem velvet_once (p : x ≤ H) (s : S ⊆ ginghamRange H) :
    (∑ z ∈ S, velvetAt H x z) ≤ 1 := by
  calc
    _ ≤ ∑ z ∈ ginghamRange H, velvetAt H x z :=
      sum_le_sum_of_subset_of_nonneg s fun _ _ _ => velvet_nonneg ..
    _ ≤ ∑ z ∈ ginghamRange H, Frontier.surplus H x z :=
      sum_le_sum fun z _ => velvet_charge H x z
    _ = _ := velvet_surplus p

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

lemma velvet_live (p : 0 < velvetAt H x z) :
    mark (path H x) z < ((incoming (path H x) z).card:ℝ) := by
  rw [velvetAt,velvet_read,lt_max_iff] at p
  exact sub_pos.mp (p.resolve_right (lt_irrefl _))

lemma velvet_inherit (p : 0 < velvetAt H x z) (v : Inside H x y)
    (u : incoming (path H x) z ⊆ incoming (path H y) z) :
    0 < velvetAt H y z := by
  have a : mark (path H y) z ≤ mark (path H x) z := by
    by_cases h : z ∈ path H y
    · rw [marked h,marked (mem_path.mpr (v.trans (mem_path.mp h)))]
    rw [Frontier.unmarked h]
    unfold mark flag
    split <;> norm_num
  rw [velvetAt,velvet_read]
  exact lt_max_of_lt_left (sub_pos.mpr
    ((a.trans_lt (velvet_live p)).trans_le (Nat.cast_le.mpr (card_le_card u))))

/-- An entrance that is absent for the small sample must reach a parent
    before visiting any of the small starts. -/
theorem velvet_first (p : 0 < velvetAt H x z) (q : ginghamBill R H z = 0)
    (a : 0 < x) :
    ∃ j, (∀ i ≤ j, R < collatzStep^[i] x) ∧ collatzStep (collatzStep^[j] x) = z := by
  let P := fun j => (∀ i ≤ j, collatzStep^[i] x ≤ H) ∧ collatzStep (collatzStep^[j] x) = z
  have d : ∃ j, P j := by
    have e : 0 ≤ mark (path H x) z := by unfold mark flag; split <;> norm_num
    have l := e.trans_lt (velvet_live p)
    obtain ⟨u,b⟩ := card_pos.mp (Nat.cast_pos.mp l)
    obtain ⟨c,t⟩ := mem_filter.mp b
    obtain ⟨j,rfl,f⟩ := mem_path.mp c
    exact ⟨j,f,t⟩
  have b := Nat.find_spec d
  refine ⟨Nat.find d,?_,b.2⟩
  intro i l
  by_contra! e
  have v : Inside H x (collatzStep^[i] x) :=
    ⟨i,rfl,fun j h => b.1 j (h.trans l)⟩
  have g : velvetAt H (collatzStep^[i] x) z = 0 :=
    velvet_low (mem_Icc.mpr ⟨iterate_collatzStep_pos a i,e⟩) q
  refine g.symm.not_lt (velvet_inherit p v ?_)
  intro u t
  obtain ⟨c,f⟩ := mem_filter.mp t
  obtain ⟨j,rfl,m⟩ := mem_path.mp c
  have h := l.trans (Nat.find_min' d (m:=j) ⟨m,f⟩)
  exact mem_filter.mpr ⟨mem_path.mpr (suffix_inside h m),f⟩

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

variable {h : ℕ}

/-- An ordinary parent can lead to either the target or its half
    at the corresponding shortcut step. -/
def velvetTargets (S : Finset ℕ) := S ∪ S.image (fun z => z/2)

lemma velvet_pair (S : Finset ℕ) : (velvetTargets S).card ≤ 2*S.card :=
  (card_union_le ..).trans ((Nat.add_le_add (le_refl _) card_image_le).trans_eq
    (two_mul _).symm)

lemma velvet_prepend (a : 2^h ≤ x) (t : BeforeFloor h A (T x)) :
    BeforeFloor h A x := by
  obtain ⟨i,u,v⟩ := t
  refine ⟨i+1,?_,by rw [Function.iterate_succ_apply];exact v⟩
  rintro (_|j) l
  · exact a
  rw [Function.iterate_succ_apply]
  exact u j (by omega)

lemma velvet_shortcut (b : 2^(h+1) ≤ R) (a : ∀ i ≤ j, R < collatzStep^[i] x)
    (t : collatzStep (collatzStep^[j] x) ∈ S) : BeforeFloor h (velvetTargets S) x := by
  induction j using Nat.strong_induction_on generalizing x with
  | ind j ih =>
    have u : R < x := a 0 (Nat.zero_le _)
    have l : 2^h ≤ x := by rw [pow_succ] at b;omega
    have d : 2^h ≤ T x := by
      have g : x ≤ 2*T x := le_two_mul_shortcutStep _
      rw [pow_succ] at b
      omega
    apply velvet_prepend l
    by_cases q : j = 0
    · subst j
      change collatzStep x ∈ S at t
      refine ⟨0,fun i e => by rw [show i=0 by omega];exact d,?_⟩
      change T x ∈ velvetTargets S
      by_cases c : Even x
      · rw [show T x = collatzStep x by simp [T,collatzStep,c]]
        exact mem_union_left _ t
      exact mem_union_right _ (mem_image.mpr
        ⟨collatzStep x,t,by simp [T,collatzStep,c]⟩)
    have f : ∀ i, 0 < i → i ≤ j → collatzStep^[i] x = T x →
        BeforeFloor h (velvetTargets S) (T x) := by
      intro i g e w
      refine ih (j-i) (by omega) ?_ ?_
      · intro k r
        rw [← w,← Function.iterate_add_apply]
        exact a _ (by omega)
      rw [← w,← Function.iterate_add_apply,Nat.sub_add_cancel e]
      exact t
    by_cases c : Even x
    · exact f 1 (by decide) (by omega) (by simp [T,collatzStep,c])
    have e : collatzStep (collatzStep x) = T x := by
      have v : Even (collatzStep x) := by
        simp only [collatzStep,Nat.even_iff] at c ⊢
        split <;> omega
      rw [collatzStep,ite_eq_left v,collatzStep,ite_eq_right c,T,ite_eq_right c]
    by_cases m : j = 1
    · subst j
      change collatzStep (collatzStep x) ∈ S at t
      rw [e] at t
      exact ⟨0,fun i g => by rw [show i=0 by omega];exact d,mem_union_left _ t⟩
    exact f 2 (by decide) (by omega) e

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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
variable {h : ℕ}

lemma velvet_ticket (b : 2^(h+1) ≤ R) (k : x ≤ H)
    (s : S ⊆ ginghamRange H) (p : ∀ z ∈ S, ginghamBill R H z = 0) (a : 0 < x) :
    (∑ z ∈ S, velvetAt H x z) ≤ if BeforeFloor h (velvetTargets S) x then 1 else 0 := by
  split
  · exact velvet_once k s
  rename_i e
  refine sum_nonpos fun z g => le_of_not_gt fun t => ?_
  obtain ⟨j,l,w⟩ := velvet_first t (p z g) a
  exact e (velvet_shortcut b l (w.symm ▸ g))

theorem velvet_mass (b : 2^(h+1) ≤ R) (u : N ≤ H)
    (s : S ⊆ ginghamRange H) (p : ∀ z ∈ S, ginghamBill R H z = 0) :
    (∑ z ∈ S, ginghamBill N H z) ≤
      ((population (BeforeFloor h (velvetTargets S)) N).card:ℝ) := by
  simp only [velvet_column] at *
  rw [sum_comm,population,← sum_boole]
  refine sum_le_sum fun x t => ?_
  obtain ⟨a,k⟩ := mem_Icc.mp t
  exact velvet_ticket b (k.trans u) s (fun z hz => (velvet_column R H z).trans (p z hz)) a

/-- Slot for the all-date estimate in AnyDateVisit. -/
def VelvetCost (C : ℝ) :=
  ∀ h n N : ℕ, 1 ≤ n → 175*n ≤ h → ∀ A,
    ((population (BeforeFloor h A) N).card:ℝ)*2^(5*n)*2^h ≤ C*visitPrice h n A*N

lemma velvet_cost : ∃ C : ℝ, 0 < C ∧ VelvetCost C := arbitrary_visit

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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
variable {h : ℕ}

lemma velvet_price (a : 1 ≤ n) (l : 175*n ≤ h) (g : S.card ≤ 2^(140*n)) :
    visitPrice h n (velvetTargets S) ≤ 2 * 2^h := by
  have b : ((velvetTargets S).card:ℝ) ≤ 2*2^(140*n) := by
    exact_mod_cast (velvet_pair S).trans (Nat.mul_le_mul_left 2 g)
  have e : (n:ℝ)+1 ≤ 2^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have t : (371712:ℝ)*(n+1:ℝ)^2*(velvetTargets S).card*2^(7*n) ≤ 2^h := by
    calc
      _ ≤ (2:ℝ)^19 * (2^n)^2 * (2*2^(140*n)) * 2^(7*n) := by
        gcongr
        norm_num
      _ = (2:ℝ)^(19+n*2+(1+140*n)+7*n) := by
        simp only [pow_add,pow_mul,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold visitPrice
  linarith only [t]

/-- Every selection of at most 2^(140n) omitted charges has small
    aggregate linear mass. No independence of the selection is required. -/
theorem velvet_sparse (c : 0 < C) (v : VelvetCost C) (a : 1 ≤ n)
    (l : 175*n ≤ h) (b : 2^(h+1) ≤ R) (u : N ≤ H)
    (s : S ⊆ ginghamRange H) (p : ∀ z ∈ S, ginghamBill R H z = 0)
    (g : S.card ≤ 2^(140*n)) :
    (∑ z ∈ S, ginghamBill N H z) * 2^(5*n) ≤ 2*C*N := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^h by positivity)
  have e := velvet_mass b u s p
  calc
    _ ≤ ((population (BeforeFloor h (velvetTargets S)) N).card:ℝ) * 2^(5*n) * 2^h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity)
    _ ≤ _ := v h n N a l _
    _ ≤ C*(2*2^h)*N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (velvet_price a l g) c.le)
        (by positivity)
    _ = _ := by ring

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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
variable {h : ℕ}

lemma velvet_many (d : 0 < N) (u : N ≤ H) (s : S ⊆ ginghamRange H)
    (a : ∀ z ∈ S, (N:ℝ) < ginghamBill N H z * 2^(10*n)) :
    S.card ≤ 2^(140*n) := by
  have t : (S.card:ℝ) * N ≤ 2^(10*n) * (N:ℝ) := by
    calc
      _ = ∑ _z ∈ S, (N:ℝ) := by simp
      _ ≤ ∑ z ∈ S, ginghamBill N H z * 2^(10*n) := sum_le_sum fun z e => (a z e).le
      _ = (∑ z ∈ S, ginghamBill N H z) * 2^(10*n) := (sum_mul ..).symm
      _ ≤ (N:ℝ) * 2^(10*n) := mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => gingham_nonneg ..)).trans
          (gingham_budget u)) (by positivity)
      _ = _ := mul_comm _ _
  have g : (S.card:ℝ) ≤ 2^(10*n) := le_of_mul_le_mul_right t (by positivity)
  have f : S.card ≤ 2^(10*n) := by exact_mod_cast g
  exact f.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma velvet_heavy (c : 0 < C) (v : VelvetCost C) (a : 1 ≤ n)
    (l : 175*n ≤ h) (b : 2^(h+1) ≤ R) (u : N ≤ H) (d : 0 < N)
    (s : S ⊆ ginghamRange H) (p : ∀ z ∈ S, ginghamBill R H z = 0)
    (g : ∀ z ∈ S, (N:ℝ) < ginghamBill N H z * 2^(10*n)) :
    ginghamSum N H S * 2^(10*n) ≤ (2*C*N)^2 := by
  have f := velvet_sparse c v a l b u s p (velvet_many d u s g)
  have e : ginghamSum N H S ≤ (∑ z ∈ S, ginghamBill N H z)^2 :=
    sum_sq_le_sq_sum_of_nonneg fun _ _ => gingham_nonneg ..
  calc
    _ ≤ (∑ z ∈ S, ginghamBill N H z)^2 * 2^(10*n) :=
      mul_le_mul_of_nonneg_right e (by positivity)
    _ = ((∑ z ∈ S, ginghamBill N H z) * 2^(5*n))^2 := by
      rw [mul_pow,← pow_mul,show 5*n*2=10*n by omega]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (sum_nonneg fun _ _ => gingham_nonneg ..)
      (by positivity)) f _

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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
variable {h : ℕ}

lemma velvet_light (u : N ≤ H) (s : S ⊆ ginghamRange H)
    (g : ∀ z ∈ S, ¬(N:ℝ) < ginghamBill N H z * 2^(10*n)) :
    ginghamSum N H S * 2^(10*n) ≤ (N:ℝ)^2 := by
  calc
    _ ≤ (∑ z ∈ S, ginghamBill N H z) * (N:ℝ) := by
      rw [ginghamSum,sum_mul,sum_mul]
      refine sum_le_sum fun z t => ?_
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (g z t)) (gingham_nonneg ..)
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg s
        (fun _ _ _ => gingham_nonneg ..)).trans (gingham_budget u)) (by positivity)

/-- Joint square cost of any rows uncharged by the sample [1,R]. -/
theorem velvet_omitted (c : 0 < C) (v : VelvetCost C) (a : 1 ≤ n)
    (b : 2^(175*n+1) ≤ R) (u : N ≤ H) (d : 0 < N)
    (s : S ⊆ ginghamRange H) (p : ∀ z ∈ S, ginghamBill R H z = 0) :
    ginghamSum N H S * 2^(10*n) ≤ (4*C^2+1) * (N:ℝ)^2 := by
  let P := fun z => (N:ℝ) < ginghamBill N H z * 2^(10*n)
  have f := velvet_heavy c v a le_rfl b u d ((filter_subset P S).trans s)
    (fun z hz => p _ (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have e := velvet_light (n:=n) u ((filter_subset (fun z => ¬P z) S).trans s)
    (fun _ hz => (mem_filter.mp hz).2)
  have m : ginghamSum N H (S.filter P) + ginghamSum N H (S.filter (fun z => ¬P z)) =
      ginghamSum N H S := sum_filter_add_sum_filter_not _ _ _
  rw [← m,add_mul]
  exact (add_le_add f e).trans_eq (by ring)

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

/-- Small-sample cover of arbitrary parts of the full-sample square. -/
theorem velvet_list (c : 0 < C) (v : VelvetCost C) (a : 1 ≤ n)
    (b : 2^(175*n+1) ≤ R) (u : N ≤ H) (d : 0 < N)
    (s : S ⊆ ginghamRows H) :
    (ginghamSum N H S - ginghamSum N H (S ∩ muslinList R H)) * 2^(10*n) ≤
      (4*C^2+1) * (N:ℝ)^2 := by
  let A := S ∩ muslinList R H
  have t : A ⊆ S := inter_subset_left
  have g : ∀ z ∈ S \ A, ginghamBill R H z = 0 := by
    intro z l
    obtain ⟨p,q⟩ := Finset.mem_sdiff.mp l
    exact le_antisymm (le_of_not_gt (fun e => q
      (mem_inter.mpr ⟨p,mem_filter.mpr ⟨s p,e⟩⟩))) (gingham_nonneg ..)
  have f := velvet_omitted c v a b u d (sdiff_subset.trans (gabardine_subrange s)) g
  simpa only [ginghamSum,sum_sdiff_eq_sub t] using f

theorem velvet_joint :
    ∃ B : ℝ, 0 < B ∧ ∀ n R N H, 1 ≤ n → 2^(175*n+1) ≤ R →
      0 < N → N ≤ H → ∀ S ⊆ ginghamRows H,
      ginghamSum N H S / (N:ℝ)^2 - ginghamSum N H (S ∩ muslinList R H) / (N:ℝ)^2 ≤
        B / 2^(10*n) := by
  obtain ⟨C,c,v⟩ := velvet_cost
  refine ⟨4*C^2+1,by positivity,?_⟩
  intro n R N H a b d u S s
  rw [← sub_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact velvet_list c v a b u d s

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

variable {U : ℕ → Finset ℕ} {K₀ : ℕ → ℕ}

/-- Use a second sample size at the same ceiling solely to select the rows. -/
noncomputable def velvetScore (N R : ℕ) (S : Finset ℕ) :=
  ginghamSum N N (S ∩ muslinList R N) / (N:ℝ)^2

lemma velvet_transfer (g : Tendsto K₀ atTop atTop) (s : ∀ N, U N ⊆ ginghamRows N)
    (v : Tendsto (fun N => ginghamSum N N (U N) / (N:ℝ)^2) atTop (𝓝 C)) :
    Tendsto (fun N => velvetScore N (K₀ N) (U N)) atTop (𝓝 C) := by
  obtain ⟨B,h,b⟩ := velvet_joint
  have t : Tendsto (fun n : ℕ => B/2^(10*n)) atTop (𝓝 0) := by
    have e : Tendsto (fun n : ℕ => 10*n) atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ 10*n by omega) tendsto_id
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).comp e)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨n,d,p⟩ := ((eventually_ge_atTop 1).and
      (t.eventually (gt_mem_nhds (half_pos (sub_pos.mpr ha))))).exists
    filter_upwards [g.eventually (eventually_ge_atTop (2^(175*n+1))),
      eventually_ge_atTop 1, v.eventually (lt_mem_nhds (show (a+C)/2 < C by linarith))]
      with N u e w
    unfold velvetScore
    linarith only [p,w,b n _ N N d u e le_rfl _ (s N)]
  intro a ha
  filter_upwards [v.eventually (gt_mem_nhds ha)] with N l
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (gingham_mono N N inter_subset_left) (sq_nonneg _)) l

theorem velvet_escape (g : Tendsto K₀ atTop atTop) (w : CommonLaw μ) :
    Tendsto (fun N => velvetScore N (K₀ N) (ginghamOuter N)) atTop
      (𝓝 (crestConstant^2 * μ Set.Infinite)) :=
  velvet_transfer g (U:=ginghamOuter) (fun _ => filter_subset ..) (gingham_escape w)

theorem velvet_foreign (g : Tendsto K₀ atTop atTop) (w : CommonLaw μ) :
    Tendsto (fun N => velvetScore N (K₀ N) (ginghamInner N)) atTop
      (𝓝 (crestConstant^2 * μ OtherFork)) :=
  velvet_transfer g (U:=ginghamInner) (fun _ => filter_subset ..) (gingham_foreign w)

theorem velvet_weighted (g : Tendsto K₀ atTop atTop) (w : CommonLaw μ) :
    Tendsto (fun N => velvetScore N (K₀ N) (ginghamOuter N) +
      2 * velvetScore N (K₀ N) (ginghamInner N)) atTop
      (𝓝 (crestConstant^2 * obstruction μ)) := by
  have e := (velvet_escape g w).add ((velvet_foreign g w).const_mul 2)
  rw [show crestConstant^2 * μ Set.Infinite + 2 * (crestConstant^2 * μ OtherFork) =
      crestConstant^2 * obstruction μ by unfold obstruction;ring] at e
  exact e

end CollatzConjecture.Ceiling.SmallEntranceSquares

namespace CollatzConjecture.Ceiling.SmallEntranceSquares
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast AnyDateVisit CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance SparseEntranceCriterion SmallEntranceCoverage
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

variable {U : ℕ → Finset ℕ} {K₀ : ℕ → ℕ}

def VelvetSmall (K₀ : ℕ → ℕ) (U : ℕ → Finset ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N ≥ M, ∀ z ∈ U N,
    0 < ginghamBill (K₀ N) N z → ginghamBill N N z ≤ ε*N

lemma velvet_test (s : ∀ N, U N ⊆ ginghamRows N)
    (t : Tendsto (fun N => velvetScore N (K₀ N) (U N)) atTop
      (𝓝 (crestConstant^2 * C))) : VelvetSmall K₀ U ↔ C = 0 := by
  let V := fun N => U N ∩ muslinList (K₀ N) N
  constructor
  · intro p
    have e : 0 ≤ crestConstant^2 * C := le_of_tendsto_of_tendsto tendsto_const_nhds t
      (Eventually.of_forall fun _ => div_nonneg
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    by_contra v
    have a := lt_of_le_of_ne e (Ne.symm (mul_ne_zero (pow_ne_zero _ fell_pos.ne') v))
    obtain ⟨M,q⟩ := eventually_atTop.mp (t.eventually (lt_mem_nhds (half_lt_self a)))
    obtain ⟨N,l,r⟩ := p _ (half_pos a) (M+1)
    refine (q N (by omega)).not_ge ?_
    have d : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    rw [velvetScore,div_le_iff₀ (pow_pos d 2),sq (N:ℝ),← mul_assoc]
    refine gingham_charge le_rfl (gabardine_subrange (inter_subset_left.trans (s N)))
      (mul_nonneg (half_pos a).le d.le) ?_
    intro z b
    obtain ⟨h,f⟩ := mem_inter.mp b
    exact r z h (mem_filter.mp f).2
  intro b ε e M
  rw [b,mul_zero] at t
  obtain ⟨N,l,r⟩ := ((eventually_ge_atTop (M+1)).and
    (t.eventually (gt_mem_nhds (pow_pos e 2)))).exists
  have d : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  rw [velvetScore,div_lt_iff₀ (pow_pos d 2),← mul_pow] at r
  refine ⟨N,by omega,fun z a q => ?_⟩
  have h : z ∈ V N := mem_inter.mpr ⟨a,mem_filter.mpr ⟨s N a,q⟩⟩
  exact le_of_sq_le_sq ((gingham_member N N h).trans r.le) (mul_nonneg e.le d.le)

theorem velvet_open_iff (g : Tendsto K₀ atTop atTop) :
    VelvetSmall K₀ ginghamOuter ↔ NoDivergentOrbit := by
  obtain ⟨μ,w⟩ := common_law
  rw [velvet_test (U:=ginghamOuter) (fun _ => filter_subset ..) (velvet_escape g w)]
  exact w.infinite_zero

theorem velvet_closed_iff (g : Tendsto K₀ atTop atTop) :
    VelvetSmall K₀ ginghamInner ↔ NoNontrivialCycle := by
  obtain ⟨μ,w⟩ := common_law
  rw [velvet_test (U:=ginghamInner) (fun _ => filter_subset ..) (velvet_foreign g w)]
  exact ⟨fun h => by by_contra q;exact (felt_bad w q).ne' h, felt_no_other w⟩

theorem velvet_both_iff (g : Tendsto K₀ atTop atTop) :
    VelvetSmall K₀ ginghamRows ↔ NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨μ,w⟩ := common_law
  have t := velvet_transfer g (U:=ginghamRows) (fun _ => Subset.refl _) (gingham_limit w)
  rw [velvet_test (U:=ginghamRows) (fun _ => Subset.refl _) t,← gabardine_both_iff]
  exact (gabardine_test (U:=ginghamRows) (fun _ => Subset.refl _) (gabardine_all w)).symm

end CollatzConjecture.Ceiling.SmallEntranceSquares
