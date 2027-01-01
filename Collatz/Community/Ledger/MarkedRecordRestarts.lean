import Collatz.Community.Ledger.LocalDescentLower
import Collatz.Community.Ledger.RetainedRecordBounds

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
# Every smaller excess count is represented by a full set of starts

For (2)-(3) of n-e37358f3fd. Take a finite set S of odd marks
at most H, each with no tilted drop inside its logarithmic window.
lenoRecords S x records the marked sites that are strict records on
the shortcut path, including date zero. Write U(x) for the number
of those records minus one truncated at zero.

* leno_admit and leno_prices stop no later than the first visit to S.
  Local cones are included. Retained units have two-sided prices.
* leno_preserve preserves the entire set of marked strict records.
  leno_compare applies to any nonnegative function of that set,
  with the lower over all starts and the upper over unit starts.
* leno_histogram restarts at all marked records except the largest.
  The resulting U values fill the range from 0 to U(x)-1 exactly once.
  All these restart sites are prime to 3.
* leno_restart passes this histogram to any initial sample N >= H.
  leno_atom gives an individual floor X/H for each smaller excess.
  leno_square and leno_weight give the quadratic bounds on U(x)
  from the sample mean and from the reciprocal sum, respectively.

Neither the long path analysis nor smallness of the mean is asserted.
-/

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

/-- Look ahead through the first visit to S, allowing a drop at that date. -/
def lenoLook (S : Finset ℕ) (x i : ℕ) :=
  ∀ j < i, T^[j] x ∉ S

lemma leno_rule (S : Finset ℕ) : CamletRule (lenoLook S) := by
  intro x s i h j u
  rw [← Function.iterate_add_apply]
  exact h _ (by omega)

def LenoStay (C : ℝ) (S : Finset ℕ) (x : ℕ) :=
  CamletStay C (fun _ => True) (lenoLook S) x

def LenoStop (C : ℝ) (S : Finset ℕ) (y x : ℕ) :=
  ∃ t, CamletFirst C (fun _ => True) (lenoLook S) t x y

lemma leno_mark (a : y ∈ S) (C : ℝ) : LenoStay C S y := by
  rintro ⟨i,u,v,_⟩
  exact v 0 u a

lemma leno_before (a : CamletFirst C (fun _ => True) (lenoLook S) t x y) :
    lenoLook S x t :=
  fun i u v => a.before i u (leno_mark v C)

/-- No marked site has a strict drop in its local window. -/
def LenoSafe (C : ℝ) (S : Finset ℕ) :=
  ∀ y ∈ S, CamletStay C (fun _ => True) camletLog y

lemma leno_cone (h : LenoSafe C S) (p : LocalDescent C t x y) : lenoLook S x t := by
  intro s l m
  obtain ⟨i,u,_,v,w⟩ := p.drop s l
  exact h _ m ⟨i,u,v,w,trivial⟩

theorem leno_admit (h : LenoSafe C S) (u : LenoStay C S y)
    (p : DescentCone C y x) : LenoStop C S y x := by
  obtain ⟨t,a⟩ := p
  refine ⟨t,a.endpt,u,?_⟩
  intro s l e
  obtain ⟨i,b,v,_,w⟩ := a.drop s l
  refine e ⟨i,b,?_,w,trivial⟩
  intro j z
  rw [← Function.iterate_add_apply]
  exact leno_cone h a _ (by omega)

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

noncomputable def lenoRecords (S : Finset ℕ) (x : ℕ) :=
  S.filter fun y => ∃ t, RecordAt t x y

noncomputable def lenoExcess (S : Finset ℕ) (x : ℕ) : ℕ :=
  (lenoRecords S x).card-1

lemma leno_self (l : y ∈ S) : y ∈ lenoRecords S y :=
  mem_filter.mpr ⟨l,0,rfl,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩

lemma leno_follows (u : RecordAt t x y) (v : RecordAt s x z) (l : t ≤ s) :
    RecordAt (s-t) y z := by
  rw [← u.1]
  constructor
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel l,v.1]
  intro i e
  rw [← Function.iterate_add_apply]
  exact v.2 _ (by omega)

lemma leno_prepend (u : RecordAt t x y) (v : RecordAt s y z) :
    RecordAt (s+t) x z := by
  refine ⟨by rw [Function.iterate_add_apply,u.1,v.1],?_⟩
  intro i e
  rcases lt_or_ge i t with d|d
  · exact v.start.trans_lt (u.2 i d)
  rw [← Nat.sub_add_cancel d,Function.iterate_add_apply,u.1]
  exact v.2 _ (by omega)

theorem leno_preserve (c : 0 < C) (d : C < 1) (p : LenoStop C S y x) :
    lenoRecords S x = lenoRecords S y := by
  obtain ⟨t,a⟩ := p
  have b := a.record (leno_rule S) c d
  ext z
  constructor
  · intro l
    obtain ⟨v,s,h⟩ := mem_filter.mp l
    have e : t ≤ s := le_of_not_gt fun u => leno_before a s u (by rwa [h.1])
    exact mem_filter.mpr ⟨v,_,leno_follows b h e⟩
  intro l
  obtain ⟨v,s,h⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨v,_,leno_prepend b h⟩

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

lemma leno_order (u : RecordAt t x y) (v : RecordAt s x z) (l : z < y) : t < s := by
  by_contra! h
  rcases h.eq_or_lt with rfl|e
  · have := u.1.symm.trans v.1
    omega
  have g := u.2 s e
  rw [v.1] at g
  omega

lemma leno_later (l : y ∈ lenoRecords S x) (h : z ∈ lenoRecords S x) (u : z < y) :
    ∃ t, 0 < t ∧ RecordAt t y z := by
  obtain ⟨_,i,a⟩ := mem_filter.mp l
  obtain ⟨_,j,b⟩ := mem_filter.mp h
  have v := leno_order a b u
  exact ⟨_,Nat.sub_pos_of_lt v,leno_follows a b v.le⟩

lemma leno_later_unit (l : y ∈ lenoRecords S x) (h : z ∈ lenoRecords S x)
    (u : z < y) (b : Odd y) : ¬3 ∣ z := by
  obtain ⟨t,a,v⟩ := leno_later l h u
  intro d
  have f := burlap_multiple (x:=y) (t:=t) (by rwa [v.1])
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [pow_succ',mul_assoc] at f
  obtain ⟨_,_⟩ := b
  omega

theorem leno_suffix (l : y ∈ lenoRecords S x) :
    lenoRecords S y = (lenoRecords S x).filter (· ≤ y) := by
  ext z
  constructor
  · intro j
    obtain ⟨_,i,a⟩ := mem_filter.mp l
    obtain ⟨w,k,b⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨w,_,leno_prepend a b⟩,b.start⟩
  intro j
  obtain ⟨w,b⟩ := mem_filter.mp j
  rcases b.eq_or_lt with rfl|e
  · exact leno_self (mem_filter.mp l).1
  obtain ⟨t,_,g⟩ := leno_later l w e
  exact mem_filter.mpr ⟨(mem_filter.mp w).1,t,g⟩

theorem leno_rank (l : y ∈ lenoRecords S x) :
    lenoExcess S y = ((lenoRecords S x).filter (· < y)).card := by
  rw [lenoExcess,leno_suffix l]
  have v : (lenoRecords S x).filter (· ≤ y) = insert y ((lenoRecords S x).filter (· < y)) := by
    ext z
    simp only [mem_filter,mem_insert]
    by_cases q : z = y
    · simp [q,l]
    exact ⟨fun h => Or.inr ⟨h.1,lt_of_le_of_ne h.2 q⟩,
      fun h => (h.resolve_left q).imp_right le_of_lt⟩
  rw [v,card_insert_of_notMem (by simp),Nat.add_sub_cancel]

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

lemma leno_permutation (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ S, f (S.filter (· < y)).card) = ∑ i ∈ range S.card, f i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert y S h ih =>
    have u : y ∉ S := fun d => lt_irrefl _ (h y d)
    have a : (insert y S).filter (· < y) = S := by
      rw [filter_insert,ite_eq_right (lt_irrefl _)]
      exact filter_true_of_mem h
    rw [sum_insert u,card_insert_of_notMem u,sum_range_succ,a,add_comm,← ih]
    refine congrArg (· + f S.card) (sum_congr rfl fun z m => ?_)
    rw [filter_insert,ite_eq_right (not_lt.mpr (h z m).le)]

/-- Delete just the largest record. The remaining records are all units
when all marks are odd. Their own excesses fill the indicated range once. -/
theorem leno_histogram (b : ∀ y ∈ S, Odd y) (x : ℕ) :
    ∃ A ⊆ lenoRecords S x, (∀ y ∈ A, ¬3 ∣ y) ∧
      ∀ f : ℕ → ℝ, (∑ y ∈ A, f (lenoExcess S y)) =
        ∑ i ∈ range (lenoExcess S x), f i := by
  rcases (lenoRecords S x).eq_empty_or_nonempty with u|u
  · exact ⟨∅,empty_subset _,by simp,fun _ => by simp [lenoExcess,u]⟩
  let m := (lenoRecords S x).max' u
  let A := (lenoRecords S x).erase m
  have v : m ∈ lenoRecords S x := max'_mem _ u
  have p : A ⊆ lenoRecords S x := erase_subset ..
  have l : ∀ y ∈ A, y < m := fun _ h => lt_max'_of_mem_erase_max' _ u h
  refine ⟨A,p,fun y h => leno_later_unit v (p h) (l y h) (b m (mem_filter.mp v).1),?_⟩
  intro f
  have r : lenoExcess S x = A.card := (card_erase_of_mem v).symm
  rw [r,← leno_permutation]
  refine sum_congr rfl fun y h => ?_
  have e : A.filter (· < y) = (lenoRecords S x).filter (· < y) := by
    ext z
    simp only [A,mem_filter,mem_erase]
    exact ⟨fun d => ⟨d.1.2,d.2⟩,fun d => ⟨⟨(d.2.trans (l y h)).ne,d.1⟩,d.2⟩⟩
  rw [leno_rank (p h),e]

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

noncomputable def lenoStarts (C : ℝ) (S : Finset ℕ) (N y : ℕ) :=
  (Icc 1 N).filter (LenoStop C S y)

noncomputable def lenoList (C : ℝ) (S : Finset ℕ) (N : ℕ) :=
  (Icc 1 N).filter fun y => ¬3 ∣ y ∧ LenoStay C S y

lemma leno_list : y ∈ lenoList C S N ↔
    0 < y ∧ y ≤ N ∧ ¬3 ∣ y ∧ LenoStay C S y := by
  simp only [lenoList,mem_filter,mem_Icc,and_assoc]
  rfl

structure LenoPrices (C X Y : ℝ) : Prop where
  lower : 0 < X
  upper : 0 < Y
  price : ∀ S N, LenoSafe C S → ∀ y ∈ lenoList C S N,
    X*N ≤ ((lenoStarts C S N y).card:ℝ)*y ∧
    ((lenoStarts C S N y).card:ℝ)*y ≤ Y*N

theorem leno_prices (s : Real.sqrt 3/2 < C) (d : C < 1) :
    ∃ X Y, LenoPrices C X Y := by
  obtain ⟨X,_,p⟩ := descent_prices s d
  obtain ⟨Y,o,q⟩ := coutil_target d
  refine ⟨X,Y,p.lower,o,?_⟩
  intro S N h y m
  obtain ⟨u,v,e,a⟩ := leno_list.mp m
  constructor
  · have l : descentOrigins C N y ⊆ lenoStarts C S N y := by
      intro x i
      obtain ⟨j,k⟩ := mem_filter.mp i
      exact mem_filter.mpr ⟨j,leno_admit h a k⟩
    exact (p.price N y u v e).1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card l) (Nat.cast_nonneg _))
  apply q _ _ u _ (filter_subset ..)
  intro x b
  obtain ⟨t,g⟩ := (mem_filter.mp b).2
  exact ⟨C,_,_,t, (tilt_slope s d).pos,le_rfl,leno_rule S,g⟩

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

noncomputable def lenoLift (C : ℝ) (S : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ∑ y ∈ lenoList C S N, if LenoStop C S y x then f y else 0

lemma leno_lift (c : 0 < C) (d : C < 1) (l : x ∈ Icc 1 N)
    (v : CamletFirst C (fun _ => True) (lenoLook S) t x y) (f : ℕ → ℝ) :
    lenoLift C S N f x = if ¬3 ∣ y then f y else 0 := by
  obtain ⟨p,h⟩ := mem_Icc.mp l
  have b (z : ℕ) (e : LenoStop C S z x) : y = z := by
    obtain ⟨_,j⟩ := e
    exact (v.unique j).2
  unfold lenoLift
  split
  · rename_i r
    have e := (v.record (leno_rule S) c d).start
    have m := lower_clock x t
    rw [v.endpt] at m
    have z : 0 < y := Nat.pos_of_ne_zero fun i => by rw [i,mul_zero] at m; omega
    have i : y ∈ lenoList C S N := leno_list.mpr ⟨z,e.trans h,r,v.stop⟩
    rw [sum_eq_single_of_mem y i,ite_eq_left (show LenoStop C S y x from ⟨t,v⟩)]
    intro w _ j
    exact ite_eq_right (fun k => j (b _ k).symm)
  rename_i e
  apply sum_eq_zero
  intro z k
  apply ite_eq_right
  intro m
  have r := b z m
  subst z
  exact e (leno_list.mp k).2.2.1

lemma leno_lift_sum (C : ℝ) (S : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 N, lenoLift C S N f x) =
    ∑ y ∈ lenoList C S N, ((lenoStarts C S N y).card:ℝ)*f y := by
  unfold lenoLift
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  rw [lenoStarts,← sum_filter,sum_const,nsmul_eq_mul]

lemma leno_unit (v : CamletFirst C (fun _ => True) (lenoLook S) t x y)
    (w : ¬3 ∣ x) : ¬3 ∣ y := by
  intro h
  have b := burlap_multiple (x:=x) (t:=t) (by rwa [v.endpt])
  rw [v.endpt] at b
  exact w (b.symm ▸ dvd_mul_of_dvd_right h (2^t))

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

noncomputable def lenoCost (C : ℝ) (S : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ lenoList C S N, f y/(y:ℝ)

lemma leno_item (v : LenoPrices C X Y) (h : LenoSafe C S) (u : y ∈ lenoList C S N)
    (b : 0 ≤ W) :
    X*N*(W/(y:ℝ)) ≤ ((lenoStarts C S N y).card:ℝ)*W ∧
    ((lenoStarts C S N y).card:ℝ)*W ≤ Y*N*(W/(y:ℝ)) := by
  have p := (leno_list.mp u).1
  obtain ⟨r,s⟩ := v.price S N h y u
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity),mul_right_comm _ W]
  exact ⟨mul_le_mul_of_nonneg_right r b,mul_le_mul_of_nonneg_right s b⟩

theorem leno_compare (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y)
    (h : LenoSafe C S) (l : ∀ x, 0 ≤ f x)
    (u : ∀ x y, lenoRecords S x = lenoRecords S y → f x = f y) (N : ℕ) :
    X*N*lenoCost C S N f ≤ ∑ x ∈ Icc 1 N, f x ∧
    (∑ x ∈ Icc 1 N with ¬3 ∣ x, f x) ≤ Y*N*lenoCost C S N f := by
  have a : ∀ x ∈ Icc 1 N,
      (if ¬3 ∣ x then f x else 0) ≤ lenoLift C S N f x ∧ lenoLift C S N f x ≤ f x := by
    intro x p
    obtain ⟨t,y,w⟩ := camlet_first c d (fun _ => True) (lenoLook S) x
    rw [leno_lift c d p w,u x y (leno_preserve c d ⟨t,w⟩)]
    by_cases q : ¬3 ∣ x
    · rw [ite_eq_left q,ite_eq_left (leno_unit w q)]
      exact ⟨le_rfl,le_rfl⟩
    rw [ite_eq_right q]
    split <;> exact (by have := l y; constructor <;> linarith)
  have g := sum_le_sum (s:=Icc 1 N) fun x p => (a x p).2
  have e := sum_le_sum (s:=Icc 1 N) fun x p => (a x p).1
  rw [leno_lift_sum] at g e
  rw [lenoCost,mul_sum,mul_sum,sum_filter]
  exact ⟨(sum_le_sum fun y p => (leno_item v h p (l y)).1).trans g,
    e.trans (sum_le_sum fun y p => (leno_item v h p (l y)).2)⟩

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

theorem leno_stair (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ N)
    (l : ∀ i, 0 ≤ f i) (C : ℝ) (x : ℕ) :
    (∑ i ∈ range (lenoExcess S x), f i) ≤
      H*lenoCost C S N (fun y => f (lenoExcess S y)) := by
  obtain ⟨A,u,v,r⟩ := leno_histogram b x
  have t : A ⊆ S := u.trans (filter_subset ..)
  have w : A ⊆ lenoList C S N := by
    intro y i
    obtain ⟨j,k⟩ := mem_Icc.mp (p (t i))
    exact leno_list.mpr ⟨j,k.trans a,v _ i,leno_mark (t i) C⟩
  rw [← r f,lenoCost,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg w (fun y _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (l _) (Nat.cast_nonneg _))))
  apply sum_le_sum
  intro y m
  obtain ⟨j,k⟩ := mem_Icc.mp (p (t m))
  have g : 0 < (y:ℝ) := by exact_mod_cast j
  rw [← mul_div_assoc,le_div_iff₀ g,mul_comm (f _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (l _)

theorem leno_restart (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y)
    (h : LenoSafe C S) (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ N)
    (l : ∀ i, 0 ≤ f i) (x : ℕ) :
    X*N*(∑ i ∈ range (lenoExcess S x), f i) ≤
      H*∑ y ∈ Icc 1 N, f (lenoExcess S y) := by
  have g := leno_compare c d v h (f:=fun y => f (lenoExcess S y)) (fun _ => l _)
    (fun x y e => by rw [lenoExcess,lenoExcess,e]) N
  refine (mul_le_mul_of_nonneg_left (leno_stair p b a l C x)
    (mul_nonneg v.lower.le (Nat.cast_nonneg _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left g.1 (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.MarkedRecordRestarts

namespace CollatzConjecture.Ceiling.MarkedRecordRestarts
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower RetainedRecordBounds FourthLevelFlux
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

theorem leno_atom (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y)
    (h : LenoSafe C S) (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ N)
    (e : i < lenoExcess S x) :
    X*N ≤ H*(((Icc 1 N).filter fun z => i = lenoExcess S z).card:ℝ) := by
  have g := leno_restart c d v h p b a (f:=fun k => if i = k then 1 else 0)
    (by intro k; split <;> norm_num) x
  rw [sum_ite_eq _ i (fun _ => (1:ℝ)),ite_eq_left (mem_range.mpr e),mul_one,
    sum_boole] at g
  exact g

lemma leno_triangle (n : ℕ) :
    (n:ℝ)*((n:ℝ)-1) = 2*∑ i ∈ range n, (i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih]

theorem leno_square (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y)
    (h : LenoSafe C S) (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ N)
    (x : ℕ) :
    X*N*((lenoExcess S x:ℝ)*(lenoExcess S x-1)) ≤
      2*H*∑ z ∈ Icc 1 N, (lenoExcess S z:ℝ) := by
  have g := leno_restart c d v h p b a (f:=fun k => (k:ℝ)) (fun _ => Nat.cast_nonneg _) x
  rw [leno_triangle]
  linarith only [g]

theorem leno_weight (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ N)
    (C : ℝ) (x : ℕ) :
    (lenoExcess S x:ℝ)*(lenoExcess S x-1) ≤
      2*H*lenoCost C S N (fun z => lenoExcess S z) := by
  have g := leno_stair p b a (f:=fun k => (k:ℝ)) (fun _ => Nat.cast_nonneg _) C x
  rw [leno_triangle]
  linarith only [g]

end CollatzConjecture.Ceiling.MarkedRecordRestarts
