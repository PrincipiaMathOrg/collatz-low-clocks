import Collatz.Community.Ledger.EndpointPrefixSwap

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
# An exact finite identity for the common-clock positive products

Use ordinary F on the positive starts through N. Through date t count
distinct visitors at each z outside {1,2,4}. For the endpoint, stop at the
earliest of t+1, the first home visit and the first repeated vertex. A
nonhome stopping site keeps its mark even at the first repeat.

* drugget_walk and drugget_continuity. An incoming arrow is sent from
  each distinct outside site of each prefix. At each outside vertex the
  arrivals plus the initial marks equal the visits plus the stopped marks.
* drugget_identity. For c visit counts and r stopped marks, the full
  sum 2*sum c(x)c(6x+2) over odd x minus c(8)^2 is exactly the energy
  sum r(2c+r) minus a nonnegative correction at starting sites.
* drugget_price, drugget_omission and drugget_compare. The correction
  costs at most N(2t+3). Removing odd multiples of three loses at most
  2N(t+1)^2 more, on the same side.
* drugget_error, drugget_limit and drugget_test. At the integer center,
  four times the energy divided by N^2 has the same limit as the
  FiniteVisitProducts score. Its vanishing is equivalent to Collatz.

This checks the finite balance and central limit in n-33a4bad767. The
additional comparison with directed incidence is separate. The upper
needed to force the energy to be subquadratic is open.
-/

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


/-- The sum of a finitely supported weight over the immediate parents of z. -/
noncomputable def druggetIn (S : Finset ℕ) (f : ℕ → ℝ) (z : ℕ) :=
  ∑ x ∈ S with collatzStep x = z, f x

lemma drugget_sum (f : ℕ → ℝ) (h : ∀ i ∈ S, collatzStep i ∈ G) :
    ∑ z ∈ G, druggetIn S f z = ∑ x ∈ S, f x :=
  sum_fiberwise_of_maps_to h f

lemma drugget_even (b : ∀ i ∉ S, f i = 0) (z : ℕ) :
    druggetIn S f z = f (2*z) + druggetIn S (fun x => if Odd x then f x else 0) z := by
  let V := S.filter fun x => collatzStep x = z
  have a : (∑ x ∈ V, if Odd x then (0:ℝ) else f x) = f (2*z) := by
    have e : ¬ Odd (2*z) := fun h => (Nat.not_even_iff_odd.mpr h) (even_two_mul z)
    rw [sum_eq_single (2*z),ite_eq_right e]
    · intro x hx d
      obtain ⟨_,r⟩ := mem_filter.mp hx
      rcases Nat.even_or_odd x with ⟨k,rfl⟩|o
      · rw [show k+k=2*k by omega,denim_double] at r
        omega
      exact ite_eq_left o
    intro h
    rw [ite_eq_right e]
    exact b _ fun p => h (mem_filter.mpr ⟨p,denim_double z⟩)
  change (∑ x ∈ V, f x) = f (2*z) + ∑ x ∈ V, if Odd x then f x else 0
  rw [← a,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;>simp

lemma drugget_odd (b : ∀ i ∉ S, f i = 0) (o : Odd x) :
    druggetIn S (fun i => if Odd i then f i else 0) (3*x+1) = f x := by
  rw [druggetIn,sum_eq_single x,ite_eq_left o]
  · intro j p d
    split
    · rename_i r
      have := (gambier_branch r).1.symm.trans (mem_filter.mp p).2
      omega
    rfl
  intro d
  rw [ite_eq_left o]
  exact b _ fun e => d (mem_filter.mpr ⟨e,(gambier_branch o).1⟩)

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


/-- Both parents at an odd branch, including odd multiples of three. -/
noncomputable def druggetPair (f : ℕ → ℝ) (x : ℕ) :=
  if Odd x then 2 * f x * f (6*x+2) else 0

lemma drugget_none (h : ¬∃ x, Odd x ∧ 3*x+1 = z) (f : ℕ → ℝ) (S : Finset ℕ) :
    druggetIn S (fun x => if Odd x then f x else 0) z = 0 := by
  refine sum_eq_zero fun x p => ?_
  exact ite_eq_right fun o => h ⟨x,o,(gambier_branch o).1.symm.trans (mem_filter.mp p).2⟩

lemma drugget_local (b : ∀ i ∉ S, f i = 0) (z : ℕ) :
    druggetIn S f z ^ 2 = druggetIn S (fun i => f i ^ 2) z + druggetIn S (druggetPair f) z := by
  have d : ∀ i ∉ S, f i ^ 2 = 0 := fun i h => by rw [b i h]; norm_num
  have p : ∀ i ∉ S, 2 * f i * f (6*i+2) = 0 := fun i h => by rw [b i h]; ring
  rw [drugget_even b,drugget_even d]
  unfold druggetPair
  by_cases a : ∃ x, Odd x ∧ 3*x+1 = z
  · obtain ⟨x,o,rfl⟩ := a
    rw [drugget_odd b o,drugget_odd d o,drugget_odd p o,show 2*(3*x+1)=6*x+2 by omega]
    ring
  rw [drugget_none a,drugget_none a,drugget_none a]
  ring

theorem drugget_cross (b : ∀ i ∉ S, f i = 0) (h : ∀ i ∈ S, collatzStep i ∈ G) :
    ∑ z ∈ G, druggetIn S f z ^ 2 =
      (∑ i ∈ S, f i ^ 2) + ∑ i ∈ S, druggetPair f i := by
  simp_rw [drugget_local b]
  rw [sum_add_distrib,drugget_sum _ h,drugget_sum _ h]

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


/-- A new visit outside home at this date. -/
def DruggetNew (t x : ℕ) :=
  HallandOut (collatzStep^[t] x) ∧ ∀ i < t, collatzStep^[i] x ≠ collatzStep^[t] x

lemma drugget_earlier (h : DruggetNew (t+1) x) : DruggetNew t x := by
  obtain ⟨o,b⟩ := h
  rw [Function.iterate_succ_apply'] at o
  refine ⟨Classical.byContradiction fun c => halland_close c o,fun i d r => b (i+1) (by omega) ?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',r]

/-- At each new outside visit take one more step. After hitting home
or the first repeat, keep the same stopping site. -/
noncomputable def druggetTip (x : ℕ) : ℕ → ℕ
  | 0 => if HallandOut x then collatzStep x else x
  | t+1 => if DruggetNew (t+1) x then collatzStep^[t+2] x else druggetTip x t

lemma drugget_next (b : DruggetNew t x) : druggetTip x t = collatzStep^[t+1] x := by
  cases t with
  | zero =>
    have a : HallandOut x := b.1
    rw [druggetTip,ite_eq_left a]
    rfl
  | succ t =>
    rw [druggetTip,ite_eq_left b]

noncomputable def druggetVisit (t x z : ℕ) : ℝ := flag (HallandOut z ∧ HallandSeen t x z)
noncomputable def druggetEvent (x z : ℕ) : ℝ := flag (HallandOut z ∧ x = z)

lemma drugget_initial (x z : ℕ) : druggetVisit 0 x z = druggetEvent x z := by
  simp [druggetVisit,druggetEvent,HallandSeen]

lemma drugget_update (t x z : ℕ) : druggetVisit (t+1) x z = druggetVisit t x z +
    if DruggetNew (t+1) x then flag (collatzStep^[t+1] x = z) else 0 := by
  by_cases a : HallandOut z ∧ HallandSeen t x z
  · have u : DruggetNew (t+1) x → collatzStep^[t+1] x ≠ z := by
      obtain ⟨i,p,e⟩ := a.2
      exact fun q d => q.2 i (by omega) (e.trans d.symm)
    have c : HallandOut z ∧ HallandSeen (t+1) x z := by
      obtain ⟨i,p,e⟩ := a.2
      exact ⟨a.1,i,by omega,e⟩
    by_cases h : DruggetNew (t+1) x
    · simp only [druggetVisit,flag,ite_eq_left a,ite_eq_left c,ite_eq_left h,
        ite_eq_right (u h),add_zero]
    simp [druggetVisit,flag,a,c,h]
  have d : HallandOut z ∧ HallandSeen (t+1) x z ↔
      DruggetNew (t+1) x ∧ collatzStep^[t+1] x = z := by
    constructor
    · rintro ⟨o,i,p,rfl⟩
      obtain rfl : i = t+1 := by
        by_contra v
        exact a ⟨o,i,by omega,rfl⟩
      exact ⟨⟨o,fun j l e => a ⟨o,j,by omega,e⟩⟩,rfl⟩
    rintro ⟨h,rfl⟩
    exact ⟨h.1,t+1,le_rfl,rfl⟩
  by_cases h : DruggetNew (t+1) x <;>
    by_cases v : collatzStep^[t+1] x = z <;>
    simp only [druggetVisit,flag,a,d,h,v,true_and,false_and,ite_true,ite_false,zero_add]

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_point (b : x ∈ S) (z : ℕ) :
    druggetIn S (fun u => flag (x = u)) z = flag (collatzStep x = z) := by
  by_cases e : collatzStep x = z
  · rw [druggetIn,sum_eq_single_of_mem x (mem_filter.mpr ⟨b,e⟩)]
    · simp [flag,e]
    exact fun i _ q => by simp [flag,Ne.symm q]
  rw [druggetIn, sum_eq_zero]
  · simp [flag,e]
  intro i p
  have d : x ≠ i := fun d => e (d.symm ▸ (mem_filter.mp p).2)
  simp [flag,d]

lemma drugget_base (b : HallandOut x → x ∈ S) (o : HallandOut z) :
    druggetIn S (druggetVisit 0 x) z = flag (druggetTip x 0 = z) := by
  by_cases a : HallandOut x
  · have c : druggetVisit 0 x = fun u => flag (x = u) := by
      ext u
      rw [drugget_initial]
      by_cases d : x = u
      · subst u
        simp [druggetEvent,a]
      simp [druggetEvent,d]
    rw [c,drugget_point (b a),druggetTip,ite_eq_left a]
  have c : x ≠ z := fun e => a (e.symm ▸ o)
  have d : druggetVisit 0 x = fun _ => 0 := by
    ext u
    rw [drugget_initial]
    unfold druggetEvent flag
    apply ite_eq_right
    rintro ⟨o',rfl⟩
    exact a o'
  simp [d,druggetTip,a,c,druggetIn,flag]

/-- At every outside site the incoming arrows plus the starting mark
equal the visit indicator plus the single stopped mark. -/
theorem drugget_walk (o : HallandOut z)
    (b : ∀ i ≤ t, HallandOut (collatzStep^[i] x) → collatzStep^[i] x ∈ S) :
    druggetIn S (druggetVisit t x) z + druggetEvent x z =
      druggetVisit t x z + druggetEvent (druggetTip x t) z := by
  induction t with
  | zero =>
    rw [drugget_base (x:=x) (b 0 le_rfl) o,drugget_initial,add_comm]
    simp [druggetEvent,o]
  | succ t ih =>
    specialize ih fun i e => b i (by omega)
    by_cases h : DruggetNew (t+1) x
    · have r : druggetIn S (druggetVisit (t+1) x) z =
          druggetIn S (druggetVisit t x) z + flag (collatzStep^[t+2] x = z) := by
        rw [show collatzStep^[t+2] x = collatzStep (collatzStep^[t+1] x) from
          Function.iterate_succ_apply' _ _ _,← drugget_point (b _ le_rfl h.1)]
        simp only [druggetIn,drugget_update,ite_eq_left h,sum_add_distrib]
      rw [drugget_next (drugget_earlier h)] at ih
      rw [r,drugget_update,ite_eq_left h,drugget_next h]
      simp only [druggetEvent,o,true_and] at ih ⊢
      linarith only [ih]
    have r : druggetVisit (t+1) x = druggetVisit t x := by
      ext i
      rw [drugget_update,ite_eq_right h,add_zero]
    rw [r,druggetTip,ite_eq_right h]
    exact ih

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


/-- Finite support for the product sum. Include zero for exhaustion. -/
def druggetSites (N t : ℕ) :=
  insert 0 ((range N).biUnion fun i => (range (t+1)).image fun j => collatzStep^[j] (i+1))

def druggetBox (N t : ℕ) := insert 4 (druggetSites N (t+1))

lemma drugget_mem (p : i < N) (d : j ≤ t) :
    collatzStep^[j] (i+1) ∈ druggetSites N t :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_range.mpr p,mem_image.mpr
    ⟨j,mem_range.mpr (by omega),rfl⟩⟩)

lemma drugget_sites : druggetSites N t ⊆ druggetBox N t := by
  intro u h
  apply mem_insert_of_mem
  rcases mem_insert.mp h with rfl|e
  · exact mem_insert_self ..
  obtain ⟨i,a,b⟩ := mem_biUnion.mp e
  obtain ⟨j,c,rfl⟩ := mem_image.mp b
  exact drugget_mem (mem_range.mp a) (Nat.le_of_lt (mem_range.mp c))

lemma drugget_maps (u : ℕ) (h : u ∈ druggetSites N t) :
    collatzStep u ∈ druggetBox N t := by
  apply mem_insert_of_mem
  rcases mem_insert.mp h with rfl|e
  · rw [show collatzStep 0 = 0 by decide]
    exact mem_insert_self ..
  obtain ⟨i,a,b⟩ := mem_biUnion.mp e
  obtain ⟨j,c,rfl⟩ := mem_image.mp b
  rw [← Function.iterate_succ_apply' collatzStep j (i+1)]
  exact drugget_mem (mem_range.mp a) (mem_range.mp c)

noncomputable def druggetCount (N t z : ℕ) := ∑ i ∈ range N, druggetVisit t (i+1) z
noncomputable def druggetStart (N z : ℕ) := ∑ i ∈ range N, druggetEvent (i+1) z
noncomputable def druggetEnd (N t z : ℕ) :=
  ∑ i ∈ range N, druggetEvent (druggetTip (i+1) t) z
noncomputable def druggetFlow (N t z : ℕ) :=
  druggetIn (druggetSites N t) (druggetCount N t) z

lemma drugget_support (z : ℕ) (h : z ∉ druggetSites N t) : druggetCount N t z = 0 := by
  refine sum_eq_zero fun i p => ?_
  unfold druggetVisit flag
  apply ite_eq_right
  rintro ⟨_,j,b,rfl⟩
  exact h (drugget_mem (mem_range.mp p) b)

theorem drugget_continuity (o : HallandOut z) (N t : ℕ) :
    druggetFlow N t z + druggetStart N z = druggetCount N t z + druggetEnd N t z := by
  unfold druggetFlow druggetIn druggetStart druggetCount druggetEnd
  rw [sum_comm,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i h => drugget_walk o fun j d _ => drugget_mem (mem_range.mp h) d

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_home (h : ¬ HallandOut z) (N t : ℕ) :
    druggetCount N t z = 0 ∧ druggetStart N z = 0 ∧ druggetEnd N t z = 0 := by
  simp [druggetCount,druggetStart,druggetEnd,druggetVisit,druggetEvent,h,flag]

lemma drugget_credit (h : ¬ HallandOut z) (N t : ℕ) :
    druggetFlow N t z = if z = 4 then druggetCount N t 8 else 0 := by
  unfold druggetFlow
  rw [drugget_even drugget_support]
  have u : z = 1 ∨ z = 2 ∨ z = 4 := by unfold HallandOut at h; tauto
  have b : druggetIn (druggetSites N t) (fun x =>
      if Odd x then druggetCount N t x else 0) z = 0 := by
    refine sum_eq_zero fun x p => ?_
    split
    · rename_i o
      have := (gambier_branch o).1.symm.trans (mem_filter.mp p).2
      have := o.pos
      exact (drugget_home (by unfold HallandOut; omega : ¬HallandOut x) N t).1
    rfl
  rw [b,add_zero]
  split
  · subst z
    rfl
  exact (drugget_home (by unfold HallandOut; omega : ¬HallandOut (2*z)) N t).1

noncomputable def druggetGain (N t z : ℕ) :=
  druggetEnd N t z * (2 * druggetCount N t z + druggetEnd N t z)

noncomputable def druggetCost (N t z : ℕ) :=
  druggetStart N z * (2 * druggetFlow N t z + druggetStart N z)

lemma drugget_square (N t z : ℕ) :
    druggetFlow N t z ^ 2 = druggetCount N t z ^ 2 +
      (if z = 4 then druggetCount N t 8 ^ 2 else 0) +
      druggetGain N t z - druggetCost N t z := by
  unfold druggetGain druggetCost
  by_cases a : HallandOut z
  · rw [ite_eq_right a.2.2]
    have d := congrArg (fun b : ℝ => b^2) (drugget_continuity a N t)
    linarith only [d]
  obtain ⟨p,q,d⟩ := drugget_home a N t
  rw [p,q,d,drugget_credit a]
  split <;> ring

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


noncomputable def druggetProducts (N t : ℕ) :=
  ∑ x ∈ druggetSites N t, druggetPair (druggetCount N t) x

noncomputable def druggetEnergy (N t : ℕ) := ∑ z ∈ druggetBox N t, druggetGain N t z

noncomputable def druggetPrice (N t : ℕ) := ∑ z ∈ druggetBox N t, druggetCost N t z

/-- Two-parent products at date t, including multiples of three, against
the marks at the next date. Only the starting sites charge a price. -/
theorem drugget_identity (N t : ℕ) :
    druggetProducts N t - druggetCount N t 8 ^ 2 = druggetEnergy N t - druggetPrice N t := by
  have a : ∑ z ∈ druggetBox N t, druggetFlow N t z ^ 2 =
      (∑ x ∈ druggetSites N t, druggetCount N t x ^ 2) + druggetProducts N t :=
    drugget_cross drugget_support drugget_maps
  have b : (∑ z ∈ druggetBox N t, if z = 4 then druggetCount N t 8 ^ 2 else 0) =
      druggetCount N t 8 ^ 2 := by
    rw [sum_eq_single_of_mem 4 (show 4 ∈ druggetBox N t from mem_insert_self ..),ite_eq_left rfl]
    exact fun z _ d => ite_eq_right d
  have d : (∑ x ∈ druggetSites N t, druggetCount N t x ^ 2) =
      ∑ z ∈ druggetBox N t, druggetCount N t z ^ 2 :=
    sum_subset drugget_sites fun i _ q => by rw [drugget_support _ q]; norm_num
  simp_rw [drugget_square] at a
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,b,d] at a
  unfold druggetEnergy druggetPrice
  linarith only [a]

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_under (x : ℕ) (A : Finset ℕ) :
    (∑ z ∈ A, flag (x = z)) ≤ 1 := by
  by_cases b : x ∈ A
  · rw [sum_eq_single_of_mem x b]
    · simp [flag]
    exact fun z _ d => by simp [flag,Ne.symm d]
  rw [sum_eq_zero]
  · norm_num
  exact fun z p => by simp [flag,show x ≠ z from fun d => b (d.symm ▸ p)]

lemma drugget_visits (t x : ℕ) (A : Finset ℕ) :
    (∑ z ∈ A, druggetVisit t x z) ≤ (t:ℝ) + 1 := by
  induction t with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    refine le_trans (sum_le_sum fun z _ => ?_) (drugget_under x A)
    rw [drugget_initial]
    by_cases b : HallandOut z <;> simp [druggetEvent,b,flag] <;> split <;> norm_num
  | succ t ih =>
    simp_rw [drugget_update]
    rw [sum_add_distrib,Nat.cast_succ]
    refine add_le_add ih ?_
    by_cases b : DruggetNew (t+1) x
    · simp only [ite_eq_left b]
      exact drugget_under _ _
    simp [b]

lemma drugget_budget (N t : ℕ) (A : Finset ℕ) :
    (∑ z ∈ A, druggetCount N t z) ≤ (N:ℝ) * (t+1:ℝ) := by
  unfold druggetCount
  rw [sum_comm]
  exact (sum_le_sum fun i _ => drugget_visits t (i+1) A).trans_eq
    (by simp [mul_add])

lemma drugget_start_sum (N : ℕ) (A : Finset ℕ) :
    (∑ z ∈ A, druggetStart N z) ≤ N := by
  have b : druggetStart N = druggetCount N 0 := by
    ext z
    simp [druggetStart,druggetCount,drugget_initial]
  rw [b]
  simpa using drugget_budget N 0 A

lemma drugget_start_unit (N z : ℕ) : druggetStart N z ≤ 1 := by
  unfold druggetStart
  rcases Nat.eq_zero_or_pos z with rfl|p
  · simp [druggetEvent,flag]
  by_cases c : z ≤ N
  · rw [sum_eq_single_of_mem (z-1) (show z - 1 ∈ range N from mem_range.mpr (by omega))]
    · unfold druggetEvent flag
      split <;> norm_num
    intro j _ d
    simp [druggetEvent,flag,show j+1 ≠ z by omega]
  rw [sum_eq_zero]
  · norm_num
  intro j h
  have := mem_range.mp h
  simp [druggetEvent,flag,show j+1 ≠ z by omega]

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_nn (N t z : ℕ) :
    0 ≤ druggetCount N t z ∧ 0 ≤ druggetStart N z ∧ 0 ≤ druggetEnd N t z := by
  refine ⟨sum_nonneg fun _ _ => ?_,sum_nonneg fun _ _ => ?_,sum_nonneg fun _ _ => ?_⟩ <;>
    simp only [druggetVisit,druggetEvent,flag] <;> split <;> norm_num

lemma drugget_bounds (N t z : ℕ) :
    0 ≤ druggetGain N t z ∧ 0 ≤ druggetCost N t z ∧
    druggetCost N t z ≤ 2 * druggetFlow N t z + druggetStart N z := by
  obtain ⟨p,q,d⟩ := drugget_nn N t z
  have a : 0 ≤ druggetFlow N t z := sum_nonneg fun i _ => (drugget_nn N t i).1
  have b : 0 ≤ 2 * druggetFlow N t z + druggetStart N z := by positivity
  unfold druggetGain druggetCost
  exact ⟨by positivity,by positivity,mul_le_of_le_one_left b (drugget_start_unit ..)⟩

theorem drugget_price (N t : ℕ) :
    0 ≤ druggetEnergy N t ∧ 0 ≤ druggetPrice N t ∧
    druggetPrice N t ≤ N * (2*(t:ℝ)+3) := by
  refine ⟨sum_nonneg fun z _ => (drugget_bounds N t z).1,
    sum_nonneg fun z _ => (drugget_bounds N t z).2.1,?_⟩
  have a : (∑ z ∈ druggetBox N t, druggetFlow N t z) ≤ (N:ℝ) * (t+1:ℝ) := by
    unfold druggetFlow
    rw [drugget_sum _ drugget_maps]
    exact drugget_budget ..
  refine le_trans (sum_le_sum fun z _ => (drugget_bounds N t z).2.2) ?_
  rw [sum_add_distrib,← mul_sum]
  linarith only [a,drugget_start_sum N (druggetBox N t)]

theorem drugget_bracket (N t : ℕ) :
    druggetEnergy N t - N * (2*(t:ℝ)+3) ≤ druggetProducts N t - druggetCount N t 8 ^ 2 ∧
    druggetProducts N t - druggetCount N t 8 ^ 2 ≤ druggetEnergy N t := by
  rw [drugget_identity]
  obtain ⟨_,a,b⟩ := drugget_price N t
  exact ⟨sub_le_sub_left b _,sub_le_self _ a⟩

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_double (a : 3 ∣ z) (v : collatzStep^[i] x = z) : x = 2^i*z := by
  induction i generalizing z with
  | zero =>
    simpa using v
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at v
    have r : collatzStep^[i] x = 2*z := by
      rw [collatzStep] at v
      split at v
      next h => rw [Nat.even_iff] at h; omega
      omega
    rw [ih (z:=2*z) (by omega) r,pow_succ,mul_assoc]

lemma drugget_count (N t z : ℕ) :
    druggetCount N t z = (#((range N).filter fun j =>
      HallandOut z ∧ HallandSeen t (j+1) z):ℝ) := by
  unfold druggetCount druggetVisit flag
  rw [← sum_boole]
  exact sum_congr rfl fun j _ => by by_cases h : HallandOut z ∧ HallandSeen t (j+1) z <;> simp [h]

lemma drugget_multiple (a : 3 ∣ z) (N t : ℕ) : druggetCount N t z ≤ (t:ℝ)+1 := by
  have b : ((range N).filter fun j => HallandOut z ∧ HallandSeen t (j+1) z) ⊆
      (range (t+1)).image (fun i => 2^i*z-1) := by
    intro x h
    obtain ⟨_,_,j,d,r⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),by have := drugget_double a r; omega⟩
  have h := (card_le_card b).trans card_image_le
  rw [card_range] at h
  rw [drugget_count]
  exact_mod_cast h

noncomputable def druggetUnits (N t : ℕ) :=
  ∑ x ∈ druggetSites N t, if 3 ∣ x then 0 else druggetPair (druggetCount N t) x

lemma drugget_pair_nonneg (N t x : ℕ) : 0 ≤ druggetPair (druggetCount N t) x := by
  unfold druggetPair
  split
  · exact mul_nonneg (mul_nonneg (by norm_num) (drugget_nn ..).1) (drugget_nn ..).1
  exact le_rfl

lemma drugget_cost_multiple (N t x : ℕ) :
    druggetPair (druggetCount N t) x -
      (if 3 ∣ x then 0 else druggetPair (druggetCount N t) x) ≤
    2*((t:ℝ)+1) * druggetCount N t (6*x+2) := by
  have b := (drugget_nn N t (6*x+2)).1
  split
  · rename_i h
    rw [sub_zero,druggetPair]
    split
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (drugget_multiple h N t) (by norm_num)) b
    positivity
  rw [sub_self]
  positivity

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


theorem drugget_omission (N t : ℕ) :
    0 ≤ druggetProducts N t - druggetUnits N t ∧
    druggetProducts N t - druggetUnits N t ≤ 2*N*((t:ℝ)+1)^2 := by
  unfold druggetProducts druggetUnits
  constructor
  · rw [sub_nonneg]
    exact sum_le_sum fun x _ => by split; exact drugget_pair_nonneg ..; exact le_rfl
  have b : (∑ x ∈ druggetSites N t, druggetCount N t (6*x+2)) ≤ (N:ℝ) * (t+1:ℝ) := by
    have d : Set.InjOn (fun x : ℕ => 6*x+2) (↑(druggetSites N t) : Set ℕ) :=
      fun x _ y _ h => by dsimp at h; omega
    rw [← sum_image d]
    exact drugget_budget ..
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum fun x _ => drugget_cost_multiple N t x) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*((t:ℝ)+1))).trans_eq (by ring)

/-- Removing the odd multiples of three while retaining a uniform
finite comparison. Every term in the error is on the same side. -/
theorem drugget_compare (N t : ℕ) :
    0 ≤ druggetEnergy N t - (druggetUnits N t - druggetCount N t 8 ^ 2) ∧
    druggetEnergy N t - (druggetUnits N t - druggetCount N t 8 ^ 2) ≤
      N * (2*((t:ℝ)+1)^2 + 2*t+3) := by
  obtain ⟨a,b⟩ := drugget_omission N t
  obtain ⟨c,d⟩ := drugget_bracket N t
  constructor <;> linarith only [a,b,c,d]

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_mid (a : 1 < N) (o : HallandOut z) :
    druggetCount N (hallandCenter N) z = (jaconetteCount N z:ℝ) := by
  have b : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (div_left_inj₀ b.ne').mp
  rw [← jaconette_seen a,drugget_count,noonShare,positiveStartsFraction]
  congr 3
  apply filter_congr
  intro i _
  exact (and_iff_right o).trans (halland_center a _ _).symm

lemma drugget_mid_pair (a : 1 < N) (x : ℕ) :
    (if 3 ∣ x then 0 else druggetPair (druggetCount N (hallandCenter N)) x) =
    (jaconetteRow N x:ℝ) := by
  unfold druggetPair jaconetteRow
  by_cases b : 3 ∣ x
  · simp [b]
  by_cases p : Odd x
  · by_cases d : x = 1
    · subst x
      simp [(drugget_home (by unfold HallandOut; decide : ¬HallandOut 1) N (hallandCenter N)).1]
    have h : HallandOut x := by unfold HallandOut; rw [Nat.odd_iff] at p; omega
    have q : HallandOut (6*x+2) := by have := p.pos; unfold HallandOut; omega
    rw [ite_eq_right b,ite_eq_left p,ite_eq_left (And.intro p (And.intro b d)),
      drugget_mid a h,drugget_mid a q]
    push_cast
    rfl
  simp [p]

def druggetList (N : ℕ) := druggetSites N (hallandCenter N)

lemma drugget_mid_score (a : 1 < N) :
    jaconetteScore N (druggetList N) = 4/(N:ℝ)^2 *
      (druggetUnits N (hallandCenter N) - druggetCount N (hallandCenter N) 8 ^ 2) := by
  unfold jaconetteScore jaconetteLoad druggetList druggetUnits
  rw [Nat.cast_sum,drugget_mid a (by unfold HallandOut; decide : HallandOut 8)]
  simp_rw [drugget_mid_pair a]

lemma drugget_cover (z : ℕ) : ∀ᶠ n in atTop, z ∈ druggetList n := by
  filter_upwards [eventually_ge_atTop z] with n p
  cases z with
  | zero => exact mem_insert_self ..
  | succ z => exact drugget_mem (i:=z) (j:=0) p (Nat.zero_le _)

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


lemma drugget_log : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop (2^b)).mono fun _ d => Nat.le_log_of_pow_le (by decide) d

lemma drugget_scale (a : 1 < N) :
    4 * (2*((hallandCenter N:ℝ)+1)^2 + 2*hallandCenter N + 3) ≤
      3200 * (Nat.log 2 N:ℝ)^2 := by
  have b : (1:ℝ) ≤ (Nat.log 2 N:ℝ) := by
    exact_mod_cast Nat.le_log_of_pow_le (b:=2) (x:=1) (by decide) (by omega : 2^1 ≤ N)
  have d : hallandCenter N ≤ 9 * (Nat.log 2 N + 1) := Nat.findGreatest_le _
  have h : (hallandCenter N:ℝ) ≤ 9 * ((Nat.log 2 N:ℝ)+1) := by exact_mod_cast d
  have e : (hallandCenter N:ℝ)+1 ≤ 19 * (Nat.log 2 N:ℝ) := by linarith
  have p := pow_le_pow_left₀ (by positivity) e 2
  nlinarith only [p,h,b]

noncomputable def druggetScaled (N : ℕ) :=
  4/(N:ℝ)^2 * druggetEnergy N (hallandCenter N)

lemma drugget_normalize (a : 0 < X) (v : X ≤ Y) (b : 4*Z ≤ 3200*W^2)
    (c : 0 ≤ U₀ ∧ U₀ ≤ Y*Z) :
    0 ≤ 4/Y^2 * U₀ ∧ 4/Y^2 * U₀ ≤ 3200 * (W^2 / X) := by
  have y := a.trans_le v
  refine ⟨mul_nonneg (by positivity) c.1,le_trans (mul_le_mul_of_nonneg_left c.2 (by positivity)) ?_⟩
  rw [← mul_div_assoc]
  refine le_trans (b:=4*Z / Y) ?_ ?_
  · exact le_of_eq (by field_simp)
  exact div_le_div₀ (by positivity) b a v

theorem drugget_error (a : 1 < N) :
    0 ≤ druggetScaled N - jaconetteScore N (druggetList N) ∧
    druggetScaled N - jaconetteScore N (druggetList N) ≤
      3200 * ((Nat.log 2 N:ℝ)^2 / 2^(Nat.log 2 N)) := by
  rw [druggetScaled,drugget_mid_score a,← mul_sub]
  have h : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  exact drugget_normalize (by positivity) h (drugget_scale a) (drugget_compare N (hallandCenter N))

end CollatzConjecture.Ceiling.StoppedVisitEnergy

namespace CollatzConjecture.Ceiling.StoppedVisitEnergy
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier EndpointPrefixSwap
open BilinearVisitTest (gambier_branch gambierScore gambier_sign)
open FiniteVisitProducts CommonSetClockLaw
open InverseSquareAgreement (denim_double)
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


/-- The nonnegative energy and the signed parent test have the same limit. -/
theorem drugget_limit (p : DensityList f) :
    Tendsto druggetScaled atTop (𝓝 (gambierScore f)) := by
  have b := jaconette_finite p tendsto_id drugget_cover
  have v := ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).comp
    drugget_log).const_mul 3200
  rw [mul_zero] at v
  have d : Tendsto (fun n => druggetScaled n - jaconetteScore n (druggetList n)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 1] with n a
    · exact (drugget_error a).1
    exact (drugget_error a).2
  have g := d.add b
  rw [zero_add] at g
  exact g.congr fun n => sub_add_cancel _ _

theorem drugget_test :
    Tendsto druggetScaled atTop (𝓝 0) ↔ ∀ n : ℕ, 0 < n → ∃ j, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  have h := drugget_limit p
  rw [← gambier_sign p]
  constructor
  · intro d
    exact le_of_eq (tendsto_nhds_unique h d)
  intro d
  have v : 0 ≤ gambierScore f := ge_of_tendsto' h (fun n : ℕ =>
    mul_nonneg (by positivity : 0 ≤ 4/(n:ℝ)^2) (drugget_price n (hallandCenter n)).1)
  exact (le_antisymm d v) ▸ h

end CollatzConjecture.Ceiling.StoppedVisitEnergy
