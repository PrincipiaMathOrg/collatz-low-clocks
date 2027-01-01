import Collatz.Community.Ledger.PairGradeComparison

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
# Uniform control of all starts in one consecutive window

Take x through any full period of length 2^n. Read n common
low bits and keep one copy per distinct pair (odd count, endpoint)
on x, ..., x+R. For R < 2^m and m positive, uniformly in the
location and size of the window, the following hold.

* kaki_law. The fraction with more than one remaining form
  is at most C*m/sqrt(n+1). For n at least an absolute multiple
  of m, the expected number of extra forms has the same upper.
* kaki_exception. Through N starts, a single exceptional set of
  size at most 2^n*K+1+C*m*(N+2^n)/sqrt(n+1) works for all labels
  invariant at arguments above K.
* kaki_labels and kaki_landings. Outside that set the entire window
  has one label. This includes the first odd landing at K or none.

The key is to retain distinct forms at each prefix, absorb their
count into a contracting square-root sum, then sort by grade.
This is the upper argument of n-11915e261e. It uses PairMergeRate
and PairGradeComparison, the community shortcut and jtsonis's pair
chain. See Anton Shakov n-ee39a1208b for ordered cuts and
Matthew Hart n-1a27af09be for a different translated-interval problem.
No assertion of separation of eventual labels is made.
-/

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

/-- A common low bit is exposed on the entire finite set of remaining
affine forms. Equal forms are henceforth represented only once. -/
def figArm (i : ℕ) (v : CitrusArm) : CitrusArm :=
  let x := v.2+3^v.1*i
  (v.1+x%2,shortcutStep x)

def figNext (i : ℕ) (L : Finset CitrusArm) : Finset CitrusArm :=
  L.image (figArm i)

def figImage (L : Finset CitrusArm) (i n : ℕ) : Finset CitrusArm :=
  L.image (fun v => citrusRead v i n)

noncomputable def figCentre (q : ℝ) (v : CitrusArm) :=
  (v.2:ℝ) - 3^v.1*q

noncomputable def figSize (q : ℝ) (v : CitrusArm) :=
  Real.sqrt |figCentre q v|

noncomputable def figTotal (q : ℝ) (L : Finset CitrusArm) :=
  ∑ v ∈ L, figSize q v

def FigHeight (m : ℕ) (L : Finset CitrusArm) := ∀ v ∈ L, v.1 ≤ m

lemma fig_pos (q : ℝ) (v : CitrusArm) : 0 ≤ figSize q v := Real.sqrt_nonneg _

lemma fig_total_pos (q : ℝ) (L : Finset CitrusArm) : 0 ≤ figTotal q L :=
  sum_nonneg fun _ _ => fig_pos _ _

lemma fig_next_height {L : Finset CitrusArm} (g : FigHeight m L) (i : ℕ) :
    FigHeight (m+1) (figNext i L) := by
  intro v t
  obtain ⟨w,h,rfl⟩ := mem_image.mp t
  have a := g w h
  simp only [figArm]
  omega

lemma fig_next_live {L : Finset CitrusArm} (g : L.Nonempty) (i : ℕ) :
    (figNext i L).Nonempty := g.image _

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma fig_read (v : CitrusArm) (i j n : ℕ) :
    citrusRead v (i+2*j) (n+1) = citrusRead (figArm i v) j n := by
  let x := v.2+3^v.1*i
  have t : v.2+3^v.1*(i+2*j)=x+2*(3^v.1*j) := by unfold x;ring
  have e : shortcutStep (x+2*(3^v.1*j)) = shortcutStep x + 3^(v.1+x%2)*j := by
    rw [shortcutStep_add_two_mul,pow_add]
    rcases Nat.mod_two_eq_zero_or_one x with a|a
    · simp [a]
    simp [a];ring
  change citrusRead v (i+2*j) (n+1) = citrusRead (v.1+x%2,shortcutStep x) j n
  simp only [citrusRead,t,shortcutOddCount_succ_mod,Function.iterate_succ_apply,e]
  have z : (x+2*(3^v.1*j))%2=x%2 := by omega
  rw [z];congr 1;omega

lemma fig_branch (L : Finset CitrusArm) (i j n : ℕ) :
    figImage L (i+2*j) (n+1) = figImage (figNext i L) j n := by
  simp only [figImage,figNext,image_image,fig_read,Function.comp_def]

noncomputable def figCost (L : Finset CitrusArm) (n : ℕ) :=
  ∑ i ∈ range (2^n), (((figImage L i n).card:ℝ)-1)

lemma fig_split (L : Finset CitrusArm) (n : ℕ) :
    figCost L (n+1) = figCost (figNext 0 L) n + figCost (figNext 1 L) n := by
  rw [figCost,pow_succ',split_range_bits]
  have t (j : ℕ) : figImage L (2*j) (n+1) = figImage (figNext 0 L) j n := by
    simpa using fig_branch L 0 j n
  simp only [figCost,t,fig_branch]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma fig_even (v : CitrusArm) (q : ℝ) (i : ℕ) (g : (v.2+3^v.1*i)%2=0) :
    figCentre ((q+i)/2) (figArm i v) = figCentre q v/2 := by
  let x := v.2+3^v.1*i
  have t : 2*shortcutStep x = x := by
    rw [shortcutStep_of_mod_two_eq_zero g];unfold x;omega
  have e : 2*(shortcutStep x:ℝ) = v.2+3^v.1*(i:ℝ) := by exact_mod_cast t
  simp only [figCentre,figArm,g,add_zero]
  dsimp only [x] at e
  linarith only [e]

lemma fig_odd (v : CitrusArm) (q : ℝ) (i : ℕ) (g : (v.2+3^v.1*i)%2=1) :
    figCentre ((q+i)/2) (figArm i v) = (3*figCentre q v+1)/2 := by
  let x := v.2+3^v.1*i
  have t : 2*shortcutStep x = 3*x+1 := by
    rw [shortcutStep_of_mod_two_eq_one g];unfold x;omega
  have e : 2*(shortcutStep x:ℝ) = 3*((v.2:ℝ)+3^v.1*(i:ℝ))+1 := by exact_mod_cast t
  simp only [figCentre,figArm,g,pow_succ]
  dsimp only [x] at e
  linarith only [e]

lemma fig_cost_flip (v : CitrusArm) (q : ℝ) :
    figSize ((q+0)/2) (figArm 0 v) + figSize ((q+1)/2) (figArm 1 v) =
    Real.sqrt |figCentre q v/2| + Real.sqrt |(3*figCentre q v+1)/2| := by
  have p := Nat.odd_iff.mp (Odd.pow (n:=v.1) (show Odd (3:ℕ) from ⟨1,rfl⟩))
  by_cases a : (v.2+3^v.1*0)%2=0
  · have b : (v.2+3^v.1*1)%2=1 := by simp at a ⊢;omega
    simpa only [figSize,Nat.cast_zero,Nat.cast_one] using
      congrArg₂ (·+·) (congrArg (fun x : ℝ => Real.sqrt |x|) (fig_even v q 0 a))
        (congrArg (fun x : ℝ => Real.sqrt |x|) (fig_odd v q 1 b))
  have b : (v.2+3^v.1*1)%2=0 := by simp at a ⊢;omega
  rw [add_comm]
  simpa only [figSize,Nat.cast_zero,Nat.cast_one] using
    congrArg₂ (·+·) (congrArg (fun x : ℝ => Real.sqrt |x|) (fig_even v q 1 b))
      (congrArg (fun x : ℝ => Real.sqrt |x|) (fig_odd v q 0 (by omega)))

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma loquat_coin (x : ℝ) :
    Real.sqrt |x/2| + Real.sqrt |(3*x+1)/2| ≤ 2*((49/50)*Real.sqrt |x|+1) := by
  have p := abs_nonneg x
  have q := Real.sqrt_nonneg |x|
  have a : Real.sqrt |x/2| ≤ 71/100 * Real.sqrt |x| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt p]
    linarith only [p]
  have b : Real.sqrt |(3*x+1)/2| ≤ 5/4 * Real.sqrt |x| + 1 := by
    have t := abs_add_le (3*x) 1
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_one] at t
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [add_sq,mul_pow,Real.sq_sqrt p]
    linarith only [p,q,t]
  linarith only [a,b]

lemma loquat_one (v : CitrusArm) (q : ℝ) :
    figSize ((q+0)/2) (figArm 0 v) + figSize ((q+1)/2) (figArm 1 v) ≤
      2*((49/50)*figSize q v+1) := by
  rw [fig_cost_flip];exact loquat_coin _

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma loquat_child (q : ℝ) (i : ℕ) (L : Finset CitrusArm) :
    figTotal q (figNext i L) ≤ ∑ v ∈ L, figSize q (figArm i v) :=
  sum_image_le_of_nonneg (fun _ _ => fig_pos _ _)

lemma loquat_sum (q : ℝ) (L : Finset CitrusArm) :
    figTotal ((q+0)/2) (figNext 0 L) + figTotal ((q+1)/2) (figNext 1 L) ≤
    2*((49/50)*figTotal q L + L.card) := by
  refine (add_le_add (loquat_child _ _ _) (loquat_child _ _ _)).trans ?_
  rw [← sum_add_distrib]
  refine (sum_le_sum (s:=L) (fun v _ => loquat_one v q)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,figTotal]

lemma loquat_gap {v w : CitrusArm} {q : ℝ} (g : v.1 = w.1)
    (a : |figCentre q v| ≤ 10000) (b : |figCentre q w| ≤ 10000)
    (h : v.2%30000 = w.2%30000) : v=w := by
  rw [figCentre,g,abs_le] at a
  rw [figCentre,abs_le] at b
  have t : v.2 ≤ w.2+20000 := by
    have e : (v.2:ℝ) ≤ w.2+20000 := by linarith only [a.2,b.1]
    exact_mod_cast e
  have d : w.2 ≤ v.2+20000 := by
    have e : (w.2:ℝ) ≤ v.2+20000 := by linarith only [a.1,b.2]
    exact_mod_cast e
  exact Prod.ext g (by omega)

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

noncomputable def loquatSmall (q : ℝ) (L : Finset CitrusArm) :=
  L.filter fun v => |figCentre q v| ≤ 10000

lemma loquat_small {L : Finset CitrusArm} (g : FigHeight m L) (q : ℝ) :
    (loquatSmall q L).card ≤ 30000*(m+1) := by
  let A := range (m+1) ×ˢ range 30000
  have t : A.card = 30000*(m+1) := by rw [card_product,card_range,card_range,mul_comm]
  rw [← t]
  apply card_le_card_of_injOn (fun v => (v.1,v.2%30000))
  · intro v h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (g v (mem_filter.mp h).1)),
      mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  intro v hv w hw e
  have p := Prod.mk.inj e
  exact loquat_gap p.1 (mem_filter.mp hv).2 (mem_filter.mp hw).2 p.2

lemma loquat_count {L : Finset CitrusArm} (g : FigHeight m L) (q : ℝ) :
    (L.card:ℝ) ≤ 30000*(m+1)+figTotal q L/100 := by
  let G := fun v => 10000 < |figCentre q v|
  have t (v : CitrusArm) (h : v ∈ L.filter G) : (100:ℝ) ≤ figSize q v := by
    have e : 10000 < |figCentre q v| := (mem_filter.mp h).2
    exact (Real.le_sqrt (by norm_num) (abs_nonneg _)).mpr (by linarith only [e])
  have d := (sum_le_sum t).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset G L) (fun v _ _ => fig_pos q v))
  rw [sum_const,nsmul_eq_mul] at d
  have p : (loquatSmall q L).card + (L.filter G).card = L.card := by
    simpa only [loquatSmall,G,not_le] using
      card_filter_add_card_filter_not (s:=L) (fun v => |figCentre q v| ≤ 10000)
  have f : ((loquatSmall q L).card:ℝ) ≤ 30000*(m+1) := by
    exact_mod_cast loquat_small g q
  rw [← p,Nat.cast_add,figTotal]
  linarith only [d,f]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

/-- The factor 99/100 is deliberately loose. The count of distinct forms
is paid for by their spacing at each grade before taking the next bit. -/
theorem loquat_drift {L : Finset CitrusArm} (g : FigHeight m L) (q : ℝ) :
    figTotal ((q+0)/2) (figNext 0 L) + figTotal ((q+1)/2) (figNext 1 L) ≤
      2*((99/100)*figTotal q L + 30000*(m+1)) := by
  linarith only [loquat_sum q L,loquat_count g q]

lemma loquat_height {L : Finset CitrusArm} (g : FigHeight m L) (q : ℝ) :
    (L.card:ℝ) ≤ 30000*(m+1)+figTotal q L := by
  linarith only [loquat_count g q,fig_total_pos q L]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma jackfruit_offset {v w : CitrusArm} (g : v.1 ≤ w.1) (q : ℝ) :
    ((citrusSite v w).2:ℝ) = figCentre q w + 1 -
      (3:ℝ)^(w.1-v.1)*(figCentre q v + 1) := by
  simp only [citrusSite,figCentre]
  push_cast
  have t : (3:ℝ)^w.1 = 3^(w.1-v.1)*3^v.1 := by rw [← pow_add,Nat.sub_add_cancel g]
  rw [t];ring

lemma jackfruit_size {v w : CitrusArm} (g : v.1 ≤ w.1) (q : ℝ) :
    ((citrusSite v w).2.natAbs:ℝ) ≤
      (3:ℝ)^(w.1-v.1)*(2+|figCentre q v|+|figCentre q w|) := by
  let a := (3:ℝ)^(w.1-v.1)
  have f : 1 ≤ a := one_le_pow₀ (by norm_num)
  have d (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [d,jackfruit_offset g q]
  have z (x : ℝ) : |x+1| ≤ |x|+1 := by simpa using abs_add_le x 1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^(w.1-v.1))]
  have e := (z (figCentre q w)).trans
    (le_mul_of_one_le_left (by positivity) f)
  have h := mul_le_mul_of_nonneg_left (z (figCentre q v)) (zero_le_one.trans f)
  dsimp only [a] at e h
  linarith only [e,h]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma jackfruit_bits {v w : CitrusArm} (g : v.1 ≤ w.1) (q : ℝ) :
    ∃ d : ℕ, (citrusSite v w).2.natAbs ≤ 3^(citrusSite v w).1*2^d ∧
      Real.sqrt d ≤ 2+figSize q v+figSize q w := by
  let c := 2+|figCentre q v|+|figCentre q w|
  let d := ⌊c⌋₊+1
  have p : c < (d:ℝ) := by simpa [d] using Nat.lt_floor_add_one c
  have z : (d:ℝ) ≤ c+1 := by
    unfold d
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by unfold c;positivity)) le_rfl
  have u : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  refine ⟨d,?_,?_⟩
  · have t := (jackfruit_size g q).trans
      (mul_le_mul_of_nonneg_left (p.le.trans u) (by positivity))
    exact_mod_cast t
  rw [Real.sqrt_le_iff]
  have a := fig_pos q v
  have b := fig_pos q w
  refine ⟨by positivity,?_⟩
  have y (x : CitrusArm) : figSize q x ^ 2 = |figCentre q x| := Real.sq_sqrt (abs_nonneg _)
  unfold c at z
  linarith only [a,b,z,y v,y w,mul_nonneg a b]

noncomputable def jackfruitCharge (q : ℝ) (v : CitrusArm) := 2+figSize q v

lemma jackfruit_pos (q : ℝ) (v : CitrusArm) : 0 ≤ jackfruitCharge q v :=
  add_nonneg (by norm_num) (fig_pos q v)

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

noncomputable def jackfruitDiff (v w : CitrusArm) (n : ℕ) :=
  ∑ i ∈ range (2^n), bitMark (citrusRead v i n ≠ citrusRead w i n)

lemma jackfruit_pair {v w : CitrusArm} (g : v.1 ≤ w.1) (c : 1 ≤ C) (rate : CitrusRate C)
    (q : ℝ) (n : ℕ) :
    Real.sqrt ((n:ℝ)+1)*jackfruitDiff v w n ≤
      C*(2:ℝ)^n*(jackfruitCharge q v + jackfruitCharge q w + w.1 - v.1) := by
  obtain ⟨d,a,p⟩ := jackfruit_bits g q
  have t := rate (citrusSite v w) d n a
  have x : bitSize (citrusSite v w) d ≤
      jackfruitCharge q v + jackfruitCharge q w + w.1 - v.1 := by
    change 1 + ((w.1-v.1:ℕ):ℝ) + Real.sqrt d ≤ _
    simp only [Nat.cast_sub g,jackfruitCharge]
    linarith only [p]
  have u := t.trans (mul_le_mul_of_nonneg_left x (by linarith))
  rw [jackfruitDiff,citrus_block g,mul_left_comm,mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left u (by positivity)

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma jackfruit_step {L : Finset CitrusArm} {w : CitrusArm} (p : w ∈ L)
    (v : CitrusArm) (i n : ℕ) :
    ((figImage (insert v L) i n).card:ℝ)-1 ≤
    ((figImage L i n).card:ℝ)-1 + bitMark (citrusRead v i n ≠ citrusRead w i n) := by
  rw [figImage,image_insert]
  by_cases a : citrusRead v i n = citrusRead w i n
  · have t : citrusRead v i n ∈ figImage L i n := mem_image.mpr ⟨w,p,a.symm⟩
    unfold figImage at t
    rw [insert_eq_of_mem t]
    exact le_add_of_nonneg_right (bit_bounds _).1
  rw [bitMark,ite_eq_left a]
  have t := card_insert_le (citrusRead v i n) (figImage L i n)
  have f : ((insert (citrusRead v i n) (figImage L i n)).card:ℝ) ≤
      (figImage L i n).card+1 := by exact_mod_cast t
  unfold figImage at f ⊢
  linarith only [f]

lemma jackfruit_merge {L : Finset CitrusArm} {w : CitrusArm} (p : w ∈ L)
    (v : CitrusArm) (n : ℕ) :
    figCost (insert v L) n ≤ figCost L n + jackfruitDiff v w n := by
  rw [figCost,figCost,jackfruitDiff,← sum_add_distrib]
  exact sum_le_sum fun i _ => jackfruit_step p v i n

lemma jackfruit_first (v : CitrusArm) (n : ℕ) :
    figCost {v} n = 0 := by simp [figCost,figImage]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

/-- Removing one least grade charges that form, one copy of the charge
of its successor, and just the difference between their grades. -/
lemma longan_sorted {L : Finset CitrusArm} {v : CitrusArm} (g : FigHeight m L)
    (p : v ∈ L) (a : ∀ w ∈ L, v.1 ≤ w.1)
    (c : 1 ≤ C) (rate : CitrusRate C) (q : ℝ) (n : ℕ) :
    Real.sqrt ((n:ℝ)+1)*figCost L n ≤
      C*(2:ℝ)^n*(2*(∑ w ∈ L, jackfruitCharge q w)-jackfruitCharge q v + m - v.1) := by
  induction L using Finset.strongInductionOn generalizing v with
  | _ L ih =>
    have e : L = insert v (L.erase v) := (insert_erase p).symm
    rcases (L.erase v).eq_empty_or_nonempty with z|z
    · have h := g v p
      have u : (v.1:ℝ) ≤ m := by exact_mod_cast h
      rw [e,z,insert_empty_eq,jackfruit_first,mul_zero,sum_singleton]
      exact mul_nonneg (by positivity) (by linarith only [u,jackfruit_pos q v])
    obtain ⟨w,t,r⟩ := (L.erase v).exists_min_image Prod.fst z
    have d := ih _ (erase_ssubset p) (fun u b => g u (mem_of_mem_erase b)) t r
    have f := jackfruit_pair (a w (mem_of_mem_erase t)) c rate q n
    have h := mul_le_mul_of_nonneg_left (jackfruit_merge t v n)
      (Real.sqrt_nonneg ((n:ℝ)+1))
    rw [insert_erase p] at h
    rw [← sum_erase_add _ _ p]
    linarith only [d,f,h]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

noncomputable def longanPrice (m k : ℕ) (q : ℝ) (L : Finset CitrusArm) :=
  20000000*(2-(99/100:ℝ)^k)*(m+k+1) + 6*(99/100:ℝ)^k * figTotal q L

lemma longan_open {L : Finset CitrusArm} (g : FigHeight m L) (q : ℝ) (v : CitrusArm) :
    2*(∑ w ∈ L, jackfruitCharge q w)-jackfruitCharge q v + m - v.1 ≤
      longanPrice m 0 q L := by
  have a : ∑ w ∈ L, jackfruitCharge q w = (L.card:ℝ)*2 + figTotal q L := by
    simp only [jackfruitCharge,sum_add_distrib,sum_const,nsmul_eq_mul,figTotal]
  rw [a,longanPrice]
  simp only [pow_zero,Nat.cast_zero]
  linarith only [loquat_height g q,jackfruit_pos q v,Nat.cast_nonneg (α:=ℝ) v.1,
    Nat.cast_nonneg (α:=ℝ) m]

lemma longan_step {L : Finset CitrusArm} (g : FigHeight m L) (q : ℝ) (k : ℕ) :
    longanPrice (m+1) k ((q+0)/2) (figNext 0 L) +
    longanPrice (m+1) k ((q+1)/2) (figNext 1 L) ≤
    2 * longanPrice m (k+1) q L := by
  have t := mul_le_mul_of_nonneg_left (loquat_drift g q)
    (show (0:ℝ) ≤ (99/100)^k by positivity)
  have f : (0:ℝ) ≤ (99/100)^k*(m+10*k+11) := by positivity
  simp only [longanPrice,Nat.cast_add,Nat.cast_one,pow_succ]
  linarith only [t,f]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma longan_price {L : Finset CitrusArm} (g : FigHeight m L) (p : L.Nonempty)
    (c : 1 ≤ C) (rate : CitrusRate C) (h k : ℕ) (q : ℝ) :
    Real.sqrt ((h:ℝ)+1)*figCost L (k+h) ≤
      C*(2:ℝ)^(k+h)*longanPrice m k q L := by
  induction k generalizing L m q with
  | zero =>
    rw [zero_add]
    obtain ⟨v,u,a⟩ := L.exists_min_image Prod.fst p
    exact (longan_sorted g u a c rate q h).trans
      (mul_le_mul_of_nonneg_left (longan_open g q v) (by positivity))
  | succ k ih =>
    have d := ih (fig_next_height g 0) (fig_next_live p 0) ((q+0)/2)
    have f := ih (fig_next_height g 1) (fig_next_live p 1) ((q+1)/2)
    have t := mul_le_mul_of_nonneg_left (longan_step g q k)
      (by positivity : 0 ≤ C*(2:ℝ)^(k+h))
    rw [show k+1+h=k+h+1 by omega,fig_split,pow_succ]
    linarith only [d,f,t]

lemma longan_constant :
    ∃ B : ℕ, 0 < B ∧ (99/100:ℝ)^B * 2^20 ≤ 1 := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)
  have f := (t.mul_const ((2:ℝ)^20)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)*2^20 < 1))
  obtain ⟨B,p,e⟩ := ((eventually_gt_atTop 0).and f).exists
  exact ⟨B,p,e.le⟩

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma longan_burn {q : ℝ} {L : Finset CitrusArm} {J : ℕ} (a : 0 < m)
    (b : (99/100:ℝ)^J * 2^20 ≤ 1) (u : figTotal q L ≤ (2:ℝ)^(20*m)) :
    longanPrice m (J*m) q L ≤ (40000000*((J:ℝ)+2)+6)*m := by
  have t := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (99/100:ℝ)^(J*m))
  have p := pow_le_one₀ (by positivity) b (n:=m)
  rw [mul_pow,← pow_mul,← pow_mul] at p
  have f := t.trans p
  have z : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from a)
  have h : 0 ≤ (99/100:ℝ)^(J*m)*((m:ℝ)+J*m+1) := by positivity
  rw [longanPrice,Nat.cast_mul]
  linarith only [f,h,z]

/-- Sum over every residue, with each surviving form counted just once.
The initial collection may be exponentially large. -/
theorem longan_all :
    ∃ (J : ℕ) (C : ℝ), 0 < J ∧ 1 ≤ C ∧
      ∀ (m h : ℕ) (q : ℝ) (L : Finset CitrusArm), 0 < m → FigHeight m L → L.Nonempty →
      figTotal q L ≤ (2:ℝ)^(20*m) →
      Real.sqrt ((h:ℝ)+1)*figCost L (J*m+h) ≤ C*m*(2:ℝ)^(J*m+h) := by
  obtain ⟨J,a,b⟩ := longan_constant
  obtain ⟨C,c,r⟩ := uniform_pair_rate
  refine ⟨J,C*(40000000*((J:ℝ)+2)+6),a,one_le_mul_of_one_le_of_one_le c ?_,?_⟩
  · linarith only [Nat.cast_nonneg (α:=ℝ) J]
  intro m h q L t g p u
  refine (longan_price g p c r h (J*m) q).trans ?_
  refine (mul_le_mul_of_nonneg_left (longan_burn t b u) (by positivity :
    0 ≤ C*(2:ℝ)^(J*m+h))).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

/-- The window x,...,x+R. The number of distinct remaining forms is the
number of distinct (odd count, shortcut state) pairs at date n. -/
def kakiCount (n R x : ℕ) :=
  ((range (R+1)).image (fun j =>
    (shortcutOddCount n (x+j),shortcutStep^[n] (x+j)))).card

def kakiList (x R : ℕ) : Finset CitrusArm :=
  (range (R+1)).image fun j => (0,x+j)

lemma kaki_live (x R : ℕ) : (kakiList x R).Nonempty :=
  (show (range (R+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩).image _

lemma kaki_height (x R m : ℕ) : FigHeight m (kakiList x R) := by
  intro v t
  obtain ⟨j,_,rfl⟩ := mem_image.mp t
  exact Nat.zero_le _

lemma kaki_start (p : R < 2^m) (x : ℕ) :
    figTotal (x:ℝ) (kakiList x R) ≤ (2:ℝ)^(20*m) := by
  have t : (R:ℝ)+1 ≤ (2:ℝ)^m := by exact_mod_cast (show R+1 ≤ 2^m from p)
  have f (v : CitrusArm) (a : v ∈ kakiList x R) : figSize (x:ℝ) v ≤ 2^m := by
    obtain ⟨j,u,rfl⟩ := mem_image.mp a
    have e : j ≤ R := Nat.lt_succ_iff.mp (mem_range.mp u)
    have h : (j:ℝ) ≤ 2^m := by linarith only [t,show (j:ℝ) ≤ R by exact_mod_cast e]
    simp only [figSize,figCentre,pow_zero,one_mul,Nat.cast_add,add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,h.trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩
  have d : ((kakiList x R).card:ℝ) ≤ 2^m := by
    have e : (kakiList x R).card ≤ R+1 := card_image_le.trans_eq (card_range _)
    exact (by exact_mod_cast e : ((kakiList x R).card:ℝ) ≤ R+1).trans t
  have g := sum_le_sum f
  rw [sum_const,nsmul_eq_mul] at g
  refine g.trans ((mul_le_mul_of_nonneg_right d (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma kaki_image (n x R i : ℕ) :
    (figImage (kakiList x R) i n).card = kakiCount n R (x+i) := by
  simp only [figImage,kakiList,image_image,kakiCount,Function.comp_def,citrusRead,pow_zero,
    one_mul,zero_add,add_right_comm x _ i]

noncomputable def kakiTotal (n x R : ℕ) :=
  ∑ i ∈ range (2^n), ((kakiCount n R (x+i):ℝ)-1)

theorem kaki_window :
    ∃ (J : ℕ) (C : ℝ), 0 < J ∧ 1 ≤ C ∧
      ∀ m h R x : ℕ, 0 < m → R < 2^m →
      Real.sqrt ((h:ℝ)+1)*kakiTotal (J*m+h) x R ≤ C*m*(2:ℝ)^(J*m+h) := by
  obtain ⟨J,C,p,c,t⟩ := longan_all
  refine ⟨J,C,p,c,fun m h R x a b => ?_⟩
  have e := t m h x (kakiList x R) a (kaki_height x R m) (kaki_live ..) (kaki_start b x)
  simpa only [kakiTotal,figCost,kaki_image] using e

lemma kaki_one (n x R : ℕ) : 1 ≤ kakiCount n R x := by
  apply card_pos.mpr
  exact (show (range (R+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩).image _

noncomputable def kakiLive (n R x : ℕ) := bitMark (1 < kakiCount n R x)

lemma kaki_bit (n R x : ℕ) : kakiLive n R x ≤ (kakiCount n R x:ℝ)-1 := by
  have p := kaki_one n x R
  rw [kakiLive,bitMark]
  split
  · have a : (2:ℝ) ≤ kakiCount n R x := by exact_mod_cast (show 2 ≤ kakiCount n R x by omega)
    linarith
  have a : (1:ℝ) ≤ kakiCount n R x := by exact_mod_cast p
  linarith only [a]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma kaki_shift (n R x : ℕ) :
    ∑ i ∈ range (2^n), kakiLive n R (x+i) ≤ kakiTotal n x R :=
  sum_le_sum fun i _ => kaki_bit n R (x+i) 

lemma kaki_short {J : ℕ} (a : n < 2*(J*m)) (c : 2*(J:ℝ) ≤ C) (x R : ℕ) :
    Real.sqrt ((n:ℝ)+1)*(∑ i ∈ range (2^n), kakiLive n R (x+i)) ≤ C*m*(2:ℝ)^n := by
  have t := sum_le_sum (s:=range (2^n)) fun i _ =>
    (show kakiLive n R (x+i) ≤ 1 from (bit_bounds _).2)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one] at t
  have p : Real.sqrt ((n:ℝ)+1) ≤ C*m := by
    have d : (n:ℝ)+1 ≤ 2*(J:ℝ)*m := by
      exact_mod_cast (show n+1 ≤ 2*J*m by rw [mul_assoc];exact a)
    have f : Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ)+1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by simp) (by decide)⟩
    exact f.trans (d.trans (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)))
  exact (mul_le_mul_of_nonneg_left t (by positivity)).trans
    (mul_le_mul_of_nonneg_right p (by positivity))

lemma kaki_long {J : ℕ} (a : 2*(J*m) ≤ n) :
    Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt (((n-J*m:ℕ):ℝ)+1) := by
  have t : (n:ℝ) ≤ 2*((n-J*m:ℕ):ℝ) := by exact_mod_cast
    (show n ≤ 2*(n-J*m) by omega)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [t,Nat.cast_nonneg (α:=ℝ) (n-J*m)]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

lemma kaki_total_nonneg (n x R : ℕ) : 0 ≤ kakiTotal n x R := by
  refine sum_nonneg fun i _ => sub_nonneg.mpr ?_
  exact_mod_cast kaki_one n (x+i) R

theorem kaki_law :
    ∃ (J : ℕ) (C : ℝ), 0 < J ∧ 1 ≤ C ∧
      ∀ m n R x : ℕ, 0 < m → R < 2^m →
      (Real.sqrt ((n:ℝ)+1)*(∑ i ∈ range (2^n), kakiLive n R (x+i)) ≤ C*m*(2:ℝ)^n) ∧
      (J*m ≤ n → Real.sqrt ((n:ℝ)+1)*kakiTotal n x R ≤ C*m*(2:ℝ)^n) := by
  obtain ⟨J,C,p,c,t⟩ := kaki_window
  refine ⟨2*J,2*(J:ℝ)+2*C,by omega,by linarith [Nat.cast_nonneg (α:=ℝ) J],
    fun m n R x a b => ?_⟩
  have v (g : 2*(J*m) ≤ n) :
      Real.sqrt ((n:ℝ)+1)*kakiTotal n x R ≤ (2*(J:ℝ)+2*C)*m*(2:ℝ)^n := by
    have d := t m (n-J*m) R x a b
    rw [Nat.add_sub_of_le (by omega : J*m ≤ n)] at d
    calc
      _ ≤ 2*Real.sqrt (((n-J*m:ℕ):ℝ)+1)*kakiTotal n x R :=
        mul_le_mul_of_nonneg_right (kaki_long g) (kaki_total_nonneg ..)
      _ ≤ _ := by linarith only [d,show 0 ≤ (J:ℝ)*m*(2:ℝ)^n by positivity]
  refine ⟨?_,fun g => v (by rwa [← mul_assoc])⟩
  rcases lt_or_ge n (2*(J*m)) with l|l
  · exact kaki_short l (by linarith) x R
  exact (mul_le_mul_of_nonneg_left (kaki_shift ..) (Real.sqrt_nonneg _)).trans (v l)

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

theorem kaki_prefix :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n R N : ℕ, 0 < m → R < 2^m →
      Real.sqrt ((n:ℝ)+1)*(∑ x ∈ range N, kakiLive n R x) ≤ C*m*(N+2^n) := by
  obtain ⟨J,C,_,c,t⟩ := kaki_law
  have g : 0 < C := by linarith
  refine ⟨C,c,fun m n R N p q => ?_⟩
  exact finite_chunks (k:=n) (f:=kakiLive n R) (by positivity) (by positivity)
    (fun _ => (bit_bounds _).1) (fun x => (t m n R x p q).1) N

lemma kaki_equal (d : ¬1 < kakiCount n R x) (q : i ≤ R) :
    shortcutStep^[n] (x+i) = shortcutStep^[n] x := by
  let f (z : ℕ) := (shortcutOddCount n (x+z),shortcutStep^[n] (x+z))
  let A := (range (R+1)).image f
  have c : A.card ≤ 1 := not_lt.mp d
  have a : ∀ j ≤ R, f j ∈ A := fun j u => mem_image_of_mem f (mem_range.mpr (by omega))
  have b := Finset.card_le_one.mp c _ (a i q) _ (a 0 (Nat.zero_le R))
  simpa only [f,add_zero] using congrArg Prod.snd b

variable {α : Type*}

lemma kaki_constant {F : ℕ → α} (g : ∀ a > K, F (shortcutStep a) = F a)
    (p : 2^n*K < x) (d : ¬1 < kakiCount n R x) (q : i ≤ R) :
    F (x+i) = F x := by
  rw [← keep_label (k:=n) (x:=x+i) g (by omega),← keep_label (k:=n) g p,kaki_equal d q]

end CollatzConjecture.Ceiling.DistinctWindowForms

namespace CollatzConjecture.Ceiling.DistinctWindowForms
open Finset Filter Topology PairMergeRate PairGradeComparison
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

noncomputable def kakiBad (n R K x : ℕ) : Prop :=
  x ≤ 2^n*K ∨ 1 < kakiCount n R x

lemma kaki_dom (n R K x : ℕ) :
    bitMark (kakiBad n R K x) ≤ bitMark (x ≤ 2^n*K) + kakiLive n R x := by
  by_cases a : x ≤ 2^n*K
  · have t : bitMark (x ≤ 2^n*K) = 1 := by simp [bitMark,a]
    rw [t]
    exact (bit_bounds _).2.trans (le_add_of_nonneg_right (bit_bounds _).1)
  by_cases b : 1 < kakiCount n R x <;> simp [kakiBad,kakiLive,bitMark,a,b]

theorem kaki_exception :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n R K N : ℕ, 0 < m → R < 2^m →
      (((range N).filter (kakiBad n R K)).card:ℝ) ≤
        2^n*K+1+C*m*(N+2^n)/Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨C,c,r⟩ := kaki_prefix
  refine ⟨C,c,fun m n R K N p q => ?_⟩
  rw [← marked_card]
  have z := sum_le_sum (s:=range N) fun x _ => kaki_dom n R K x
  rw [sum_add_distrib] at z
  refine z.trans (add_le_add (by simpa using finite_prefix N (2^n*K))
    ((le_div_iff₀ (by positivity)).mpr ?_))
  rw [mul_comm]
  exact r m n R N p q

theorem kaki_labels {α : Type*} (d : ¬kakiBad n R K x) (F : ℕ → α)
    (g : ∀ a > K, F (shortcutStep a) = F a) :
    ∀ i ≤ R, F (x+i) = F x := by
  obtain ⟨a,b⟩ := not_or.mp d
  exact fun _ l => kaki_constant g (not_le.mp a) b l

theorem kaki_landings (d : ¬kakiBad n R K x) :
    ∀ i ≤ R, firstOddLanding K (x+i) = firstOddLanding K x :=
  kaki_labels d (firstOddLanding K) (same_low K)

end CollatzConjecture.Ceiling.DistinctWindowForms
