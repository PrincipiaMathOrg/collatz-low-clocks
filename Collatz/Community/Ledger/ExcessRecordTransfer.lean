import Collatz.Community.Ledger.MarkedRecordRestarts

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
# Finite transfer of the uncapped excess of marked records

For n-e37358f3fd. Use the same S, record excess U and first visit
rule as MarkedRecordRestarts. Write E(N) for the mean excess through
N and W(N) for the reciprocal sum of excess on retained units through N.

* slub_mean gives X W(N) <= E(N) <= 4 Y W(2N) + k #S/N when N < 2^k.
  The upper uses halving and injectivity of T on the odd branch.
  Every odd step lands in a unit. slub_after_two has no additive loss
  if the sample counts only the records after the second.
* slub_cap removes the unknown maximum excess. If H is the upper
  bound on all marks and M >= H, and Z bounds the bare reciprocal
  weight of retained units in (M,N], then
    W(N) <= 2 W(M) + Z + H Z^2/2.
* slub_transfer and slub_uniform combine these two estimates in
  every finite initial sample.

The marks may be any odd sites without a tilted drop in their own
logarithmic windows. No smallness of E(M) or time limit for the
determination of the actual records is asserted.
-/

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

lemma slub_after (u : RecordAt (t+1) x y) : RecordAt t (T x) y := by
  refine ⟨by rw [← Function.iterate_succ_apply,u.1],?_⟩
  intro i l
  rw [← Function.iterate_succ_apply]
  exact u.2 _ (Nat.succ_lt_succ l)

lemma slub_subset (S : Finset ℕ) (x : ℕ) :
    lenoRecords S x ⊆ insert x (lenoRecords S (T x)) := by
  intro y m
  obtain ⟨p,t,a⟩ := mem_filter.mp m
  cases t with
  | zero => exact mem_insert.mpr (.inl a.1.symm)
  | succ t => exact mem_insert.mpr (.inr (mem_filter.mpr ⟨p,t,slub_after a⟩))

lemma slub_decay (h : x ∉ S) : lenoExcess S x ≤ lenoExcess S (T x) := by
  have v : lenoRecords S x ⊆ lenoRecords S (T x) := by
    intro y m
    exact (mem_insert.mp (slub_subset _ _ m)).resolve_left fun e =>
      h (e ▸ (mem_filter.mp m).1)
  exact Nat.sub_le_sub_right (card_le_card v) _

lemma slub_paid (S : Finset ℕ) (x : ℕ) :
    lenoExcess S x ≤ lenoExcess S (T x) + if x ∈ S then 1 else 0 := by
  split
  · have g := (card_le_card (slub_subset S x)).trans (card_insert_le ..)
    unfold lenoExcess
    omega
  rename_i h
  exact slub_decay h

lemma slub_free (S : Finset ℕ) (x : ℕ) : lenoExcess S x-1 ≤ lenoExcess S (T x) := by
  have g := slub_paid S x
  split at g <;> omega

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

lemma slub_inject (u : ∀ x ∈ S, T x ∈ A)
    (v : Set.InjOn T S) (l : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S, f (T x) ≤ ∑ y ∈ A, f y := by
  rw [← sum_image (f:=f) v]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => l _)
  intro z b
  obtain ⟨x,a,rfl⟩ := mem_image.mp b
  exact u _ a

lemma slub_halve (a : ∀ x, 0 ≤ f x) (h : ∀ x, Even x → f x ≤ f (T x)) (N : ℕ) :
    ∑ x ∈ Icc 1 N with Even x, f x ≤ ∑ x ∈ Icc 1 (N/2), f x := by
  refine (sum_le_sum (fun x p => h x (mem_filter.mp p).2)).trans (slub_inject ?_ ?_ a)
  · intro x l
    obtain ⟨p,⟨y,e⟩⟩ := mem_filter.mp l
    obtain ⟨u,v⟩ := mem_Icc.mp p
    rw [e,← two_mul,T_even,mem_Icc]
    omega
  intro x l y r t
  obtain ⟨q,u⟩ := (mem_filter.mp l).2
  obtain ⟨p,v⟩ := (mem_filter.mp r).2
  rw [u,v,← two_mul,← two_mul,T_even,T_even] at t
  omega

lemma slub_odd (l : ∀ x, 0 ≤ f x) (N : ℕ) :
    ∑ x ∈ Icc 1 N with ¬Even x, f (T x) ≤
      ∑ y ∈ Icc 1 (2*N) with ¬3 ∣ y, f y := by
  apply slub_inject _ _ l
  · intro x p
    obtain ⟨a,v⟩ := mem_filter.mp p
    obtain ⟨_,u⟩ := mem_Icc.mp a
    have := T_odd (Nat.not_even_iff_odd.mp v)
    rw [mem_filter,mem_Icc]
    omega
  intro x a y b t
  have g := T_odd (Nat.not_even_iff_odd.mp (mem_filter.mp a).2)
  have f := T_odd (Nat.not_even_iff_odd.mp (mem_filter.mp b).2)
  omega

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

lemma slub_iterate {J : ℕ → ℝ} (u : 0 ≤ W)
    (w : ∀ n ≤ N, J n ≤ J (n/2 : ℕ) + 2*n*W + X)
    (z : J 0 = 0) (p : N < 2^k) :
    J N ≤ 4*N*W+k*X := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero] at p
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p)
    simp [this,z]
  | succ k ih =>
    rw [pow_succ] at p
    have t := ih (N:=N/2) (fun n h => w n (by omega)) (by omega)
    have l : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 2
    rw [Nat.cast_succ]
    linarith only [w N le_rfl,t,mul_le_mul_of_nonneg_right l u]

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

lemma slub_cost_mono (l : ∀ x, 0 ≤ f x) (h : N ≤ M) :
    lenoCost C S N f ≤ lenoCost C S M f := by
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun x _ _ => div_nonneg (l x) (Nat.cast_nonneg _))
  intro y m
  obtain ⟨a,b,t⟩ := leno_list.mp m
  exact leno_list.mpr ⟨a,b.trans h,t⟩

noncomputable def slubCost (C : ℝ) (S : Finset ℕ) (N : ℕ) :=
  lenoCost C S N fun y => lenoExcess S y

lemma slub_cost (C : ℝ) (S : Finset ℕ) (N : ℕ) : 0 ≤ slubCost C S N := by
  unfold slubCost lenoCost
  exact sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma slub_bound (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (l : n ≤ N) :
    (∑ x ∈ Icc 1 n with ¬Even x, (lenoExcess S (T x):ℝ)) ≤
      2*n*(Y*slubCost C S (2*N)) := by
  have g := leno_compare c d v h (f:=fun y => lenoExcess S y) (fun _ => Nat.cast_nonneg _)
    (fun _ _ e => by rw [lenoExcess,lenoExcess,e]) (2*n)
  refine ((slub_odd (fun _ => Nat.cast_nonneg _) n).trans g.2).trans ?_
  · have m : slubCost C S (2*n) ≤ slubCost C S (2*N) :=
      slub_cost_mono (fun _ => Nat.cast_nonneg _) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc Y,mul_left_comm Y (2*(n:ℝ))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m v.upper.le) (by positivity)

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

lemma slub_whole (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (l : ∀ x, 0 ≤ f x) (q : ∀ x, Even x → f x ≤ f (T x))
    (p : ∀ n : ℕ, (∑ x ∈ Icc 1 n with ¬Even x, f x) ≤
      (∑ x ∈ Icc 1 n with ¬Even x, (lenoExcess S (T x):ℝ)) + Z)
    (w : N < 2^k) :
    (∑ x ∈ Icc 1 N, f x) ≤ 4*N*(Y*slubCost C S (2*N))+k*Z := by
  refine slub_iterate (J:=fun n => ∑ x ∈ Icc 1 n, f x)
    (mul_nonneg v.upper.le (slub_cost ..)) ?_ (by simp) w
  intro n a
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) Even f,add_assoc]
  exact add_le_add (slub_halve l q n) ((p n).trans
    (add_le_add_left (slub_bound c d v h a) Z))

lemma slub_first (S : Finset ℕ) (n : ℕ) :
    (∑ x ∈ Icc 1 n with ¬Even x, (lenoExcess S x:ℝ)) ≤
      (∑ x ∈ Icc 1 n with ¬Even x, (lenoExcess S (T x):ℝ)) + S.card := by
  have g : (((Icc 1 n).filter (fun x => ¬Even x)).filter (· ∈ S)) ⊆ S :=
    fun _ e => (mem_filter.mp e).2
  refine (le_trans ?_ (add_le_add_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card g)) _))
  rw [← sum_boole,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have f := slub_paid S x
  by_cases a : x ∈ S
  · rw [ite_eq_left a] at f ⊢
    exact_mod_cast f
  rw [ite_eq_right a] at f ⊢
  exact_mod_cast f

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

noncomputable def slubMean (S : Finset ℕ) (N : ℕ) :=
  (∑ x ∈ Icc 1 N, (lenoExcess S x:ℝ))/(N:ℝ)

theorem slub_mean (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (b : ∀ y ∈ S, Odd y) (a : 0 < N) (w : N < 2^k) :
    X*slubCost C S N ≤ slubMean S N ∧ slubMean S N ≤
      4*Y*slubCost C S (2*N)+k*(S.card:ℝ)/N := by
  rw [slubMean,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),mul_right_comm X]
  constructor
  · exact (leno_compare c d v h (f:=fun y => lenoExcess S y) (fun _ => Nat.cast_nonneg _)
      (fun _ _ e => by rw [lenoExcess,lenoExcess,e]) N).1
  refine (slub_whole c d v h (f:=fun y => lenoExcess S y)
    (fun _ => Nat.cast_nonneg _) ?_ (slub_first S) w).trans_eq (by ring)
  intro x l
  exact Nat.cast_le.mpr (slub_decay fun m => Nat.not_even_iff_odd.mpr (b x m) l)

theorem slub_after_two (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y)
    (h : LenoSafe C S) (b : ∀ y ∈ S, Odd y) (N : ℕ) :
    (∑ x ∈ Icc 1 N, ((lenoExcess S x-1:ℕ):ℝ)) ≤
      4*N*(Y*slubCost C S (2*N)) := by
  have g : ∀ x, Even x → ((lenoExcess S x-1:ℕ):ℝ) ≤ ((lenoExcess S (T x)-1:ℕ):ℝ) :=
    fun x e => Nat.cast_le.mpr (Nat.sub_le_sub_right (slub_decay
      (S:=S) (x:=x) (fun m => Nat.not_even_iff_odd.mpr (b x m) e)) _)
  have f := slub_whole c d v h (f:=fun y => ((lenoExcess S y-1:ℕ):ℝ))
    (Z:=0) (fun _ => Nat.cast_nonneg _) g (fun n => by
      rw [add_zero]
      exact sum_le_sum (fun _ _ => Nat.cast_le.mpr (slub_free ..)))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  rwa [mul_zero,add_zero] at f

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

noncomputable def slubFar (C : ℝ) (S : Finset ℕ) (M N : ℕ) :=
  lenoList C S N \ lenoList C S M

noncomputable def slubTail (C : ℝ) (S : Finset ℕ) (M N : ℕ) :=
  targetFee (slubFar C S M N)

lemma slub_tail_nn (C : ℝ) (S : Finset ℕ) (M N : ℕ) : 0 ≤ slubTail C S M N := by
  unfold slubTail targetFee
  exact sum_nonneg fun _ _ => by positivity

lemma slub_parts (C : ℝ) (S : Finset ℕ) (M N : ℕ) :
    slubCost C S N ≤ slubCost C S M +
      ∑ y ∈ slubFar C S M N, (lenoExcess S y:ℝ)/y := by
  have t : slubFar C S M N = (lenoList C S N).filter (· ∉ lenoList C S M) := by
    ext x
    simp [slubFar]
  rw [t,slubCost,slubCost,lenoCost,lenoCost,
    ← sum_filter_add_sum_filter_not (lenoList C S N) (· ∈ lenoList C S M)]
  apply add_le_add_left
  exact sum_le_sum_of_subset_of_nonneg (fun _ g => (mem_filter.mp g).2)
    (fun _ _ _ => by positivity)

lemma slub_young (p : 0 ≤ X) (b : 0 ≤ Y) (a : 0 ≤ Z)
    (e : W*(W-1) ≤ 2*X*Y) : W*Z ≤ Z+Y+X*Z^2/2 := by
  rcases le_total W 1 with u|u
  · have := mul_le_of_le_one_left a u
    linarith only [this,b,mul_nonneg p (sq_nonneg Z)]
  rcases p.eq_or_lt with q|q
  · rw [← q] at e ⊢
    have r : W ≤ 1 := by nlinarith only [e,sq_nonneg (W-1),u]
    linarith only [mul_le_of_le_one_left a r,b]
  apply le_of_mul_le_mul_left _ q
  nlinarith only [e,u,sq_nonneg (W-1-X*Z)]

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

theorem slub_cap (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ M)
    (w : slubTail C S M N ≤ Z) :
    slubCost C S N ≤ 2*slubCost C S M+Z+H*Z^2/2 := by
  let A := slubFar C S M N
  let u := fun y => (lenoExcess S y:ℝ)
  have f := (slub_tail_nn C S M N).trans w
  have g := slub_cost C S M
  refine (slub_parts C S M N).trans ?_
  rcases A.eq_empty_or_nonempty with l|l
  · have e : slubFar C S M N = ∅ := l
    rw [e,sum_empty]
    linarith only [f,g,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (sq_nonneg Z)]
  obtain ⟨x,_,e⟩ := exists_max_image A u l
  have s : (∑ y ∈ A, (lenoExcess S y:ℝ)/y) ≤ u x*Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w (show 0 ≤ u x from Nat.cast_nonneg _))
    rw [slubTail,targetFee,mul_sum]
    refine sum_le_sum fun y m => ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (e y m) (Nat.cast_nonneg _)
  have r : u x*Z ≤ Z+slubCost C S M+H*Z^2/2 :=
    slub_young (Nat.cast_nonneg _) g f (leno_weight p b a C x)
  exact (add_le_add_right (s.trans r) _).trans_eq (by ring)

end CollatzConjecture.Ceiling.ExcessRecordTransfer

namespace CollatzConjecture.Ceiling.ExcessRecordTransfer
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier PassageCount GeometricRecordClock TiltedBranchBalance TiltedRecordUpper LocalDescentCones LocalDescentLower MarkedRecordRestarts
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

theorem slub_transfer (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ M)
    (m : 0 < M) (n : 0 < N) (t : N < 2^k) (w : slubTail C S M (2*N) ≤ Z) :
    slubMean S N ≤ 4*Y*(2*(slubMean S M / X)+Z+H*Z^2/2)+k*(S.card:ℝ)/N := by
  have g : slubCost C S M ≤ slubMean S M / X := by
    rw [le_div_iff₀ v.lower,mul_comm]
    exact (slub_mean c d v h b m (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M)).1
  refine (slub_mean c d v h b n t).2.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left ((slub_cap p b a w).trans ?_)
      (mul_nonneg (by norm_num) v.upper.le)) _)
  linarith only [g]

theorem slub_uniform (c : 0 < C) (d : C < 1) (v : LenoPrices C X Y) (h : LenoSafe C S)
    (p : S ⊆ Icc 1 H) (b : ∀ y ∈ S, Odd y) (a : H ≤ M)
    (m : 0 < M) (w : slubTail C S M (2*N) ≤ Z) :
    (∑ x ∈ Icc 1 N, ((lenoExcess S x-1:ℕ):ℝ)) ≤
      4*N*(Y*(2*(slubMean S M / X)+Z+H*Z^2/2)) := by
  have g : slubCost C S M ≤ slubMean S M / X := by
    rw [le_div_iff₀ v.lower,mul_comm]
    exact (slub_mean c d v h b m (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M)).1
  refine (slub_after_two c d v h b N).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((slub_cap p b a w).trans ?_)
      v.upper.le) (by positivity))
  linarith only [g]

end CollatzConjecture.Ceiling.ExcessRecordTransfer
