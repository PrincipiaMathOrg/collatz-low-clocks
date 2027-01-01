import Collatz.Community.Ledger.DiagonalVisibility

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
# What one fixed measure pays at every merger

Finite part of n-9e0baebdb7. Use the ordinary box through H
immediately before inserting H+1. Count all starts through H
that stay inside through k shortcut steps with ordinary peaks
restored.

* nankeenHead names each open component by its last vertex
  before exit. Closed components have label zero. Above H
  use separate singleton labels.
* nankeenCost. At an insertion 4 mod 6, take the smaller count
  of the two merging open components. At closure or absorption
  into a closed component take the entire incoming count.
* nankeen_block. For arbitrary clocks and a single nonnegative
  measure dominating the counted fractions, the sum of costs to
  power alpha in (0,1), times the positive factor
  1-2^(alpha-1), is at most the drop of the sum of powers.
* nankeen_budget. For a measure plus an exceptional measure,
  pay the latter's fractional moment just once for all heights.
* nankeen_small controls a small exceptional measure by support
  and total mass.

These are finite inequalities. Producing the measures over
successive blocks and summing their errors are separate steps.
No vanishing bound on the full product is claimed.
-/

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

/-- Name an open component by its last vertex before exit,
a closed one by zero. Vertices not yet inserted keep their own names. -/
noncomputable def nankeenHead (H x : ℕ) :=
  if H < x then x else
  if e : ∃ z, Exit H x z then e.choose else 0

lemma nankeen_zero (H : ℕ) : nankeenHead H 0 = 0 := by
  have b : Stays H 0 := by
    intro i
    suffices collatzStep^[i] 0 = 0 by omega
    induction i with
    | zero => rfl
    | succ i ih => simp [Function.iterate_succ_apply',ih,collatzStep]
  have z : ¬∃ y, Exit H 0 y := by
    rintro ⟨y,⟨⟨i,rfl,_⟩,k⟩⟩
    have q := b (i+1)
    rw [Function.iterate_succ_apply'] at q
    exact k.not_ge q
  simp [nankeenHead,z]

lemma nankeen_exit (e : Exit H x z) : nankeenHead H x = z := by
  have t : ∃ y, Exit H x y := ⟨z,e⟩
  have a : x ≤ H := (Exists.choose_spec e.1).2 0 (Nat.zero_le _)
  rw [nankeenHead,ite_eq_right a.not_gt,dite_eq_left t]
  exact t.choose_spec.unique e

lemma nankeen_bound (H : ℕ) (u : x ≤ N) (v : H ≤ N) : nankeenHead H x ≤ N := by
  unfold nankeenHead
  split
  · exact u
  split
  next e => exact (inside_end e.choose_spec.1).trans v
  exact Nat.zero_le _

lemma nankeen_join (e : Join H x y) : nankeenHead H x = nankeenHead H y := by
  by_cases t : ∃ z, Exit H x z
  · exact (nankeen_exit t.choose_spec).trans (nankeen_exit (t.choose_spec.transport e)).symm
  have b : ¬ ∃ z, Exit H y z := fun ⟨z,p⟩ => t ⟨z,p.transport e.symm⟩
  obtain ⟨z,u,v⟩ := e
  have c : x ≤ H := (Exists.choose_spec u).2 0 (Nat.zero_le _)
  have d : y ≤ H := (Exists.choose_spec v).2 0 (Nat.zero_le _)
  simp [nankeenHead,t,b,c.not_gt,d.not_gt]

lemma nankeen_none (g : x ≤ H) (h : ¬ ∃ z, Exit H x z) (u : H ≤ N) :
    nankeenHead N x = 0 := by
  have a : ∀ i, Visible i H x := fun i =>
    Classical.byContradiction fun b => h (let ⟨z,e,_⟩ := early_exit g b; ⟨z,e⟩)
  have b : ¬∃ z, Exit N x z := by
    rintro ⟨z,⟨⟨i,rfl,_⟩,v⟩⟩
    have c := a (i+1) _ le_rfl
    rw [Function.iterate_succ_apply'] at c
    exact v.not_ge (c.trans u)
  simp [nankeenHead,b,(g.trans u).not_gt]

lemma nankeen_later (u : H ≤ N) (x : ℕ) :
    nankeenHead N (nankeenHead H x) = nankeenHead N x := by
  rcases lt_or_ge H x with p|p
  · rw [show nankeenHead H x = x by simp [nankeenHead,p]]
  by_cases v : ∃ z, Exit H x z
  · rw [nankeen_exit v.choose_spec]
    exact nankeen_join ((joins v.choose_spec.1).symm.mono u)
  rw [nankeen_none p v le_rfl,nankeen_zero,nankeen_none p v u]

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

variable {f₁ f₂ : ℕ → ℕ}

noncomputable def nankeenPush (N : ℕ) (f₁ : ℕ → ℕ) (w : ℕ → ℝ) (z : ℕ) :=
  ∑ x ∈ Icc 1 N, if f₁ x = z then w x else 0

def NankeenMap (N : ℕ) (f₁ : ℕ → ℕ) :=
  f₁ 0 = 0 ∧ ∀ x ≤ N, f₁ x ≤ N

lemma nankeen_map (h : H ≤ N) : NankeenMap N (nankeenHead H) :=
  ⟨nankeen_zero H,fun _ e => nankeen_bound _ e h⟩

lemma nankeen_nn (p : ∀ i, 0 ≤ w i) (N : ℕ) (f₁ : ℕ → ℕ) (z : ℕ) :
    0 ≤ nankeenPush N f₁ w z :=
  sum_nonneg fun x _ => ite_nonneg (p x) le_rfl

lemma nankeen_single (p : ∀ i, 0 ≤ w i) (h : x ∈ Icc 1 N) (f₁ : ℕ → ℕ) :
    w x ≤ nankeenPush N f₁ w (f₁ x) := by
  refine le_trans ?_ (single_le_sum (f:=fun i => if f₁ i = f₁ x then w i else 0)
    (fun i _ => ite_nonneg (p i) le_rfl) h)
  simp

lemma nankeen_adj (h : NankeenMap N f₁) (q : F 0 = 0) (w : ℕ → ℝ) :
    (∑ z ∈ Icc 1 N, nankeenPush N f₁ w z * F z) =
      ∑ x ∈ Icc 1 N, w x * F (f₁ x) := by
  simp only [nankeenPush,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x m
  rw [sum_ite_eq]
  have b := h.2 x (mem_Icc.mp m).2
  split
  · rfl
  next v =>
    have u : f₁ x = 0 := by rw [mem_Icc] at v; omega
    rw [u,q,mul_zero]

lemma nankeen_comp (h : NankeenMap N f₁) (q : f₂ 0 = 0) (p : 0 < z) (w : ℕ → ℝ) :
    nankeenPush N f₂ (nankeenPush N f₁ w) z =
      nankeenPush N (f₂ ∘ f₁) w z := by
  let L := fun i => if f₂ i = z then (1:ℝ) else 0
  have b : L 0 = 0 := by simp [L,q,p.ne]
  simpa only [L,mul_ite,mul_one,mul_zero,nankeenPush,Function.comp_apply] using nankeen_adj h b w

lemma nankeen_chain (h : H ≤ N) (q : H ≤ K) (p : 0 < z) (w : ℕ → ℝ) :
    nankeenPush N (nankeenHead K) (nankeenPush N (nankeenHead H) w) z =
      nankeenPush N (nankeenHead K) w z := by
  rw [nankeen_comp (nankeen_map h) (nankeen_zero K) p]
  exact congrArg (fun f₁ => nankeenPush N f₁ w z) (funext fun x => nankeen_later q x)

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

variable {f₁ : ℕ → ℕ}

noncomputable def nankeenPower (N : ℕ) (α : ℝ) (w : ℕ → ℝ) :=
  ∑ z ∈ Icc 1 N, (w z)^α

noncomputable def nankeenValue (N : ℕ) (α : ℝ) (f₁ : ℕ → ℕ) (w : ℕ → ℝ) (z : ℕ) :=
  if z = 0 then 0 else (nankeenPush N f₁ w z)^(α-1)

lemma nankeen_mul (a : 0 < α) (p : 0 ≤ X) : X*X^(α-1) = X^α := by
  rcases p.eq_or_lt with rfl|u
  · rw [zero_mul,Real.zero_rpow a.ne']
  rw [Real.rpow_sub_one u.ne',mul_div_cancel₀ _ u.ne']

lemma nankeen_price (a : 0 < α) (b : α < 1)
    (p : 0 ≤ X) (q : 0 < Y) (u : Y*X ≤ Z) :
    X*Z^(α-1) ≤ Y^(α-1)*X^α := by
  rcases p.eq_or_lt with rfl|v
  · rw [zero_mul,Real.zero_rpow a.ne',mul_zero]
  have z := Real.rpow_le_rpow_of_nonpos (mul_pos q v) u (sub_nonpos.mpr b.le)
  refine (mul_le_mul_of_nonneg_left z v.le).trans_eq ?_
  rw [Real.mul_rpow q.le v.le,mul_left_comm,nankeen_mul a v.le]

lemma nankeen_power_read (a : 0 < α) (p : ∀ i, 0 ≤ w i) (h : NankeenMap N f₁) :
    nankeenPower N α (nankeenPush N f₁ w) =
      ∑ x ∈ Icc 1 N, w x * nankeenValue N α f₁ w (f₁ x) := by
  have b : nankeenValue N α f₁ w 0 = 0 := by simp [nankeenValue]
  rw [← nankeen_adj h b w,nankeenPower]
  apply sum_congr rfl
  intro x m
  have v : x ≠ 0 := (show 0<x from (mem_Icc.mp m).1).ne'
  rw [nankeenValue,ite_eq_right v,nankeen_mul a (nankeen_nn p ..)]

lemma nankeen_piece (a : 0 < α) (b : α < 1)
    (p : ∀ i, 0 ≤ w i) (v : 0 < Y)
    (d : f₁ x = 0 ∨ Y * w x ≤ nankeenPush N f₁ w (f₁ x)) :
    w x * nankeenValue N α f₁ w (f₁ x) ≤ Y^(α-1)*(w x)^α := by
  rw [nankeenValue]
  split
  · rw [mul_zero]
    exact mul_nonneg (Real.rpow_nonneg v.le _) (Real.rpow_nonneg (p _) _)
  next h => exact nankeen_price a b (p _) v (d.resolve_left h)

lemma nankeen_shrink (a : 0 < α) (b : α < 1)
    (p : ∀ i, 0 ≤ w i) (f₁ : ℕ → ℕ) (m : x ∈ Icc 1 N) :
    w x * nankeenValue N α f₁ w (f₁ x) ≤ (w x)^α := by
  have t := nankeen_piece a b p (Y:=1) (by norm_num) (N:=N) (x:=x) (f₁:=f₁)
    (.inr ((one_mul _).trans_le (nankeen_single p m f₁)))
  simpa only [Real.one_rpow,one_mul] using t

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

variable {f₁ : ℕ → ℕ}

noncomputable def nankeenGain (α : ℝ) := 1-(2:ℝ)^(α-1)

lemma nankeen_pos (b : α < 1) : 0 < nankeenGain α :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr b))

lemma nankeen_mono (a : 0 < α) (b : α < 1)
    (p : ∀ i, 0 ≤ w i) (h : NankeenMap N f₁) :
    nankeenPower N α (nankeenPush N f₁ w) ≤ nankeenPower N α w := by
  rw [nankeen_power_read a p h,nankeenPower]
  exact sum_le_sum fun _ m => nankeen_shrink a b p f₁ m

lemma nankeen_drop (a : 0 < α) (b : α < 1)
    (p : ∀ i, 0 ≤ w i) (h : NankeenMap N f₁) (m : x ∈ Icc 1 N)
    (d : f₁ x = 0 ∨ 2 * w x ≤ nankeenPush N f₁ w (f₁ x)) :
    nankeenGain α * (w x)^α ≤
      nankeenPower N α w - nankeenPower N α (nankeenPush N f₁ w) := by
  rw [nankeen_power_read a p h,nankeenPower,← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (f:=fun i => (w i)^α-w i*nankeenValue N α f₁ w (f₁ i))
    (fun _ z => sub_nonneg.mpr (nankeen_shrink a b p f₁ z)) m)
  rw [nankeenGain,sub_mul,one_mul]
  exact sub_le_sub_left (nankeen_piece a b p (by norm_num) d) _

lemma nankeen_double (p : ∀ i, 0 ≤ w i) (m : x ∈ Icc 1 N) (t : y ∈ Icc 1 N)
    (e : x ≠ y) (f : f₁ x = f₁ y) (u : w x ≤ w y) :
    2*w x ≤ nankeenPush N f₁ w (f₁ x) := by
  have v : ({x,y} : Finset ℕ) ⊆ Icc 1 N := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro m t
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun i => if f₁ i=f₁ x then w i else 0) v fun i _ _ => ite_nonneg (p i) le_rfl)
  rw [sum_pair e,ite_eq_left rfl,ite_eq_left f.symm,two_mul]
  exact add_le_add le_rfl u

theorem nankeen_collide (a : 0 < α) (b : α < 1)
    (p : ∀ i, 0 ≤ w i) (h : NankeenMap N f₁) (m : x ∈ Icc 1 N) (t : y ∈ Icc 1 N)
    (e : x ≠ y) (f : f₁ x = f₁ y) :
    nankeenGain α * (min (w x) (w y))^α ≤
      nankeenPower N α w - nankeenPower N α (nankeenPush N f₁ w) := by
  rcases le_total (w x) (w y) with l|l
  · rw [min_eq_left l]
    exact nankeen_drop a b p h m (.inr (nankeen_double p m t e f l))
  rw [min_eq_right l]
  exact nankeen_drop a b p h t (.inr (nankeen_double p t m e.symm f.symm l))

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

lemma nankeen_open (u : x ≤ H) (p : 0 < nankeenHead H x) :
    Exit H x (nankeenHead H x) := by
  by_cases e : ∃ z, Exit H x z
  · rw [nankeen_exit e.choose_spec]
    exact e.choose_spec
  rw [nankeen_none u e le_rfl] at p
  omega

lemma nankeen_closed (u : x ≤ H) : nankeenHead H x = 0 ↔ Stays H x := by
  constructor
  · intro p i
    by_contra v
    obtain ⟨z,e,_⟩ := early_exit (k:=i) u fun q => v (q _ le_rfl)
    rw [nankeen_exit e] at p
    have w := e.2
    rw [p] at w
    simp [collatzStep] at w
  intro p
  refine nankeen_none u ?_ le_rfl
  rintro ⟨z,⟨⟨i,rfl,_⟩,v⟩⟩
  have t := p (i+1)
  rw [Function.iterate_succ_apply'] at t
  exact v.not_ge t

lemma nankeen_together (u : x ≤ H) (v : y ≤ H) (p : 0 < nankeenHead H x) :
    nankeenHead H x = nankeenHead H y ↔ Join H x y := by
  refine ⟨fun e => ?_,nankeen_join⟩
  have d := (nankeen_open v (e ▸ p)).1
  rw [← e] at d
  exact ⟨_,(nankeen_open u p).1,d⟩

lemma nankeen_loop (a : y ≠ x) (t : Inside H x y) (f : Inside H y x) : Stays H x := by
  obtain ⟨i,g,b⟩ := t
  obtain ⟨j,r,h⟩ := f
  have d : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl|u
    · exact (a g.symm).elim
    exact u
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k i with s|s
    · exact b _ s
    rw [show k=k-i+i by omega,Function.iterate_add_apply,g]
    rcases le_or_gt (k-i) j with v|v
    · exact h _ v
    rw [show k-i=k-i-j+j by omega,Function.iterate_add_apply,r]
    exact ih _ (by omega)

lemma nankeen_edges (q : (H+1)%6 = 4) :
    Exit H ((H+1)/3) ((H+1)/3) ∧
    Inside (H+1) ((H+1)/3) (H+1) ∧ Inside (H+1) (H+1) ((H+1)/2) := by
  have z : collatzStep (H+1) = (H+1)/2 ∧ collatzStep ((H+1)/3) = H+1 := by
    simp only [collatzStep,Nat.even_iff]
    split_ifs <;> omega
  refine ⟨⟨Inside.refl (by omega),by omega⟩,?_,?_⟩
  · have d := Inside.step (H:=H+1) (x:=(H+1)/3) (by omega) z.2.le
    rwa [z.2] at d
  have d := Inside.step (H:=H+1) (x:=H+1) le_rfl (by omega)
  rwa [z.1] at d

lemma nankeen_close (q : (H+1)%6 = 4) (p : Join H ((H+1)/3) ((H+1)/2)) :
    nankeenHead (H+1) ((H+1)/3) = 0 := by
  obtain ⟨e,g,h⟩ := nankeen_edges q
  exact (nankeen_closed (by omega)).2
    (nankeen_loop (by omega) g (h.trans ((e.transport p).1.mono (Nat.le_succ H))))

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

/-- Count the old starts in one component passing the k-step crest test. -/
noncomputable def nankeenSize (H k y : ℕ) :=
  ((crestRows H H k).filter (fun x => Join H y x)).card

/-- At height H+1 charge the smaller surviving side at an open
merger, and the entire incoming side at closure or absorption. -/
noncomputable def nankeenCost (H k : ℕ) :=
  if (H+1)%6 = 4 then
    if Join H ((H+1)/3) ((H+1)/2) ∨ Stays H ((H+1)/2) then
      nankeenSize H k ((H+1)/3)
    else min (nankeenSize H k ((H+1)/3)) (nankeenSize H k ((H+1)/2))
  else 0

def NankeenCover (H k N : ℕ) (X : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ y ≤ H, ¬Stays H y →
    (nankeenSize H k y : ℝ) / X ≤ nankeenPush N (nankeenHead H) w (nankeenHead H y)

noncomputable def nankeenV (N H : ℕ) (α : ℝ) (w : ℕ → ℝ) :=
  nankeenPower N α (nankeenPush N (nankeenHead H) w)

lemma nankeen_v_step (l : H ≤ N) (t : H ≤ K) (α : ℝ) (w : ℕ → ℝ) :
    nankeenV N K α w = nankeenPower N α
      (nankeenPush N (nankeenHead K) (nankeenPush N (nankeenHead H) w)) := by
  unfold nankeenV nankeenPower
  refine sum_congr rfl fun z m => ?_
  rw [nankeen_chain l t (show 0<z from (mem_Icc.mp m).1)]

lemma nankeen_sides (r : (H+1)%6 = 4) (v : NankeenCover H k N X w)
    (n : 0 < X) :
    let a := (H+1)/3
    let y := (H+1)/2
    let z := nankeenHead H y
    let W := nankeenPush N (nankeenHead H) w
    let u := (nankeenCost H k:ℝ)/X
    0 < a ∧ a ≤ H ∧ u ≤ W a ∧
    (nankeenHead (H+1) a = 0 ∨
      (0 < z ∧ z ≤ H ∧ a ≠ z ∧ nankeenHead (H+1) a = nankeenHead (H+1) z ∧ u ≤ W z)) := by
  obtain ⟨e,g,h⟩ := nankeen_edges r
  let a := (H+1)/3
  let y := (H+1)/2
  have i : 0 < a := by unfold a; omega
  have j : a ≤ H := by unfold a; omega
  have l : y ≤ H := by unfold y; omega
  have t : ¬ Stays H a := fun b => i.ne' ((nankeen_exit e).symm.trans ((nankeen_closed j).2 b))
  have u := v a j t
  rw [show nankeenHead H a = a from nankeen_exit e] at u
  have p := nankeen_join (joins (g.trans h))
  have z : nankeenHead (H+1) a = nankeenHead (H+1) (nankeenHead H y) :=
    p.trans (nankeen_later (Nat.le_succ H) y).symm
  dsimp only
  rw [nankeenCost,ite_eq_left r]
  split
  next b =>
    refine ⟨i,j,u,.inl ?_⟩
    rcases b with b|b
    · exact nankeen_close r b
    rw [show nankeenHead (H+1) ((H+1)/3) = _ from z,
      (nankeen_closed l).2 b,nankeen_zero]
  next b =>
    obtain ⟨f,s⟩ := not_or.mp b
    have d : 0 < nankeenHead H y := Nat.pos_of_ne_zero (mt (nankeen_closed l).1 s)
    have o : a ≠ nankeenHead H y := fun b => f ((nankeen_together j l
      (show 0 < nankeenHead H a by rwa [nankeen_exit e])).mp ((nankeen_exit e).trans b))
    refine ⟨i,j,?_,.inr ⟨d,nankeen_bound _ l le_rfl,o,z,?_⟩⟩
    · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) n.le).trans u
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) n.le).trans (v y l s)

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

theorem nankeen_step (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i)
    (n : 0 < X) (v : NankeenCover H k N X w) (u : H < N) :
    nankeenGain α * ((nankeenCost H k:ℝ)/X)^α ≤
      nankeenV N H α w - nankeenV N (H+1) α w := by
  rw [nankeen_v_step u.le (Nat.le_succ H)]
  have l := nankeen_map (show H+1≤N from u)
  have f := nankeen_nn p N (nankeenHead H)
  by_cases r : (H+1)%6 = 4
  case neg =>
    rw [nankeenCost,ite_eq_right r,Nat.cast_zero,zero_div,Real.zero_rpow a.ne',mul_zero]
    exact sub_nonneg.mpr (nankeen_mono a b f l)
  have z : 0 ≤ (nankeenCost H k : ℝ) / X := by positivity
  obtain ⟨i,j,t,d⟩ := nankeen_sides r v n
  have g : (H+1)/3 ∈ Icc 1 N := mem_Icc.mpr ⟨i,j.trans u.le⟩
  rcases d with d|⟨d,e,y,c,o⟩
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z t a.le) (nankeen_pos b).le).trans
      (nankeen_drop a b f l g (.inl d))
  have h : nankeenHead H ((H+1)/2) ∈ Icc 1 N := mem_Icc.mpr ⟨d,e.trans u.le⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow z (le_min t o) a.le) (nankeen_pos b).le).trans
    (nankeen_collide a b f l g h y c)

/-- A different clock is allowed at every insertion. The same
covering measure and normalizing constant work throughout the block. -/
theorem nankeen_block (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i)
    (n : 0 < X) {clock : ℕ → ℕ} (u : L ≤ M) (l : M ≤ N)
    (v : ∀ H ∈ Ico L M, NankeenCover H (clock H) N X w) :
    nankeenGain α * (∑ H ∈ Ico L M, ((nankeenCost H (clock H):ℝ)/X)^α) ≤
      nankeenV N L α w - nankeenV N M α w := by
  rw [mul_sum]
  have z := sum_le_sum (s:=Ico L M) fun H h =>
    nankeen_step a b p n (v H h) ((mem_Ico.mp h).2.trans_le l)
  refine z.trans_eq ?_
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub (fun H => nankeenV N H α w) u,neg_sub]

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

lemma nankeen_power_le (a : 0 < α) (p : ∀ i, 0 ≤ w i) (d : ∀ i ∈ Icc 1 N, w i ≤ F i) :
    nankeenPower N α w ≤ nankeenPower N α F :=
  sum_le_sum fun i m => Real.rpow_le_rpow (p _) (d i m) a.le

lemma nankeen_power_add (a : 0 < α) (b : α < 1)
    (p : ∀ i, 0 ≤ w i) (d : ∀ i, 0 ≤ F i) (N : ℕ) :
    nankeenPower N α (w+F) ≤ nankeenPower N α w + nankeenPower N α F := by
  unfold nankeenPower
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Real.rpow_add_le_add_rpow (p i) (d i) a.le b.le

lemma nankeen_push_add (N : ℕ) (g : ℕ → ℕ) (w F : ℕ → ℝ) :
    nankeenPush N g (w+F) = nankeenPush N g w + nankeenPush N g F := by
  funext z
  simp only [nankeenPush,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

lemma nankeen_stable (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i) (d : ∀ i, 0 ≤ F i)
    (u : L ≤ N) (M : ℕ) :
    nankeenV N L α (w+F)-nankeenV N M α (w+F) ≤
      nankeenV N L α w-nankeenV N M α w+nankeenPower N α F := by
  unfold nankeenV
  rw [nankeen_push_add,nankeen_push_add,sub_add_eq_add_sub]
  apply sub_le_sub
  · exact (nankeen_power_add a b (nankeen_nn p N (nankeenHead L)) (nankeen_nn d N (nankeenHead L)) N).trans
      (add_le_add le_rfl (nankeen_mono a b d (nankeen_map u)))
  exact nankeen_power_le a (nankeen_nn p N (nankeenHead M)) fun i _ =>
    le_add_of_nonneg_right (nankeen_nn d ..)

/-- An exceptional measure costs its fractional moment once in
the entire block, even with arbitrarily many elementary heights. -/
theorem nankeen_budget (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i)
    (d : ∀ i, 0 ≤ F i) (n : 0 < X) {clock : ℕ → ℕ} (u : L ≤ M) (l : M ≤ N)
    (v : ∀ H ∈ Ico L M, NankeenCover H (clock H) N X (w+F)) :
    nankeenGain α * (∑ H ∈ Ico L M, ((nankeenCost H (clock H):ℝ)/X)^α) ≤
      nankeenV N L α w - nankeenV N M α w + nankeenPower N α F := by
  exact (nankeen_block a b (fun i => add_nonneg (p i) (d i)) n u l v).trans
    (nankeen_stable a b p d (u.trans l) _)

end CollatzConjecture.Ceiling.OpenComponentPotential

namespace CollatzConjecture.Ceiling.OpenComponentPotential
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier DiagonalVisibility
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

lemma nankeen_support (a : 0 < α) (s : ∀ i > R, w i = 0) (u : R ≤ N) :
    nankeenPower N α w = nankeenPower R α w := by
  symm
  unfold nankeenPower
  apply sum_subset (Icc_subset_Icc le_rfl u)
  intro x m b
  rw [mem_Icc] at m b
  rw [s _ (by omega),Real.zero_rpow a.ne']

lemma nankeen_widen (a : 0 < α) (s : ∀ i > R, w i = 0) (u : R ≤ N) (l : H ≤ R) :
    nankeenV N H α w = nankeenV R H α w := by
  have t : nankeenPush N (nankeenHead H) w = nankeenPush R (nankeenHead H) w := by
    funext y
    symm
    unfold nankeenPush
    apply sum_subset (Icc_subset_Icc le_rfl u)
    intro x m b
    rw [mem_Icc] at m b
    simp [s x (by omega)]
  unfold nankeenV
  rw [t]
  apply nankeen_support a _ u
  intro i b
  refine sum_eq_zero fun x m => ?_
  exact ite_eq_right (show nankeenHead H x ≠ i from
    ((nankeen_bound H (mem_Icc.mp m).2 l).trans_lt b).ne)

lemma nankeen_holder (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i) (R : ℕ) :
    nankeenPower R α w ≤ (R:ℝ)^(1-α) * (∑ i ∈ Icc 1 R, w i)^α := by
  have g : 1 ≤ α⁻¹ := (one_le_inv₀ a).mpr b.le
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Icc 1 R) g
    (f:=fun i => (w i)^α) fun i _ => Real.rpow_nonneg (p i) _
  have s (i : ℕ) : ((w i)^α)^α⁻¹=w i := by
    rw [← Real.rpow_mul (p i),mul_inv_cancel₀ a.ne',Real.rpow_one]
  have z : (Icc 1 R).card=R := by simp
  simp only [s,z] at h
  have t := Real.rpow_le_rpow (Real.rpow_nonneg
    (sum_nonneg (s:=Icc 1 R) (fun i _ => Real.rpow_nonneg (p i) α)) _) h a.le
  rw [← Real.rpow_mul (sum_nonneg (fun i _ => Real.rpow_nonneg (p i) α)),inv_mul_cancel₀ a.ne',
    Real.rpow_one,Real.mul_rpow (by positivity) (sum_nonneg (fun i _ => p i)),
    ← Real.rpow_mul (by positivity),sub_mul,inv_mul_cancel₀ a.ne',one_mul] at t
  exact t

lemma nankeen_small (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i) (s : ∀ i > R, w i = 0)
    (u : R ≤ N) (v : ∑ i ∈ Icc 1 N, w i ≤ X) :
    nankeenPower N α w ≤ (R:ℝ)^(1-α) * X^α := by
  have z := (sum_le_sum_of_subset_of_nonneg (f:=w)
    (Icc_subset_Icc (a₁:=1) le_rfl u) (fun i _ _ => p i)).trans v
  rw [nankeen_support a s u]
  exact (nankeen_holder a b p _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sum_nonneg fun i _ => p i) z a.le) (by positivity))

end CollatzConjecture.Ceiling.OpenComponentPotential
