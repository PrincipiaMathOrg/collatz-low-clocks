import Collatz.Community.Ledger.InverseSquareAgreement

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
# Exact support, two signs and the three parts of the target sum

Write w_z = b_z^2 - sum_{F(u)=z} b_u^2 for the ledger's targetBalance.
Use ordinary visit densities with the starting vertex included.

* canvas_support. The support is exactly 4 and 16 modulo 18.
* canvas_sign, canvas_transient and canvas_cycle. For an odd unit x,
  set z = 3x+1 and d = 1/(21 C x) with C given by denim_floor.
  Off cycles w_z >= 2 d^2. On cycles w_z <= -d^2.
* canvas_interval. For any invariant predicate P the reciprocal
  squares of its odd inputs in [L,R] cost at most 882 C^2 times
  the absolute balances on P in [3L+1,12R+4]. The interval is
  finite, although all the b_z here are unrestricted densities.
* canvas_exact, canvas_cut and canvas_limits. The absolute balances
  on escape, other basins and the basin of 1 converge separately
  to mu(I), 2 mu(J) and 2 b_8^2. At every K >= 4 the three
  nonnegative errors add exactly to obstruction - targetExcess.

Based on the project common-set law, first-odd-landing estimates,
RayAccounting, CommonOrbitPower and PositiveParentLower. This
identifies the supports and amounts. The upper for the first two
parts by the remaining central amount is open.
-/

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

/-- The two incoming ordinary edges over the odd parent x. -/
lemma canvas_parents (o : Odd x) :
    parents (2*(3*x+1)) (3*x+1) = {x,entrance x} := by
  ext u
  simp only [parents,mem_filter,mem_range,mem_insert,mem_singleton,entrance,collatzStep,
    Nat.even_iff]
  have := Nat.odd_iff.mp o
  split <;> omega

lemma canvas_value (f : ℕ → ℝ) (o : Odd x) :
    targetBalance f (3*x+1) = f (3*x+1)^2 - (f x ^ 2 + f (entrance x)^2) := by
  rw [targetBalance,canvas_parents o,sum_pair (show x ≠ entrance x by unfold entrance;omega)]

lemma canvas_from (h : Cyclic z) : ∃ u, collatzStep u = z ∧ reachesTarget u z := by
  obtain ⟨i,p,q⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Function.iterate_succ_apply'] at q
  exact ⟨collatzStep^[j] z,q,⟨j,rfl⟩⟩

lemma canvas_parent (p : DensityList f) (o : Odd x) (h : Cyclic (3*x+1)) :
    Cyclic x ∧ f (3*x+1) = f x ∨
    Cyclic (entrance x) ∧ f (3*x+1) = f (entrance x) := by
  obtain ⟨u,t,r⟩ := canvas_from h
  have b := parent_mem t
  rw [canvas_parents o,mem_insert,mem_singleton] at b
  have e := le_antisymm (visit_along p r) (visit_along p (show reachesTarget (3*x+1) u from ⟨1,t⟩))
  rcases b with rfl|rfl
  · exact Or.inl ⟨h.forward r,e⟩
  exact Or.inr ⟨h.forward r,e⟩

lemma canvas_fork (p : DensityList f) (o : Odd x) (h : ¬Cyclic (3*x+1)) :
    2 * f x * f (entrance x) ≤ targetBalance f (3*x+1) := by
  have e : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
  have l := visit_fork p h (show x ≠ entrance x by unfold entrance;omega)
    e ((entrance_step o).trans e)
  have t := pow_le_pow_left₀ (add_nonneg (visit_nonneg p _) (visit_nonneg p _)) l 2
  rw [canvas_value f o]
  linarith only [t]

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

/-- Both parent masses are bounded below without a periodicity test. -/
lemma canvas_cell (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (o : Odd y) (q : ¬3 ∣ y) (r : reachesTarget z y) (v : y ≤ 21*x) :
    1/(21*C*x) ≤ f z := by
  have b := g f p z (21*x) {y} (by
    intro a w
    rw [mem_singleton] at w
    subst a
    exact ⟨o,q,v,r⟩)
  have := o.pos
  have l : 0 < x := by omega
  rw [card_singleton,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at b
  rw [div_le_iff₀ (by positivity)]
  exact b.trans_eq (by ring)

lemma canvas_floor (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (o : Odd x) (q : ¬3 ∣ x) :
    1/(21*C*x) ≤ f x ∧ 1/(21*C*x) ≤ f (entrance x) := by
  have l := o.pos
  refine ⟨canvas_cell g h p o q ⟨0,rfl⟩ (by omega),?_⟩
  by_cases a : 3 ∣ 4*x+1
  · exact canvas_cell g h p (show Odd (16*x+5) by rw [Nat.odd_iff];omega)
      (by omega) (denim_twice x) (by omega)
  exact canvas_cell g h p (show Odd (4*x+1) by rw [Nat.odd_iff];omega)
    a (denim_raised x) (by omega)

lemma canvas_transient (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (o : Odd x) (q : ¬3 ∣ x) (a : ¬Cyclic (3*x+1)) :
    2*(1/(21*C*x))^2 ≤ targetBalance f (3*x+1) := by
  obtain ⟨u,v⟩ := canvas_floor g h p o q
  refine le_trans ?_ (canvas_fork p o a)
  rw [mul_assoc 2,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul u v (by positivity) (visit_nonneg p _))
    (by norm_num : (0:ℝ) ≤ 2)

lemma canvas_cycle (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (o : Odd x) (q : ¬3 ∣ x) (a : Cyclic (3*x+1)) :
    targetBalance f (3*x+1) ≤ -(1/(21*C*x))^2 := by
  obtain ⟨u,v⟩ := canvas_floor g h p o q
  rw [canvas_value f o]
  rcases canvas_parent p o a with ⟨_,e⟩|⟨_,e⟩
  · rw [e]
    linarith only [pow_le_pow_left₀ (by positivity) v 2]
  rw [e]
  linarith only [pow_le_pow_left₀ (by positivity) u 2]

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

/-- A gap on each individual active coordinate. -/
theorem canvas_sign (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (o : Odd x) (q : ¬3 ∣ x) :
    (Cyclic (3*x+1) ↔ targetBalance f (3*x+1) < 0) ∧
    (¬Cyclic (3*x+1) ↔ 0 < targetBalance f (3*x+1)) := by
  have t := o.pos
  have u : Cyclic (3*x+1) → targetBalance f (3*x+1) < 0 :=
    fun a => lt_of_le_of_lt (canvas_cycle g h p o q a) (neg_neg_of_pos (by positivity))
  have v : ¬Cyclic (3*x+1) → 0 < targetBalance f (3*x+1) :=
    fun a => lt_of_lt_of_le (by positivity) (canvas_transient g h p o q a)
  exact ⟨⟨u,fun b => by_contra fun a => (v a).not_gt b⟩,
    ⟨v,fun b a => b.not_gt (u a)⟩⟩

lemma canvas_price (p : DensityList f) (o : Odd y)
    (a : X ≤ f y) (b : X ≤ f (entrance y)) (l : 0 ≤ X) :
    X^2 ≤ |targetBalance f (3*y+1)| := by
  by_cases q : Cyclic (3*y+1)
  · rw [canvas_value f o]
    rcases canvas_parent p o q with ⟨_,e⟩|⟨_,e⟩
    · rw [e]
      refine le_trans ?_ (neg_le_abs _)
      linarith only [pow_le_pow_left₀ l b 2]
    rw [e]
    refine le_trans ?_ (neg_le_abs _)
    linarith only [pow_le_pow_left₀ l a 2]
  have u := mul_le_mul a b l (visit_nonneg p y)
  refine le_trans ?_ ((canvas_fork p o q).trans (le_abs_self _))
  linarith only [u,sq_nonneg X]

/-- At most one lift is needed to choose the charged target. -/
def canvasOdd (x : ℕ) := if 3 ∣ x then 4*x+1 else x

def canvasAt (x : ℕ) := 3 * canvasOdd x + 1

lemma canvas_at (o : Odd x) :
    3*x+1 ≤ canvasAt x ∧ canvasAt x ≤ 12*x+4 ∧ reachesTarget (3*x+1) (canvasAt x) := by
  unfold canvasAt canvasOdd
  have a : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
  split
  · refine ⟨by omega,by omega,⟨2,?_⟩⟩
    rw [show 3*(4*x+1)+1 = 2*(2*(3*x+1)) by omega]
    exact (show collatzStep (collatzStep (2*(2*(3*x+1)))) = _ by
      rw [denim_double,denim_double])
  exact ⟨le_rfl,by omega,⟨0,rfl⟩⟩

lemma canvas_both (g : DenimFloor C) (h : 0 < C) (p : DensityList f) (o : Odd x) :
    (1/(21*C*x))^2 ≤ |targetBalance f (canvasAt x)| := by
  unfold canvasAt canvasOdd
  have l := o.pos
  split
  next q =>
    have r := show Odd (4*x+1) by rw [Nat.odd_iff];omega
    have w := denim_raised (4*x+1)
    rw [show 4*(4*x+1)+1 = 16*x+5 by omega] at w
    exact canvas_price p r (canvas_cell g h p r (by omega) ⟨0,rfl⟩ (by omega))
      (canvas_cell g h p (show Odd (16*x+5) by rw [Nat.odd_iff];omega)
        (by omega) w (by omega)) (by positivity)
  next q =>
    obtain ⟨u,v⟩ := canvas_floor g h p o q
    exact canvas_price p o u v (by positivity)

theorem canvas_point (g : DenimFloor C) (h : 0 < C) (p : DensityList f) (o : Odd x) :
    1/(x:ℝ)^2 ≤ 441*C^2*|targetBalance f (canvasAt x)| := by
  have l := o.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (canvas_both g h p o) (by positivity))
  exact le_of_eq (by field_simp;ring)

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

lemma canvas_label (p : Stable P) (o : Odd x) (t : P x) : P (canvasAt x) := by
  apply (denim_stable p (canvas_at o).2.2).mpr
  have b := (p x).mp t
  rwa [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)] at b

lemma canvas_once (v : ∀ x ∈ S, canvasAt x ∈ A)
    (u : Set.InjOn canvasAt S) (f : ℕ → ℝ) :
    ∑ x ∈ S, |targetBalance f (canvasAt x)| ≤ ∑ z ∈ A, |targetBalance f z| := by
  rw [← sum_image (f:=fun z => |targetBalance f z|) u]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro z b
  obtain ⟨x,l,rfl⟩ := mem_image.mp b
  exact v x l

lemma canvas_twice (v : ∀ x ∈ S, canvasAt x ∈ A) (f : ℕ → ℝ) :
    ∑ x ∈ S, |targetBalance f (canvasAt x)| ≤ 2*∑ z ∈ A, |targetBalance f z| := by
  rw [← sum_filter_add_sum_filter_not S (fun x => 3 ∣ x),two_mul]
  refine add_le_add (canvas_once (fun x h => v x (mem_filter.mp h).1) ?_ f)
    (canvas_once (fun x h => v x (mem_filter.mp h).1) ?_ f)
  · intro x l y r t
    rw [canvasAt,canvasAt,canvasOdd,canvasOdd,ite_eq_left (mem_filter.mp l).2,
      ite_eq_left (mem_filter.mp r).2] at t
    omega
  intro x l y r t
  rw [canvasAt,canvasAt,canvasOdd,canvasOdd,ite_eq_right (mem_filter.mp l).2,
    ite_eq_right (mem_filter.mp r).2] at t
  omega

noncomputable def canvasMass (P : ℕ → Prop) (f : ℕ → ℝ) (A : Finset ℕ) :=
  ∑ z ∈ A with P z, |targetBalance f z|

/-- The selected charges are inside a specific finite target list.
No limit in the size of that list is needed. -/
theorem canvas_finite (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (r : Stable P) (u : ∀ x ∈ S, Odd x ∧ P x) (v : ∀ x ∈ S, canvasAt x ∈ A) :
    ∑ x ∈ S, 1/(x:ℝ)^2 ≤ 882*C^2*canvasMass P f A := by
  have d : ∀ x ∈ S, canvasAt x ∈ A.filter P :=
    fun x b => mem_filter.mpr ⟨v x b,canvas_label r (u x b).1 (u x b).2⟩
  have a := sum_le_sum (s:=S) (fun x b => canvas_point g h p (u x b).1)
  rw [← mul_sum] at a
  refine a.trans ((mul_le_mul_of_nonneg_left (canvas_twice d f) (by positivity)).trans_eq ?_)
  rw [canvasMass]
  ring

theorem canvas_interval (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (r : Stable P) (L R : ℕ) :
    ∑ x ∈ Icc L R with Odd x ∧ P x, 1/(x:ℝ)^2 ≤
      882*C^2*canvasMass P f (Icc (3*L+1) (12*R+4)) := by
  refine canvas_finite g h p r (fun x b => (mem_filter.mp b).2) ?_
  intro x b
  obtain ⟨v,o,-⟩ := mem_filter.mp b
  obtain ⟨q,d⟩ := mem_Icc.mp v
  obtain ⟨e,j,-⟩ := canvas_at o
  exact mem_Icc.mpr ⟨by omega,by omega⟩

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

noncomputable def canvasCount (P : ℕ → Prop) (A : Finset ℕ) (s : Set ℕ) :=
  ∑ z ∈ A with P z, |delta s z|

lemma canvas_read (p : DensityList f) (P : ℕ → Prop) (A : Finset ℕ) :
    Tendsto (fun N => mean N (canvasCount P A)) atTop (𝓝 (canvasMass P f A)) := by
  refine (tendsto_finsetSum
    (f:=fun z N => |targetBalance (densitiesAt N) z|)
    (A.filter P) (fun z _ => (balance_limit p z).abs)).congr ?_
  intro N
  unfold canvasCount
  rw [mean_sum N _ (fun z s => |delta s z|)]
  exact sum_congr rfl fun z _ => (mean_absolute N z).symm

lemma canvas_subset (P : ℕ → Prop) (A : Finset ℕ) (x y : ℕ) :
    canvasCount P A (Common x y) ≤ points (Common x y) := by
  refine le_trans ?_ (score_bound (A.sup id) x y)
  exact sum_le_sum_of_subset_of_nonneg
    (fun z h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) (mem_filter.mp h).1)))
    (fun _ _ _ => abs_nonneg _)

lemma canvas_pay (h : CommonLaw μ) (p : DensityList f)
    (l : 0 ≤ X) (v : ∀ x y, P x → points (Common x y) ≤ X * flag (Q (Common x y)))
    (r : Stable P) (A : Finset ℕ) :
    canvasMass P f A ≤ X * μ Q := by
  refine le_of_tendsto_of_tendsto' (canvas_read p P A) ((event_limit h Q).const_mul X)
    (fun N => ?_)
  rw [← mean_scale]
  refine mean_mono (fun x y => ?_) N
  by_cases b : P x
  · exact (canvas_subset P A x y).trans (v x y b)
  refine le_trans (b:=(0:ℝ)) ?_ (mul_nonneg l (flag_bounds _).1)
  apply le_of_eq
  refine sum_eq_zero fun z k => ?_
  have t : z ∉ Common x y := fun w => b ((denim_stable r w.1).mpr (mem_filter.mp k).2)
  rw [delta_absent t,abs_zero]

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

lemma canvas_door (t : OtherFork (Common x y)) : Other x := by
  obtain ⟨a,w,d,l⟩ := other_door.mp t
  refine (denim_stable other_stable w.1).mpr ⟨?_,fun u => ?_⟩
  · exact (ancestor_bounded (show reachesTarget (collatzStep a) a from ⟨1,rfl⟩)).mpr d.2.bounded
  rcases path_eight u with v|v
  · exact d.1 ((show Cyclic 1 from ⟨3,by decide,by decide⟩).forward v)
  exact l (door_unique d main_door ⟨0,rfl⟩ v)

lemma canvas_eight (t : 8 ∈ Common x y) : One x :=
  follows t.1 (show reachesTarget 1 8 from ⟨3,by decide⟩)

lemma canvas_bounded (t : One x) : Bounded x :=
  (ancestor_bounded (show reachesTarget 1 x from t)).mpr
    (show Cyclic 1 from ⟨3,by decide,by decide⟩).bounded

theorem canvas_escape (p : DensityList f) (h : CommonLaw μ) (A : Finset ℕ) :
    canvasMass Escapes f A ≤ μ Set.Infinite := by
  refine le_trans (canvas_pay h p (show (0:ℝ) ≤ 1 by norm_num)
    (Q:=Set.Infinite) ?_ open_stable A) (one_mul _).le
  intro x y b
  have t : ¬OtherFork (Common x y) := fun r => b (canvas_door r).1
  have u : 8 ∉ Common x y := fun r => b (canvas_bounded (canvas_eight r))
  rw [score_split,flag_no t,flag_no u]
  linarith

theorem canvas_foreign (p : DensityList f) (h : CommonLaw μ) (A : Finset ℕ) :
    canvasMass Other f A ≤ 2*μ OtherFork := by
  refine canvas_pay h p (by norm_num) ?_ other_stable A
  intro x y b
  have v : ¬(Common x y).Infinite := fun a => (common_infinite.mp a).2 b.1
  have u : 8 ∉ Common x y := fun r => b.2 (canvas_eight r)
  rw [score_split,flag_no v,flag_no u]
  linarith

theorem canvas_good (p : DensityList f) (h : CommonLaw μ) (A : Finset ℕ) :
    canvasMass One f A ≤ 2*(f 8)^2 := by
  have e : μ (fun s => 8 ∈ s) = (f 8)^2 :=
    tendsto_nhds_unique (event_limit h _) (((p 8).pow 2).congr
      (fun N => (mean_visit N 8).symm))
  rw [← e]
  refine canvas_pay h p (by norm_num) ?_ one_stable A
  intro x y b
  have v : ¬(Common x y).Infinite := fun a => (common_infinite.mp a).2 (canvas_bounded b)
  have t : ¬OtherFork (Common x y) := fun r => (canvas_door r).2 b
  rw [score_split,flag_no v,flag_no t]
  linarith

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

lemma canvas_split (f : ℕ → ℝ) (A : Finset ℕ) :
    canvasMass One f A + canvasMass Escapes f A + canvasMass Other f A =
      ∑ z ∈ A, |targetBalance f z| := by
  simp only [canvasMass,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : One z
  · simp [Escapes,Other,a,canvas_bounded a]
  by_cases b : Bounded z <;> simp [Escapes,Other,a,b]

lemma canvas_four (p : DensityList f) : targetBalance f 4 = -(f 8)^2 :=
  tendsto_nhds_unique (balance_limit p 4) (((p 8).pow 2).neg.congr fun N => (reference N).symm)

theorem canvas_exact (p : DensityList f) (k : 4 ≤ K) :
    targetExcess K f =
      (canvasMass Escapes f (range (K+1)) + canvasMass Other f (range (K+1))) -
      (2*(f 8)^2-canvasMass One f (range (K+1))) := by
  have t := canvas_split f (range (K+1))
  rw [← add_sum_erase _ _ (show 4 ∈ range (K+1) by simp;omega),canvas_four p,
    abs_neg,abs_of_nonneg (sq_nonneg _)] at t
  rw [targetExcess]
  linarith only [t]

theorem canvas_cut (p : DensityList f) (h : CommonLaw μ) (k : 4 ≤ K) :
    0 ≤ μ Set.Infinite - canvasMass Escapes f (range (K+1)) ∧
    0 ≤ 2*μ OtherFork - canvasMass Other f (range (K+1)) ∧
    0 ≤ 2*(f 8)^2 - canvasMass One f (range (K+1)) ∧
    (μ Set.Infinite - canvasMass Escapes f (range (K+1))) +
      (2*μ OtherFork - canvasMass Other f (range (K+1))) +
      (2*(f 8)^2 - canvasMass One f (range (K+1))) =
      obstruction μ - targetExcess K f := by
  refine ⟨sub_nonneg.mpr (canvas_escape p h _),sub_nonneg.mpr (canvas_foreign p h _),
    sub_nonneg.mpr (canvas_good p h _),?_⟩
  rw [canvas_exact p k,obstruction]
  ring

lemma canvas_lower (p : DensityList f) (h : CommonLaw μ) (k : 4 ≤ K) :
    μ Set.Infinite - (obstruction μ - targetExcess K f) ≤
      canvasMass Escapes f (range (K+1)) ∧
    2*μ OtherFork - (obstruction μ - targetExcess K f) ≤
      canvasMass Other f (range (K+1)) ∧
    2*(f 8)^2 - (obstruction μ - targetExcess K f) ≤
      canvasMass One f (range (K+1)) := by
  obtain ⟨a,b,c,e⟩ := canvas_cut p h k
  exact ⟨by linarith only [b,c,e],by linarith only [a,c,e],by linarith only [a,b,e]⟩

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

lemma canvas_squeeze (p : DensityList f) (h : CommonLaw μ)
    (l : ∀ K, 4 ≤ K → X - (obstruction μ - targetExcess K f) ≤ F K)
    (u : ∀ K, F K ≤ X) : Tendsto F atTop (𝓝 X) := by
  have t := (excess_limit p h).const_sub (obstruction μ)
  rw [sub_self] at t
  have d := t.const_sub X
  rw [sub_zero] at d
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' d tendsto_const_nhds
    ((eventually_ge_atTop 4).mono l) (Eventually.of_forall u)

/-- The three limits exist separately and the unobserved parts
have total exactly the error of the original sign test. -/
theorem canvas_limits (p : DensityList f) (h : CommonLaw μ) :
    Tendsto (fun K => canvasMass Escapes f (range (K+1))) atTop (𝓝 (μ Set.Infinite)) ∧
    Tendsto (fun K => canvasMass Other f (range (K+1))) atTop (𝓝 (2*μ OtherFork)) ∧
    Tendsto (fun K => canvasMass One f (range (K+1))) atTop (𝓝 (2*(f 8)^2)) :=
  ⟨canvas_squeeze p h (fun _ k => (canvas_lower p h k).1) (fun _ => canvas_escape p h _),
   canvas_squeeze p h (fun _ k => (canvas_lower p h k).2.1) (fun _ => canvas_foreign p h _),
   canvas_squeeze p h (fun _ k => (canvas_lower p h k).2.2) (fun _ => canvas_good p h _)⟩

lemma canvas_monotone (P : ℕ → Prop) (f : ℕ → ℝ) (u : A ⊆ S) :
    canvasMass P f A ≤ canvasMass P f S :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ u) (fun _ _ _ => abs_nonneg _)

lemma canvas_nonneg (P : ℕ → Prop) (f : ℕ → ℝ) (A : Finset ℕ) :
    0 ≤ canvasMass P f A := sum_nonneg fun _ _ => abs_nonneg _

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

lemma canvas_multiple (p : DensityList f) (o : Odd x) (q : 3 ∣ x) : f x = 0 := by
  obtain ⟨_,w,_,v⟩ := uniform_cells
  have c : CellLaw w := fun R a => (v R a).1
  have e : reachesTarget x = Land x x := by
    funext y
    refine propext ⟨fun r => ?_,fun t => (firstOddLanding_some_spec t).2.2⟩
    obtain ⟨a,t,u⟩ := land_before le_rfl o r
    have := no_odd_ancestor (firstOddLanding_some_spec t).2.1 q u
    rwa [this] at t
  have d := p x
  unfold predecessorFraction at d
  rw [e] at d
  exact (tendsto_nhds_unique d (c x x)).trans (off_unit c q x)

lemma canvas_arrival (z x : ℕ) :
    flag (reachesTarget z x) ≤ flag (x ≤ z) +
      ∑ u ∈ parents (2*z) z, flag (reachesTarget u x) := by
  have t : 0 ≤ ∑ u ∈ parents (2*z) z, flag (reachesTarget u x) :=
    sum_nonneg fun _ _ => (flag_bounds _).1
  by_cases q : x ≤ z
  · rw [flag_yes q]
    exact (flag_bounds _).2.trans (le_add_of_nonneg_right t)
  rw [flag_no q,zero_add]
  by_cases r : reachesTarget z x
  · obtain ⟨i,e⟩ := r
    cases i with
    | zero => exact (q (le_of_eq e)).elim
    | succ i =>
      rw [Function.iterate_succ_apply'] at e
      have g := single_le_sum (f:=fun u => flag (reachesTarget u x))
        (fun _ _ => (flag_bounds _).1) (parent_mem e)
      rw [flag_yes (show reachesTarget (collatzStep^[i] x) x from ⟨i,rfl⟩)] at g
      exact (flag_bounds _).2.trans g
  rw [flag_no r]
  exact t

lemma canvas_above (p : DensityList f) (z : ℕ) :
    f z ≤ ∑ u ∈ parents (2*z) z, f u := by
  have d : Tendsto (fun n : ℕ => (z:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l := d.add (tendsto_finsetSum (f:=fun a => predecessorFraction a)
    (parents (2*z) z) (fun a _ => p a))
  rw [zero_add] at l
  refine le_of_tendsto_of_tendsto' (p z) l (fun N => ?_)
  simp only [predecessorFraction,← total_norm,← sum_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have w := sum_le_sum (s:=Icc 1 N) (fun x _ => canvas_arrival z x)
  rw [sum_add_distrib,sum_comm (s:=Icc 1 N)] at w
  exact w.trans (add_le_add_left (total_supported N z _ (fun x b => b)) _)

end CollatzConjecture.Ceiling.LocalBalanceSupport

namespace CollatzConjecture.Ceiling.LocalBalanceSupport
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower UniformLandingFloor InwardBalance InverseSquareAgreement
open RayAccounting (visit_fork visit_along visit_nonneg visit_twice)
open CertifiedTargetMargin (off_unit no_odd_ancestor total total_norm total_supported)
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

lemma canvas_residues (z : ℕ) :
    z % 18 = 4 ∨ z % 18 = 16 ↔ ∃ x, Odd x ∧ ¬3 ∣ x ∧ 3*x+1=z := by
  constructor
  · intro l
    refine ⟨z/3,Nat.odd_iff.mpr (by omega),by omega,by omega⟩
  rintro ⟨x,o,q,e⟩
  have t := Nat.odd_iff.mp o
  omega

lemma canvas_outside (p : DensityList f) (q : ¬(z % 18 = 4 ∨ z % 18 = 16)) :
    targetBalance f z = 0 := by
  have e : collatzStep (2*z) = z := denim_double z
  have t (u : ℕ) (b : u ∈ parents (2*z) z) (v : u ≠ 2*z) : f u = 0 := by
    have r := (mem_filter.mp b).2
    rcases Nat.even_or_odd u with d|o
    · rw [collatzStep,ite_eq_left d] at r
      rw [Nat.even_iff] at d
      omega
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)] at r
    refine canvas_multiple p o (by_contra fun a => ?_)
    exact q ((canvas_residues z).mpr ⟨u,o,a,r⟩)
  have a := canvas_above p z
  rw [sum_eq_single_of_mem _ (parent_mem e) t] at a
  have w := le_antisymm a (visit_along p (visit_twice z))
  rw [targetBalance,sum_eq_single_of_mem _ (parent_mem e)
    (fun u b v => by rw [t u b v];norm_num),w,sub_self]

theorem canvas_support (p : DensityList f) (z : ℕ) :
    targetBalance f z ≠ 0 ↔ z % 18 = 4 ∨ z % 18 = 16 := by
  refine ⟨fun b => by_contra fun a => b (canvas_outside p a),fun v => ?_⟩
  obtain ⟨x,o,q,rfl⟩ := (canvas_residues z).mp v
  obtain ⟨C,h,g⟩ := denim_floor
  rcases em (Cyclic (3*x+1)) with t|t
  · exact ((canvas_sign g h p o q).1.mp t).ne
  exact ((canvas_sign g h p o q).2.mp t).ne'

lemma canvas_product (p : DensityList f) (o : Odd x) (q : ¬Cyclic (3*x+1)) :
    targetBalance f (3*x+1) = 2 * f x * f (entrance x) := by
  have v := canvas_above p (3*x+1)
  rw [canvas_parents o,sum_pair (show x ≠ entrance x by unfold entrance;omega)] at v
  have e : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
  have l := visit_fork p q (show x ≠ entrance x by unfold entrance;omega)
    e ((entrance_step o).trans e)
  rw [canvas_value f o,le_antisymm v l]
  ring

end CollatzConjecture.Ceiling.LocalBalanceSupport
