import Collatz.Community.Ledger.IncomparableVisitProduct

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
# Maximal rectangular balances, site by site

Pointwise comparison (1) of n-c1c46c7f72. Write b_z for ordinary
visiting density including date zero. At each z consider the product
of the two observed visit frequencies minus the sum of corresponding
products at its ordinary parents. The two sides can have different
sample sizes. Take the supremum of its absolute value separately
at each site.

* whipcordShift chooses one comparison site P(z), independent of
  both samples. For positive z this lies between z and 16z and
  equals z on the support of the limiting balances.
* whipcord_transfer and whipcord_sandwich. The maximal empirical
  absolute value lies between the true absolute balance at z and a
  constant times the one at P(z), uniformly. This uses the maximal
  visit estimate of IncomparableVisitProduct and the lower bounds
  on the two incoming masses from LocalBalanceSupport.
* whipcord_cancel handles a cycle by exact cancellation of one
  parent for each finite sample. At a transient site the off-diagonal
  products have the correct sign and are monotone in their slots.

This controls the tails even when the sizes are chosen after seeing
the site. The value of the limiting total outside the home entrance
is not determined.
-/

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


def WhipcordActive (z : ℕ) := z % 18 = 4 ∨ z % 18 = 16

instance (z : ℕ) : Decidable (WhipcordActive z) := by
  unfold WhipcordActive
  infer_instance

/-- A single comparison site, independent of both rectangle sides. -/
def whipcordShift (z : ℕ) :=
  if 3 ∣ z then 6*z+4 else
  if WhipcordActive z then z else
  if WhipcordActive (2*z) then 2*z else
  if WhipcordActive (4*z) then 4*z else
  if WhipcordActive (8*z) then 8*z else 16*z

lemma whipcord_le (z : ℕ) : z ≤ whipcordShift z := by
  unfold whipcordShift
  split_ifs <;> omega

lemma whipcord_up (l : 0 < z) : whipcordShift z ≤ 16*z := by
  unfold whipcordShift
  split_ifs <;> omega

lemma whipcord_active (z : ℕ) : WhipcordActive (whipcordShift z) := by
  have t : z%18 < 18 := Nat.mod_lt _ (by decide)
  have r (j : ℕ) : j*z % 18 = j*(z%18)%18 := (Nat.mul_mod_mod ..).symm
  have g : 3 ∣ z ↔ 3 ∣ z%18 := by omega
  have h : WhipcordActive z ∨ WhipcordActive (2*z) ∨ WhipcordActive (4*z) ∨
      WhipcordActive (8*z) ∨ WhipcordActive (16*z) ∨ 3 ∣ z := by
    unfold WhipcordActive
    rw [r 2,r 4,r 8,r 16,g]
    interval_cases z%18 <;> decide
  unfold whipcordShift
  split_ifs
  · unfold WhipcordActive; omega
  all_goals first | assumption | (rcases h with g|g|g|g|g|g <;> first | assumption | contradiction)

lemma whipcord_map (p : DensityList f) (z : ℕ) :
    |targetBalance f z| ≤ |targetBalance f (whipcordShift z)| := by
  by_cases a : WhipcordActive z
  · have g : ¬3 ∣ z := by unfold WhipcordActive at a; omega
    rw [whipcordShift,ite_eq_right g,ite_eq_left a]
  rw [canvas_outside p a,abs_zero]
  exact abs_nonneg _

lemma whipcord_lift (p : DensityList f) (q : ¬WhipcordActive z) : f (2*z) = f z := by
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
  exact le_antisymm (visit_along p (visit_twice z)) a

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


lemma whipcord_move (p : DensityList f) (g : ¬3 ∣ z) (v : ¬Cyclic z) :
    f z = f (whipcordShift z) ∧ ¬Cyclic (whipcordShift z) := by
  rw [whipcordShift,ite_eq_right g]
  split
  · exact ⟨rfl,v⟩
  next q =>
    have t := (whipcord_lift p q).symm
    have r := double_off v
    split
    · exact ⟨t,r⟩
    next q =>
      have d := t.trans (whipcord_lift p q).symm
      have l := double_off r
      rw [show 2*(2*z) = 4*z by omega] at d l
      split
      · exact ⟨d,l⟩
      next q =>
        have a := d.trans (whipcord_lift p q).symm
        have b := double_off l
        rw [show 2*(4*z) = 8*z by omega] at a b
        split
        · exact ⟨a,b⟩
        next q =>
          rw [show 16*z = 2*(8*z) by omega]
          exact ⟨a.trans (whipcord_lift p q).symm,double_off b⟩

lemma whipcord_floor (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (l : 0 < z) : ∃ x, Odd x ∧ 3*x+1 = whipcordShift z ∧
      1/(z:ℝ) ≤ (21*C*16) * f x ∧ 1/(z:ℝ) ≤ (21*C*16) * f (entrance x) := by
  obtain ⟨x,o,a,r⟩ := (canvas_residues _).mp (whipcord_active z)
  have d : 0 < x := o.pos
  have b : (x:ℝ) ≤ 16*z := by
    exact_mod_cast (show x ≤ 16*z by have := whipcord_up l; omega)
  have t : 1/(z:ℝ) ≤ (21*C*16) * (1/(21*C*x)) := by
    field_simp
    linarith only [b]
  obtain ⟨u,v⟩ := canvas_floor g h p o a
  exact ⟨x,o,r,t.trans (mul_le_mul_of_nonneg_left u (by positivity)),
    t.trans (mul_le_mul_of_nonneg_left v (by positivity))⟩

lemma whipcord_atom (g : DenimFloor C) (h : 0 < C) (p : DensityList f) (l : 0 < z) :
    (1/(z:ℝ))^2 ≤ (21*C*16)^2 * |targetBalance f (whipcordShift z)| := by
  obtain ⟨x,o,r,u,v⟩ := whipcord_floor g h p l
  have t := canvas_price p o ((div_le_iff₀' (by positivity)).mpr u)
    ((div_le_iff₀' (by positivity)).mpr v) (by positivity)
  rw [r,div_pow,div_le_iff₀' (by positivity)] at t
  exact t

lemma whipcord_charge (g : DenimFloor C) (h : 0 < C) (p : DensityList f)
    (l : 0 < z) (q : ¬3 ∣ z) (t : ¬Cyclic z) :
    (1/(z:ℝ)) * f z ≤ (21*C*16) * |targetBalance f (whipcordShift z)| := by
  obtain ⟨x,o,r,u,v⟩ := whipcord_floor g h p l
  obtain ⟨b,a⟩ := whipcord_move p q t
  rw [← r] at b a ⊢
  have e := canvas_above p (3*x+1)
  rw [canvas_parents o,sum_pair (show x ≠ entrance x by unfold entrance;omega)] at e
  refine le_trans (mul_le_mul_of_nonneg_left (b.le.trans e) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((canvas_fork p o a).trans (le_abs_self _)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right u (visit_nonneg p (entrance x)),
    mul_le_mul_of_nonneg_right v (visit_nonneg p x)]

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


/-- The two empirical averages may use completely different sample sizes. -/
noncomputable def whipcordRow (M N z : ℕ) : ℝ :=
  densitiesAt M z * densitiesAt N z -
    ∑ u ∈ parents (2*z) z, densitiesAt M u * densitiesAt N u

lemma whipcord_members (t : u ∈ parents (2*z) z) :
    u = 2*z ∨ Odd u ∧ z = 3*u+1 := by
  have b := (mem_filter.mp t).2
  rw [collatzStep] at b
  rw [Nat.odd_iff]
  split at b
  next h => rw [Nat.even_iff] at h; omega
  next h => rw [Nat.even_iff] at h; omega

lemma whipcord_card (z : ℕ) : (parents (2*z) z).card ≤ 2 := by
  have d : parents (2*z) z ⊆ {2*z,z/3} := by
    intro u h
    rcases whipcord_members h with e|⟨o,e⟩
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (by omega)))
  refine (card_le_card d).trans ?_
  exact (card_insert_le _ _).trans (by simp)

lemma whipcord_size (l : 0 < z) (t : u ∈ parents (2*z) z) :
    0 < u ∧ z ≤ 4*u := by
  rcases whipcord_members t with e|⟨o,e⟩
  · omega
  have := o.pos
  omega

lemma whipcord_reach (t : reachesTarget z u) (N : ℕ) : densitiesAt N u ≤ densitiesAt N z :=
  by
    change positiveStartsFraction (reachesTarget u) N ≤ positiveStartsFraction (reachesTarget z) N
    exact positiveStartsFraction_mono (fun _ q => follows q t) N

lemma whipcord_along (t : u ∈ parents (2*z) z) (N : ℕ) : densitiesAt N u ≤ densitiesAt N z :=
  whipcord_reach ⟨1,(mem_filter.mp t).2⟩ _

lemma whipcord_two (d : S.card ≤ 2) (a : 0 ≤ B)
    (b : ∀ u ∈ S, f u ≤ B) : ∑ u ∈ S, f u ≤ 2*B := by
  refine le_trans (sum_le_card_nsmul S f B b) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) a

lemma whipcord_nonunit (l : 0 < z) (q : 3 ∣ z) (M N : ℕ) :
    |whipcordRow M N z| ≤ (1/(z:ℝ))^2 := by
  have b : parents (2*z) z = {2*z} := by
    ext u
    rw [mem_singleton]
    refine ⟨fun h => ?_,fun e => by rw [e]; exact parent_mem (denim_double z)⟩
    rcases whipcord_members h with e|⟨_,e⟩ <;> omega
  rw [whipcordRow,b,sum_singleton,abs_le]
  have v := whipcord_along (parent_mem (denim_double z))
  have a := mul_le_mul (v M) (v N) (pinwale_nn _ _) (pinwale_nn _ _)
  have g := mul_le_mul (pinwale_multiple q l M) (pinwale_multiple q l N)
    (pinwale_nn _ _) (by positivity)
  constructor
  · exact (neg_nonpos.mpr (sq_nonneg _)).trans (sub_nonneg.mpr a)
  exact (sub_le_self _ (mul_nonneg (pinwale_nn _ _) (pinwale_nn _ _))).trans
    (g.trans_eq (sq _).symm)

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


/-- The vertex and its cyclic parent have identical sets of visitors,
including at date zero. This applies before taking any limit. -/
lemma whipcord_cancel (a : Cyclic z) (p : DensityList f) (M N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ parents (2*z) z ∧
      |whipcordRow M N z| = ∑ u ∈ S, densitiesAt M u * densitiesAt N u ∧
      |targetBalance f z| = ∑ u ∈ S, f u ^ 2 := by
  obtain ⟨u,b,c⟩ := canvas_from a
  have v := parent_mem b
  have d (k : ℕ) : densitiesAt k z = densitiesAt k u :=
    le_antisymm (whipcord_reach c k) (whipcord_along v k)
  have e : f z = f u := le_antisymm (visit_along p c)
    (visit_along p (show reachesTarget z u from ⟨1,b⟩))
  have t (x y : ℝ) : x - (y+x) = -y := by ring
  refine ⟨(parents (2*z) z).erase u,erase_subset ..,?_,?_⟩
  · rw [whipcordRow,d M,d N,← sum_erase_add _ _ v,t,abs_neg,
      abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (pinwale_nn _ _) (pinwale_nn _ _))]
  rw [targetBalance,e,← sum_erase_add _ _ v,t,abs_neg,
    abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

def WhipcordMax (f : ℕ → ℝ) (B : ℝ) :=
  ∀ ⦃z : ℕ⦄, 0 < z → ∀ N, densitiesAt N z ≤ B*f z + 1/(z:ℝ)

lemma whipcord_parent (l : 0 < z) (q : WhipcordMax f B) (t : u ∈ parents (2*z) z)
    (N : ℕ) : densitiesAt N u ≤ B*f u + 4*(1/(z:ℝ)) := by
  obtain ⟨a,b⟩ := whipcord_size l t
  refine (q a N).trans (add_le_add_right ?_ _)
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast b

lemma whipcord_cycle (l : 0 < z) (a : Cyclic z) (p : DensityList f)
    (b : 0 < B) (q : WhipcordMax f B) (M N : ℕ) :
    |whipcordRow M N z| ≤ 2*B^2 * |targetBalance f z| + 64*(1/(z:ℝ))^2 := by
  obtain ⟨S,h,d,e⟩ := whipcord_cancel a p M N
  rw [d,e]
  have i : S.card ≤ 2 := (card_le_card h).trans (whipcord_card _)
  calc
    _ ≤ ∑ u ∈ S, (2*B^2*f u^2 + 32*(1/(z:ℝ))^2) := by
      refine sum_le_sum fun u r => ?_
      have n := visit_nonneg p u
      refine (mul_le_mul (whipcord_parent l q (h r) M) (whipcord_parent l q (h r) N)
        (pinwale_nn _ _) (by positivity)).trans ?_
      linarith only [sq_nonneg (B*f u - 4*(1/(z:ℝ)))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      apply add_le_add_right
      exact (whipcord_two (f:=fun _ => 32*(1/(z:ℝ))^2) i (by positivity)
        (fun _ _ => le_rfl)).trans_eq (by ring)

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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

lemma whipcord_arrival (z x : ℕ) :
    flag (reachesTarget z x) ≤ flag (x = z) +
      ∑ u ∈ parents (2*z) z, flag (reachesTarget u x) := by
  have t : 0 ≤ ∑ u ∈ parents (2*z) z, flag (reachesTarget u x) :=
    sum_nonneg fun _ _ => (flag_bounds _).1
  by_cases q : x = z
  · rw [flag_yes q]
    exact (flag_bounds _).2.trans (le_add_of_nonneg_right t)
  rw [flag_no q,zero_add]
  by_cases r : reachesTarget z x
  · obtain ⟨i,e⟩ := r
    cases i with
    | zero => exact (q e).elim
    | succ i =>
      rw [Function.iterate_succ_apply'] at e
      have g := single_le_sum (f:=fun u => flag (reachesTarget u x))
        (fun _ _ => (flag_bounds _).1) (parent_mem e)
      rw [flag_yes (show reachesTarget (collatzStep^[i] x) x from ⟨i,rfl⟩)] at g
      exact (flag_bounds _).2.trans g
  rw [flag_no r]
  exact t


lemma whipcord_initial (l : 0 < z) (N : ℕ) :
    total N (fun x => x = z) / N ≤ 1/(z:ℝ) := by
  unfold total
  by_cases a : z ≤ N
  · rw [sum_eq_single_of_mem z (mem_Icc.mpr ⟨l,a⟩) (fun u _ d => flag_no d),
      flag_yes rfl]
    exact one_div_le_one_div_of_le (by exact_mod_cast l) (by exact_mod_cast a)
  have e : ∀ u ∈ Icc 1 N, flag (u=z) = 0 :=
    fun u b => flag_no (by have := (mem_Icc.mp b).2; omega)
  rw [sum_eq_zero e,zero_div]
  positivity

lemma whipcord_upper (l : 0 < z) (N : ℕ) :
    densitiesAt N z ≤ 1/(z:ℝ) + ∑ u ∈ parents (2*z) z, densitiesAt N u := by
  have b := whipcord_initial l N
  refine le_trans ?_ (add_le_add_left b _)
  simp only [densitiesAt,predecessorFraction,← total_norm,← sum_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have w := sum_le_sum (s:=Icc 1 N) (fun x _ => whipcord_arrival z x)
  rw [sum_add_distrib,sum_comm (s:=Icc 1 N)] at w
  exact w

lemma whipcord_lower (v : ¬Cyclic z) (N : ℕ) :
    ∑ u ∈ parents (2*z) z, densitiesAt N u ≤ densitiesAt N z := by
  simp only [densitiesAt,predecessorFraction,← total_norm,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold total
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases g : ∃ u ∈ parents (2*z) z, reachesTarget u x
  · obtain ⟨u,a,e⟩ := g
    have r := (mem_filter.mp a).2
    have d (w) (i : w ∈ parents (2*z) z) (b : w ≠ u) : flag (reachesTarget w x) = 0 :=
      flag_no fun t => visit_exclusive v b (mem_filter.mp i).2 r t e
    rw [sum_eq_single_of_mem _ a d,flag_yes e,flag_yes (follows e ⟨1,r⟩)]
  push Not at g
  rw [sum_eq_zero (fun u h => flag_no (g u h))]
  exact (flag_bounds _).1

lemma whipcord_equal (p : DensityList f) (v : ¬Cyclic z) :
    ∑ u ∈ parents (2*z) z, f u = f z :=
  le_antisymm (le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun u _ => p u))
    (p z) (whipcord_lower v)) (canvas_above p z)

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


/-- Deleting the matching parent products leaves a monotone expression
on the nonnegative orthant. Allow an extra initial-visit term on each side. -/
lemma whipcord_positive {a b : ℕ → ℝ} (f₁ : ∀ i ∈ S, 0 ≤ a i)
    (f₂ : ∀ i ∈ S, 0 ≤ b i) (x : ∑ i ∈ S, a i ≤ X) (y : ∑ i ∈ S, b i ≤ Y) :
    0 ≤ X*Y - ∑ i ∈ S, a i * b i := by
  rw [sub_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right x ((sum_nonneg f₂).trans y))
  rw [sum_mul]
  exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left
    ((single_le_sum f₂ h).trans y) (f₁ i h)

lemma whipcord_mixed {a b : ℕ → ℝ} (f₁ : ∀ i ∈ S, 0 ≤ a i)
    (f₂ : ∀ i ∈ S, 0 ≤ b i) (g₁ : ∀ i ∈ S, a i ≤ w i) (g₂ : ∀ i ∈ S, b i ≤ w i)
    (x : 0 ≤ X) (y : 0 ≤ Y) (e : 0 ≤ ε)
    (t : X ≤ ε + ∑ i ∈ S, a i) (u : Y ≤ ε + ∑ i ∈ S, b i) :
    X*Y - ∑ i ∈ S, a i * b i ≤ (ε + ∑ i ∈ S, w i)^2 - ∑ i ∈ S, w i ^ 2 := by
  have n : ∀ i ∈ S, 0 ≤ w i := fun i r => (f₁ i r).trans (g₁ i r)
  have f := mul_le_mul t u y (x.trans t)
  have d : 0 ≤ ∑ i ∈ S, w i := sum_nonneg n
  have g : (∑ i ∈ S, a i) * (∑ i ∈ S, b i) - (∑ i ∈ S, a i*b i) ≤
      (∑ i ∈ S, w i) * (∑ i ∈ S, w i) - ∑ i ∈ S, w i^2 := by
    rw [sum_mul,sum_mul (f:=w),← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i h => ?_
    rw [sq,← mul_sub,← mul_sub,← sum_erase_eq_sub h,← sum_erase_eq_sub h]
    exact mul_le_mul (g₁ i h) (sum_le_sum fun j b => g₂ j (mem_of_mem_erase b))
      (sum_nonneg fun j b => f₂ j (mem_of_mem_erase b)) (n i h)
  have k := mul_le_mul_of_nonneg_left (sum_le_sum g₁) e
  have l := mul_le_mul_of_nonneg_left (sum_le_sum g₂) e
  linarith only [f,g,k,l]

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


lemma whipcord_transient (l : 0 < z) (v : ¬Cyclic z) (p : DensityList f)
    (b : 0 < B) (q : WhipcordMax f B) (M N : ℕ) :
    |whipcordRow M N z| ≤ B^2 * |targetBalance f z| +
      18*B * ((1/(z:ℝ)) * f z) + 81 * (1/(z:ℝ))^2 := by
  let S := parents (2*z) z
  let ε := 1/(z:ℝ)
  let W := fun u => B*f u + 4*ε
  have e : 0 ≤ ε := by unfold ε; positivity
  have g : (∑ u ∈ S, f u) = f z := whipcord_equal p v
  have d : 0 ≤ whipcordRow M N z :=
    whipcord_positive (fun _ _ => pinwale_nn ..) (fun _ _ => pinwale_nn ..)
      (whipcord_lower v M) (whipcord_lower v N)
  have a : ∑ u ∈ S, W u ≤ B*f z + 8*ε := by
    unfold W
    rw [sum_add_distrib,← mul_sum,g]
    apply add_le_add_right
    exact (whipcord_two (f:=fun _ => 4*ε) (whipcord_card z)
      (by positivity) (fun _ _ => le_rfl)).trans_eq (by ring)
  have h : B^2 * (∑ u ∈ S, f u^2) ≤ ∑ u ∈ S, W u^2 := by
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg b.le (visit_nonneg p u))
      (le_add_of_nonneg_right (by positivity : 0 ≤ 4*ε)) _
  have s : 0 ≤ ∑ u ∈ S, W u :=
    sum_nonneg fun u _ => add_nonneg (mul_nonneg b.le (visit_nonneg p u)) (by positivity)
  have k := pow_le_pow_left₀ (add_nonneg e s) (add_le_add_right a ε) 2
  have r := whipcord_mixed (w:=W) (fun _ _ => pinwale_nn ..) (fun _ _ => pinwale_nn ..)
    (fun _ t => whipcord_parent l q t M) (fun _ t => whipcord_parent l q t N)
    (pinwale_nn _ _) (pinwale_nn _ _) e (whipcord_upper l M) (whipcord_upper l N)
  have o := mul_le_mul_of_nonneg_left (le_abs_self (targetBalance f z)) (sq_nonneg B)
  rw [abs_of_nonneg d]
  refine r.trans ?_
  refine le_trans (sub_le_sub k h) ?_
  change (ε+(B*f z+8*ε))^2 - B^2 * ∑ u ∈ S, f u^2 ≤
    B^2 * |targetBalance f z| + 18*B * (ε*f z) + 81*ε^2
  change B^2 * (f z^2 - ∑ u ∈ S, f u^2) ≤ B^2 * |targetBalance f z| at o
  linarith only [o]

end CollatzConjecture.Ceiling.LocalRectangleBalance

namespace CollatzConjecture.Ceiling.LocalRectangleBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork FourthLevelFlux InwardBalance InverseSquareAgreement LocalBalanceSupport IncomparableVisitProduct
open CommonOrbitPower (parent_mem)
open RayAccounting (total total_norm visit_along visit_nonneg visit_twice double_off visit_exclusive)
open Frontier hiding flag path_limit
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


/-- Local comparison for the signed parent balance. Both sample sizes
are universally quantified after the choice of constant and shift. -/
theorem whipcord_transfer :
    ∃ D : ℝ, 0 < D ∧ ∀ f, DensityList f → ∀ ⦃z : ℕ⦄, 0 < z → ∀ M N,
      |whipcordRow M N z| ≤ D * |targetBalance f (whipcordShift z)| := by
  obtain ⟨B,b,i⟩ := pinwale_envelope
  obtain ⟨C,c,h⟩ := denim_floor
  let A := 21*C*16
  have a : 0 < A := by unfold A; positivity
  refine ⟨2*B^2 + 18*B*A + 81*A^2,by positivity,?_⟩
  intro f p z l M N
  have q : WhipcordMax f B := fun _ h => i f p h
  let U := |targetBalance f (whipcordShift z)|
  have r : 0 ≤ U := abs_nonneg _
  have g : (1/(z:ℝ))^2 ≤ A^2 * U := whipcord_atom h c p l
  have v : B^2 * |targetBalance f z| ≤ B^2 * U :=
    mul_le_mul_of_nonneg_left (whipcord_map p z) (sq_nonneg _)
  have e : 0 ≤ B^2 * U := by positivity
  have w : 0 ≤ B*A*U := by positivity
  have j : 0 ≤ A^2*U := by positivity
  change _ ≤ (2*B^2 + 18*B*A + 81*A^2)*U
  by_cases t : 3 ∣ z
  · refine (whipcord_nonunit l t M N).trans ?_
    linarith only [e,w,j,g]
  by_cases o : Cyclic z
  · refine (whipcord_cycle l o p b q M N).trans ?_
    linarith only [v,w,j,g]
  refine (whipcord_transient l o p b q M N).trans ?_
  have k : B * (1/(z:ℝ)*f z) ≤ B*(A*U) :=
    mul_le_mul_of_nonneg_left (whipcord_charge h c p l t o) b.le
  linarith only [e,v,g,k]

theorem whipcord_limit (p : DensityList f) (z : ℕ) :
    Tendsto (fun n => |whipcordRow n n z|) atTop (𝓝 |targetBalance f z|) := by
  have t := ((p z).mul (p z)).sub (tendsto_finsetSum (parents (2*z) z)
    (fun u _ => (p u).mul (p u)))
  simpa only [whipcordRow,targetBalance,densitiesAt,sq] using t.abs

/-- Take the two side lengths separately on each site. -/
noncomputable def whipcordPeak (z : ℕ) : ℝ :=
  ⨆ r : ℕ × ℕ, |whipcordRow r.1 r.2 z|

lemma whipcord_peak {z : ℕ} (p : DensityList f) (l : 0 < z) (M N : ℕ) :
    |whipcordRow M N z| ≤ whipcordPeak z := by
  obtain ⟨D,_,g⟩ := whipcord_transfer
  have b : BddAbove (Set.range (fun r : ℕ × ℕ => |whipcordRow r.1 r.2 z|)) :=
    ⟨D * |targetBalance f (whipcordShift z)|,by
      rintro _ ⟨⟨m,n⟩,rfl⟩
      exact g f p l m n⟩
  exact le_ciSup b (M,N)

theorem whipcord_sandwich :
    ∃ D : ℝ, 0 < D ∧ ∀ f, DensityList f → ∀ ⦃z : ℕ⦄, 0 < z →
      |targetBalance f z| ≤ whipcordPeak z ∧
      whipcordPeak z ≤ D * |targetBalance f (whipcordShift z)| := by
  obtain ⟨D,d,g⟩ := whipcord_transfer
  refine ⟨D,d,fun f p z l => ⟨?_,?_⟩⟩
  · exact le_of_tendsto' (whipcord_limit p z) fun n => whipcord_peak p l n n
  exact ciSup_le fun r => g f p l r.1 r.2

end CollatzConjecture.Ceiling.LocalRectangleBalance
