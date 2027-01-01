import Collatz.Community.Ledger.SquareRootClock
import Collatz.Community.Ledger.LocalVisitTests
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
# A sparse list of all potentially frequent odd targets

Second part of n-16ba4bef50. For k shortcut steps put N = 2^k.
Use the unrestricted shortcut image D of the whole interval [1,N].

* flannel_card and flannel_sparse. Its cardinal d satisfies
  d^3 <= 16 (1 + sqrt 3)^(2k) and d/N tends to zero.
  This uses the community affine bound and the complete dyadic moment.
* flannel_unit. Every label in D is a unit modulo 3.
* flannel_size. For k = 2r the first k inverse levels together have
  at most 3 (3^r - 1) / 2 points. The even child of a split
  cannot split at the very next level.
* flannel_walk and flannel_early. Odd targets are visible under
  shortcutting. For an omitted one every ordinary path in the box
  that visits it must do so in fewer than k shortcut steps.
* flannel_discard. At H=N=4^r the ordinary visit count for any
  omitted odd target is at most 3 (3^r - 1) / 2.

This treats every omitted label uniformly. The visit counts on
the selected list may be large.
-/

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

/-- Unrestricted shortcut image of the complete period, starting at 1. -/
noncomputable def flannelImage (k : ℕ) :=
  (Icc 1 (2^k)).image (T^[k])

lemma flannel_pos (t : y ∈ flannelImage k) : 0 < y := by
  obtain ⟨x,p,rfl⟩ := mem_image.mp t
  exact shortcutIterate_pos (mem_Icc.mp p).1 _

lemma flannel_period (a : ℝ) (k : ℕ) :
    (∑ x ∈ Icc 1 (2^k), a ^ shortcutOddCount k x) = (1+a)^k := by
  have e : Icc 1 (2^k) = Ico 1 ((2:ℕ)^k+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  have m := sum_shortcutOddCount_pow_dyadic a k 1
  have t := shortcutOddCount_add_pow k 0 1
  simp only [mul_one,one_smul] at m
  simp only [mul_one,zero_add] at t
  rw [e,sum_Ico_eq_sub _ (Nat.le_add_left 1 (2^k)),sum_range_succ,m,t,sum_range_one,add_sub_cancel_right]

lemma flannel_height (k : ℕ) (h : x ≤ 2^k) :
    T^[k] x ≤ 2 * 3^shortcutOddCount k x := by
  have a := (shortcut_affine_bounds x k).2
  rw [odds_count] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
  calc
    _ ≤ _ := a
    _ ≤ 3^shortcutOddCount k x * (2^k+2^k) := by gcongr
    _ = _ := by ring

lemma flannel_sqrt (k : ℕ) (h : x ≤ 2^k) :
    Real.sqrt (T^[k] x) ≤ Real.sqrt 2 * Real.sqrt 3 ^ shortcutOddCount k x := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← pow_mul,pow_mul' (Real.sqrt 3),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact_mod_cast flannel_height k h

theorem flannel_moment (k : ℕ) :
    (∑ y ∈ flannelImage k, Real.sqrt y) ≤ Real.sqrt 2 * (1 + Real.sqrt 3) ^ k := by
  unfold flannelImage
  refine (sum_image_le_of_nonneg fun _ _ => Real.sqrt_nonneg _).trans ?_
  rw [← flannel_period (Real.sqrt 3) k,mul_sum]
  exact sum_le_sum fun x h => flannel_sqrt k (mem_Icc.mp h).2

end CollatzConjecture.Ceiling.ShortcutImageBound

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

lemma flannel_floor (p : ∀ y ∈ S, 0 < y) :
    (S.card:ℝ)/2 * Real.sqrt ((S.card:ℝ)/2) ≤ ∑ y ∈ S, Real.sqrt y := by
  let A := S.filter fun y => y ≤ S.card/2
  have a : A ⊆ S := filter_subset .. 
  have b : A ⊆ Icc 1 (S.card/2) := by
    intro y t
    obtain ⟨v,w⟩ := mem_filter.mp t
    exact mem_Icc.mpr ⟨p _ v,w⟩
  have c := card_le_card b
  rw [Nat.card_Icc] at c
  have u : (S.card:ℝ) ≤ 2*((S \ A).card:ℝ) := by
    exact_mod_cast (show S.card ≤ 2*(S \ A).card by rw [card_sdiff_of_subset a]; omega)
  calc
    _ ≤ ((S \ A).card:ℝ) * Real.sqrt ((S.card:ℝ)/2) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ = ∑ _y ∈ S \ A, Real.sqrt ((S.card:ℝ)/2) := by simp
    _ ≤ ∑ y ∈ S \ A, Real.sqrt y := by
      refine sum_le_sum fun y t => ?_
      obtain ⟨w,q⟩ := Finset.mem_sdiff.mp t
      have g : S.card ≤ 2*y := by
        have h : ¬ y ≤ S.card/2 := fun l => q (mem_filter.mpr ⟨w,l⟩)
        omega
      exact Real.sqrt_le_sqrt (by linarith [show (S.card:ℝ) ≤ 2*y by exact_mod_cast g])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Real.sqrt_nonneg _

/-- Only a vanishing fraction of the period can occur as distinct outputs. -/
theorem flannel_card (k : ℕ) :
    ((flannelImage k).card:ℝ)^3 ≤ 16 * (1+Real.sqrt 3)^(2*k) := by
  have a := (flannel_floor (S:=flannelImage k) (fun _ => flannel_pos)).trans (flannel_moment k)
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← pow_mul,mul_comm k 2] at b
  linarith only [b]

end CollatzConjecture.Ceiling.ShortcutImageBound

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

theorem flannel_sparse :
    Tendsto (fun k : ℕ => ((flannelImage k).card:ℝ) / 2^k) atTop (𝓝 0) := by
  let a := (1+Real.sqrt 3)^2 / 8
  have t : a < 1 := by
    have d : Real.sqrt 3 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    unfold a
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold a; positivity) t).const_mul 16
  rw [mul_zero] at l
  refine tendsto_order.mpr ⟨fun ε b => Eventually.of_forall fun _ => b.trans_le (by positivity),?_⟩
  intro ε b
  filter_upwards [l.eventually (gt_mem_nhds (pow_pos b 3))] with k h
  apply (pow_lt_pow_iff_left₀ (by positivity) b.le (by decide : 3 ≠ 0)).mp
  refine lt_of_le_of_lt ?_ h
  dsimp [a]
  rw [div_pow,← pow_mul,mul_comm k 3,pow_mul,div_pow,← mul_div_assoc,← pow_mul (1+Real.sqrt 3)]
  norm_num
  exact div_le_div_of_nonneg_right (flannel_card k) (show (0:ℝ) ≤ 8^k by positivity)

end CollatzConjecture.Ceiling.ShortcutImageBound

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

/-- Cover all one-step preimages. -/
def flannelBack (y : ℕ) : Finset ℕ :=
  if y % 3 = 2 then {2*y,(2*y-1)/3} else {2*y}

lemma flannel_back (t : T x = y) : x ∈ flannelBack y := by
  simp only [T,Nat.even_iff] at t
  unfold flannelBack
  split at t <;> split <;> simp only [mem_insert,mem_singleton] <;> omega

lemma flannel_two (y : ℕ) : (flannelBack y).card ≤ 2 := by
  unfold flannelBack
  split
  · exact (card_insert_le ..).trans (by simp)
  simp

def flannelPair (y : ℕ) := (flannelBack y).biUnion flannelBack

lemma flannel_pair (t : T^[2] x = y) : x ∈ flannelPair y :=
  mem_biUnion.mpr ⟨T x,flannel_back t,flannel_back rfl⟩

lemma flannel_three (y : ℕ) : (flannelPair y).card ≤ 3 := by
  unfold flannelPair
  refine card_biUnion_le.trans ?_
  by_cases a : y % 3 = 2
  · have b : flannelBack (2*y) = {2*(2*y)} := ite_eq_right (by omega)
    rw [show flannelBack y = {2*y,(2*y-1)/3} from ite_eq_left a,
      sum_pair (show 2*y ≠ (2*y-1)/3 by omega),b,card_singleton]
    have := flannel_two ((2*y-1)/3)
    omega
  rw [show flannelBack y = {2*y} from ite_eq_right a,sum_singleton]
  exact (flannel_two _).trans (by decide)

end CollatzConjecture.Ceiling.ShortcutImageBound

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

/-- Cover all starting values at distance strictly below 2r. -/
def flannelBefore : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | r+1,y => insert y (flannelBack y ∪ (flannelPair y).biUnion (flannelBefore r))

lemma flannel_before (a : k < 2*r) (h : T^[k] x = y) : x ∈ flannelBefore r y := by
  induction r generalizing k y with
  | zero => omega
  | succ r ih =>
    rw [flannelBefore,mem_insert,mem_union]
    match k with
    | 0 => exact Or.inl h
    | 1 => exact Or.inr (Or.inl (flannel_back h))
    | k+2 =>
      rw [add_comm,Function.iterate_add_apply] at h
      exact Or.inr (Or.inr (mem_biUnion.mpr
        ⟨_,flannel_pair h,ih (k:=k) (by omega) rfl⟩))

lemma flannel_size (r y : ℕ) :
    2*(flannelBefore r y).card + 3 ≤ 3*3^r := by
  induction r generalizing y with
  | zero => simp [flannelBefore]
  | succ r ih =>
    let S := (flannelPair y).biUnion (flannelBefore r)
    have a : 2*S.card ≤ 3*(3*3^r-3) := by
      calc
        _ ≤ 2*∑ z ∈ flannelPair y, (flannelBefore r z).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ ∑ _z ∈ flannelPair y, (3*3^r-3) := by
          rw [mul_sum]
          exact sum_le_sum fun z _ => by have := ih z;omega
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (flannel_three y)
    have b := card_insert_le y (flannelBack y ∪ S)
    have c := card_union_le (flannelBack y) S
    have d := flannel_two y
    rw [flannelBefore,pow_succ]
    have e : 0 < 3^r := pow_pos (by decide : (0:ℕ) < 3) _
    change 2*(insert y (flannelBack y ∪ S)).card + 3 ≤ _
    omega

end CollatzConjecture.Ceiling.ShortcutImageBound

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

lemma flannel_jump (p : 0 < k) (o : Odd y) (t : collatzStep^[k] x = y) :
    ∃ i, 0 < i ∧ i ≤ k ∧ collatzStep^[i] x = T x := by
  by_cases a : Even x
  · exact ⟨1,by decide,p,by simp [collatzStep,T,a]⟩
  have b : Even (collatzStep x) := by
    simp only [collatzStep,Nat.even_iff] at a ⊢
    rw [ite_eq_right a]
    omega
  have u : k ≠ 1 := by
    intro e
    rw [e,Function.iterate_one] at t
    rw [t] at b
    exact (Nat.not_even_iff_odd.mpr o) b
  refine ⟨2,by decide,by omega,?_⟩
  change collatzStep (collatzStep x) = T x
  rw [collatzStep,ite_eq_left b,collatzStep,ite_eq_right a,T,ite_eq_right a]

lemma flannel_walk (o : Odd y) (t : collatzStep^[k] x = y)
    (b : ∀ i ≤ k, collatzStep^[i] x ≤ H) :
    ∃ j, T^[j] x = y ∧ ∀ i ≤ j, T^[i] x ≤ H := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases g : k = 0
    · subst k
      exact ⟨0,t,fun i l => by rw [show i=0 by omega];exact b 0 le_rfl⟩
    obtain ⟨u,h,v,d⟩ := flannel_jump (Nat.pos_of_ne_zero g) o t
    have e : collatzStep^[k-u] (T x) = y := by
      rw [← d,← Function.iterate_add_apply,Nat.sub_add_cancel v,t]
    have a : ∀ i ≤ k-u, collatzStep^[i] (T x) ≤ H := by
      intro i l
      rw [← d,← Function.iterate_add_apply]
      exact b _ (by omega)
    obtain ⟨j,s,r⟩ := ih (k-u) (by omega) e a
    refine ⟨j+1,by rw [Function.iterate_succ_apply,s],?_⟩
    rintro (_|i) l
    · exact b 0 (Nat.zero_le _)
    rw [Function.iterate_succ_apply]
    exact r _ (by omega)

lemma flannel_early (o : Odd y) (g : y ∉ flannelImage (2*r)) (l : 0 < x)
    (t : Inside (2^(2*r)) x y) : x ∈ flannelBefore r y := by
  obtain ⟨k,w,b⟩ := t
  obtain ⟨j,s,a⟩ := flannel_walk o w b
  apply flannel_before _ s
  by_contra! h
  refine g (mem_image.mpr ⟨T^[j-2*r] x,mem_Icc.mpr
    ⟨shortcutIterate_pos l _,a _ (by omega)⟩,?_⟩)
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le h,s]

end CollatzConjecture.Ceiling.ShortcutImageBound

namespace CollatzConjecture.Ceiling.ShortcutImageBound
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier SquareRootClock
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

lemma flannel_three_back (t : T^[k] x % 3 = 0) : x = 2^k * T^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply] at t ⊢
    have d := ih t
    have a : T x % 3 = 0 := by rw [d,Nat.mul_mod,t];simp
    have b : x = 2*T x := by
      simp only [T,Nat.even_iff] at a ⊢
      split at a <;> split <;> omega
    exact b.trans ((congrArg (fun u => 2*u) d).trans (by rw [pow_succ];ring))

theorem flannel_unit (t : x ∈ flannelImage k) : x % 3 ≠ 0 := by
  obtain ⟨z,m,rfl⟩ := mem_image.mp t
  intro b
  have a : 2^k * T^[k] z ≤ 2^k * 1 := by rw [← flannel_three_back b,mul_one];exact (mem_Icc.mp m).2
  have d := Nat.le_of_mul_le_mul_left a (show 0 < 2^k by positivity)
  have f : 0 < T^[k] z := shortcutIterate_pos (mem_Icc.mp m).1 _
  omega

lemma flannel_visits (N H y : ℕ) :
    visits N H y = (((Icc 1 N).filter (fun x => y ∈ path H x)).card:ℝ) := by
  rw [visits,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : y ∈ path H x <;> simp [mark,flag,a]

/-- At every omitted odd target, twice the visit count plus three is
    at most three times three to the power r. -/
theorem flannel_discard (o : Odd y) (g : y ∉ flannelImage (2*r)) :
    2 * visits (2^(2*r)) (2^(2*r)) y + 3 ≤ 3 * (3:ℝ)^r := by
  have a : ((Icc 1 (2^(2*r))).filter (fun x => y ∈ path (2^(2*r)) x)) ⊆
      flannelBefore r y := by
    intro x h
    obtain ⟨l,t⟩ := mem_filter.mp h
    exact flannel_early o g (mem_Icc.mp l).1 (mem_path.mp t)
  rw [flannel_visits]
  exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card a)) 3).trans
    (flannel_size r y)

end CollatzConjecture.Ceiling.ShortcutImageBound
