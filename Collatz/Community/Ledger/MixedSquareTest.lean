import Collatz.Community.Ledger.SquaredDiscount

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
# A mixed starting weight for the square-loss test

Part 1 of n-35e70b9ea3. The starting weight on 1 <= x <= 2^L
is 1/2^L + 1/x^2. Use a=2^j, L=1200*a, b=ceil(L/j), k=50*b*j
with j positive. Multiply weight by 1 - 2*f(y)/b on departure
from y, where f(y)=1/(3*y+1)^2 on odd y and zero on even y.

* pongee_absolute. The old-start opening at k is at most
  600*rho^h + 5*2^h*(121/96)^j*Y(k) for every h <= L.
* pongee_test. A bound on a*Y(k) at arbitrarily late j gives
  NoNontrivialCycle and NoDivergentOrbit.
* pongee_compare, pongee_average. The log of Y(k) differs
  from -100*j times the average weighted f by at most 2.
* pongee_mean_iff. The eventual lower bound log(2)/100 - O(1/j)
  on the mean is equivalent to an eventual bound on a*Y(k).

The bound remains open. The comparison to the reciprocal rate
uses additional results.
-/

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

/-- Population plus a charge on individual inputs. -/
noncomputable def pongeeStart (L x : ℕ) : ℝ := 1/(2:ℝ)^L+1/(x:ℝ)^2

noncomputable def pongeeY (L b t : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 (2^L), pongeeStart L x * organdyW b t x

noncomputable def pongeeE (L b t : ℕ) : ℝ :=
  (∑ x ∈ Icc 1 (2^L), pongeeStart L x * organdyW b t x * organdyLoss (T^[t] x)) /
    pongeeY L b t

lemma pongee_pos (L x : ℕ) : 0 < pongeeStart L x := by unfold pongeeStart; positivity

lemma pongee_total_pos (p : 2 ≤ b) (L t : ℕ) : 0 < pongeeY L b t :=
  sum_pos (fun _ _ => mul_pos (pongee_pos ..) (organdy_pos p _ _))
    ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow L 2 (by decide)⟩⟩

lemma pongee_one (L : ℕ) :
    (∑ _x ∈ Icc 1 (2^L:ℕ), (1:ℝ)/2^L) = 1 := by
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_one_div,div_self (by positivity)]

lemma pongee_init (L b : ℕ) :
    pongeeY L b 0 = 1 + ∑ x ∈ Icc 1 (2^L:ℕ), 1/(x:ℝ)^2 := by
  simp only [pongeeY,pongeeStart,organdyW,range_zero,prod_empty,mul_one,
    sum_add_distrib,pongee_one]

lemma pongee_baseline (L b : ℕ) : 1 ≤ pongeeY L b 0 := by
  rw [pongee_init]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

lemma pongee_point (e : 1 ≤ x) :
    1/(x:ℝ)^2 ≤ -(2/((x+1:ℕ):ℝ)) - -(2/(x:ℝ)) := by
  have g : (1:ℝ) ≤ x := by exact_mod_cast e
  have h : 0 < (x:ℝ) := by linarith
  push_cast
  field_simp
  linarith

lemma pongee_tail (p : 1 ≤ M) (u : M ≤ N) :
    ∑ x ∈ Icc M N, 1/(x:ℝ)^2 ≤ 2/(M:ℝ) := by
  refine (sum_le_sum (fun x v => pongee_point (p.trans (mem_Icc.mp v).1))).trans ?_
  rw [sum_Icc_sub u (fun x => -(2/(x:ℝ)))]
  linarith only [show 0 ≤ 2/((N+1:ℕ):ℝ) by positivity]

lemma pongee_cap (u : S ⊆ Icc 1 N) (v : 0 ≤ C) (h : ∀ x ∈ S, 1/(x:ℝ) ≤ C) :
    (∑ x ∈ S, 1/(x:ℝ)^2) ≤ 2*C := by
  rcases S.eq_empty_or_nonempty with r|r
  · rw [r,sum_empty]
    positivity
  have w := S.min'_mem r
  have l := mem_Icc.mp (u w)
  have f : S ⊆ Icc (S.min' r) N := fun x a =>
    mem_Icc.mpr ⟨S.min'_le x a,(mem_Icc.mp (u a)).2⟩
  apply (sum_le_sum_of_subset_of_nonneg f (fun _ _ _ => by positivity)).trans
  apply (pongee_tail l.1 l.2).trans
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (h _ w) (by norm_num)

lemma pongee_initial (L b : ℕ) : pongeeY L b 0 ≤ 3 := by
  rw [pongee_init]
  have z := pongee_tail le_rfl (Nat.one_le_pow L 2 (by decide))
  rw [Nat.cast_one,div_one] at z
  linarith only [z]

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

/-- Least b with b*j >= 1200*2^j, for j positive. -/
def pongeeB (j : ℕ) := (1200*2^j+j-1)/j
def pongeeK (j : ℕ) := 50*pongeeB j*j
noncomputable def pongeeMass (j : ℕ) := pongeeY (1200*2^j) (pongeeB j) (pongeeK j)

lemma pongee_clock (u : 1 ≤ j) :
    1200*2^j ≤ pongeeB j*j ∧ pongeeB j*j ≤ 1201*2^j := by
  have v : j < 2^j := Nat.lt_two_pow_self
  have w : 0 < 2^j := Nat.zero_lt_of_lt v
  have p := (Nat.div_lt_iff_lt_mul u).mp
    (Nat.lt_succ_self ((1200*2^j+j-1)/j))
  rw [Nat.succ_mul ((1200*2^j+j-1)/j) j] at p
  have q := Nat.div_mul_le_self (1200*2^j+j-1) j
  unfold pongeeB
  omega

lemma pongee_b (u : 1 ≤ j) : 2 ≤ pongeeB j := by
  have f := (pongee_clock u).1
  have v : j < 2^j := Nat.lt_two_pow_self
  by_contra! h
  have w := Nat.mul_le_mul_right j h.le
  omega

lemma pongee_k (u : 1 ≤ j) :
    60000*2^j ≤ pongeeK j ∧ pongeeK j+40 ≤ 61000*2^j := by
  obtain ⟨p,q⟩ := pongee_clock u
  have v : j < 2^j := Nat.lt_two_pow_self
  rw [pongeeK,mul_assoc]
  omega

def PongeeCofinal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ j ≥ K, (2:ℝ)^j * pongeeMass j ≤ C

def PongeeRate : Prop :=
  ∃ (L : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ L, (2:ℝ)^j * pongeeMass j ≤ C

lemma pongee_cofinal (h : PongeeRate) : PongeeCofinal := by
  obtain ⟨L,C,p,g⟩ := h
  exact ⟨C,p,fun K => ⟨K+L,by omega,g _ (by omega)⟩⟩

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

lemma pongee_sub (p : 2 ≤ b) (h : H ≤ L) (t : ℕ) :
    organdyH H b t ≤ 2^H * pongeeY L b t := by
  rw [organdyH,pongeeY,mul_sum]
  have hs : Icc 1 (2^H:ℕ) ⊆ Icc 1 (2^L) := Icc_subset_Icc le_rfl
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ =>
    mul_nonneg (by positivity) (mul_nonneg (pongee_pos ..).le (organdy_pos p _ _).le)))
  apply sum_le_sum
  intro x v
  obtain ⟨l,r⟩ := mem_Icc.mp v
  have a : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x from l)
  have z : 1/(x:ℝ) ≤ 2^H*pongeeStart L x := by
    refine le_trans (b:=(2:ℝ)^H*(1/(x:ℝ)^2)) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    rw [mul_one_div]
    field_simp
    exact_mod_cast r
  rw [div_eq_mul_one_div,mul_comm (organdyW b t x),← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (organdy_pos p _ _).le

theorem pongee_absolute (u : 1 ≤ j) (h : H ≤ 1200*2^j) :
    dimityA (pongeeK j) (pongeeK j) ≤ 600*cassiaRatio^H +
      5*2^H*(121/96:ℝ)^j*pongeeMass j := by
  have v := pongee_b u
  apply (organdy_absolute v u (h.trans (pongee_clock u).1)).trans
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (pongee_sub v h (pongeeK j))
    (by positivity : 0 ≤ 5*(121/96:ℝ)^j)).trans
  unfold pongeeMass
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

lemma pongee_scaled (u : 1 ≤ j) (h : H ≤ 1200*2^j)
    (v : (2:ℝ)^j * pongeeMass j ≤ C) :
    dimityA (pongeeK j) (pongeeK j) ≤ 600*cassiaRatio^H +
      5*2^H*C*(121/192:ℝ)^j := by
  apply (pongee_absolute u h).trans
  apply add_le_add_right
  have g : pongeeMass j ≤ C/2^j := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  apply (mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ 5*2^H*(121/96:ℝ)^j)).trans
  rw [show (121/192:ℝ) = (121/96)/2 by norm_num,div_pow (121/96:ℝ) 2 j]
  exact le_of_eq (by ring)

theorem pongee_test (h : PongeeCofinal) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨C,_,w⟩ := h
  apply dimity_absolute
  intro ε e K
  have z : 0 < ε/2 := by linarith
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one cassia_pos.le
    (cassia_le.trans_lt (by norm_num : (96593:ℝ)/100000 < 1))
  have g : Tendsto (fun n : ℕ => 600*cassiaRatio^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using v.const_mul 600
  obtain ⟨H,d⟩ := (g.eventually (gt_mem_nhds z)).exists
  have a : 600*cassiaRatio^H < ε/2 := d
  have f : Tendsto (fun j : ℕ => 5*2^H*C*(121/192:ℝ)^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 121/192) (by norm_num)).const_mul (5*2^H*C)
  obtain ⟨M,r⟩ := eventually_atTop.1 (f.eventually (gt_mem_nhds z))
  obtain ⟨j,l,c⟩ := w (K+H+M+1)
  have p : 1 ≤ j := by omega
  have q : j < 2^j := Nat.lt_two_pow_self
  have u := (pongee_k p).1
  have b : 5*2^H*C*(121/192:ℝ)^j < ε/2 := r j (by omega)
  exact ⟨pongeeK j,by omega,(pongee_scaled p (by omega : H ≤ 1200*2^j)
    c).trans (by linarith only [a,b])⟩

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

lemma pongee_range (p : 2 ≤ b) (L t : ℕ) :
    0 ≤ pongeeE L b t ∧ pongeeE L b t ≤ 1/16 := by
  have v := organdy_pos p
  refine ⟨div_nonneg (sum_nonneg fun x _ => mul_nonneg
      (mul_nonneg (pongee_pos ..).le (v _ _).le) (organdy_loss_nonneg _))
      (pongee_total_pos p _ _).le,?_⟩
  rw [pongeeE,div_le_iff₀ (pongee_total_pos p L t),mul_comm,pongeeY,sum_mul]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (organdy_loss_small _)
    (mul_nonneg (pongee_pos ..).le (v _ _).le)

theorem pongee_ratio (p : 2 ≤ b) (L t : ℕ) :
    pongeeY L b (t+1) / pongeeY L b t = 1 - 2*pongeeE L b t/(b:ℝ) := by
  have h : pongeeY L b (t+1) = pongeeY L b t - 2*
      (∑ x ∈ Icc 1 (2^L), pongeeStart L x * organdyW b t x * organdyLoss (T^[t] x)) /
        (b:ℝ) := by
    unfold pongeeY
    rw [mul_sum,sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [organdy_succ,organdyFactor]
    ring
  rw [h,sub_div,div_self (pongee_total_pos p L t).ne',pongeeE]
  ring

lemma pongee_log {z : ℝ} (v : z ≤ 1/2) :
    -(z+2*z^2) ≤ Real.log (1-z) ∧ Real.log (1-z) ≤ -z := by
  have p : 0 < 1-z := by linarith
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  have d : (1-z)⁻¹ ≤ z+2*z^2+1 := by
    rw [← one_div,div_le_iff₀ p]
    nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg z)]
  constructor
  · linarith only [l,d]
  · linarith only [Real.log_le_sub_one_of_pos p]

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

noncomputable def pongeeDiff (L b t : ℕ) :=
  Real.log (pongeeY L b (t+1)) - Real.log (pongeeY L b t) + 2/(b:ℝ)*pongeeE L b t

lemma pongee_diff (p : 2 ≤ b) (L t : ℕ) :
    -(1/(32*(b:ℝ)^2)) ≤ pongeeDiff L b t ∧ pongeeDiff L b t ≤ 0 := by
  obtain ⟨r,s⟩ := pongee_range p L t
  have q : (2:ℝ) ≤ b := by exact_mod_cast p
  have v : 0 < (b:ℝ) := by linarith
  have a : 2*pongeeE L b t/(b:ℝ) ≤ 1/2 := by rw [div_le_iff₀ v]; linarith
  have d : 2*(2*pongeeE L b t/(b:ℝ))^2 ≤ 1/(32*(b:ℝ)^2) := by
    field_simp
    nlinarith
  unfold pongeeDiff
  rw [← Real.log_div (pongee_total_pos p _ _).ne' (pongee_total_pos p _ _).ne',
    pongee_ratio p,div_mul_eq_mul_div]
  obtain ⟨g,f⟩ := pongee_log a
  constructor <;> linarith only [g,f,d]

lemma pongee_log_bounds (p : 2 ≤ b) (L k : ℕ) :
    -((k:ℝ)*(1/(32*(b:ℝ)^2))) ≤
      Real.log (pongeeY L b k) + 2/(b:ℝ)*(∑ t ∈ range k, pongeeE L b t) ∧
    Real.log (pongeeY L b k) + 2/(b:ℝ)*(∑ t ∈ range k, pongeeE L b t) ≤ 2 := by
  have h := sum_le_sum (s:=range k) fun t _ => (pongee_diff p L t).1
  have g := sum_nonpos (s:=range k) fun t _ => (pongee_diff p L t).2
  unfold pongeeDiff at h g
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,
    sum_range_sub (fun t => Real.log (pongeeY L b t)),← mul_sum] at h
  rw [sum_add_distrib,sum_range_sub (fun t => Real.log (pongeeY L b t)),← mul_sum] at g
  constructor
  · linarith only [h,Real.log_nonneg (pongee_baseline L b)]
  · linarith only [g,Real.log_le_sub_one_of_pos (pongee_total_pos p L 0),pongee_initial L b]

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

lemma pongee_square (j : ℕ) : j*j ≤ 1200*2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases v : 3 ≤ j
    · have h : (j+1)*(j+1) ≤ 2*(j*j) := by nlinarith
      rw [pow_succ]
      omega
    · interval_cases j <;> norm_num

lemma pongee_error (u : 1 ≤ j) :
    (pongeeK j:ℝ)*(1/(32*(pongeeB j:ℝ)^2)) ≤ 2 := by
  have h : j ≤ pongeeB j :=
    le_of_mul_le_mul_right ((pongee_square j).trans (pongee_clock u).1) u
  have z : (j:ℝ) ≤ pongeeB j := by exact_mod_cast h
  have d : 0 < (pongeeB j:ℝ) := by exact_mod_cast (show 0 < pongeeB j by omega)
  rw [pongeeK]
  push_cast
  field_simp
  linarith

noncomputable def pongeeSignal (j : ℕ) :=
  2/(pongeeB j:ℝ)*(∑ t ∈ range (pongeeK j), pongeeE (1200*2^j) (pongeeB j) t)

/-- Equivalent to mean loss at least log(2)/100 - O(1/j). -/
def PongeeMean : Prop :=
  ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ M, (j:ℝ)*Real.log 2 ≤ pongeeSignal j + C

theorem pongee_compare (u : 1 ≤ j) :
    |Real.log (pongeeMass j) + pongeeSignal j| ≤ 2 := by
  have h := pongee_log_bounds (pongee_b u) (1200*2^j) (pongeeK j)
  exact abs_le.mpr ⟨(neg_le_neg (pongee_error u)).trans h.1,h.2⟩

lemma pongee_scaled_log (u : 1 ≤ j) :
    Real.log (2^j*pongeeMass j) = (j:ℝ)*Real.log 2 + Real.log (pongeeMass j) := by
  have z : 0 < pongeeMass j := pongee_total_pos (pongee_b u) _ _
  rw [Real.log_mul (by positivity) z.ne',Real.log_pow]

end CollatzConjecture.Ceiling.MixedSquareTest

namespace CollatzConjecture.Ceiling.MixedSquareTest
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount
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

theorem pongee_mean_iff : PongeeMean ↔ PongeeRate := by
  constructor
  · rintro ⟨M,C,_,h⟩
    refine ⟨M+1,Real.exp (C+2),Real.exp_pos _,fun j v => ?_⟩
    have u : 1 ≤ j := by omega
    have z : 0 < pongeeMass j := pongee_total_pos (pongee_b u) _ _
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [pongee_scaled_log u,Real.log_exp]
    linarith only [h j (by omega),(abs_le.mp (pongee_compare u)).2]
  · rintro ⟨M,C,c,h⟩
    refine ⟨M+1,C+2,by positivity,fun j v => ?_⟩
    have u : 1 ≤ j := by omega
    have z : 0 < pongeeMass j := pongee_total_pos (pongee_b u) _ _
    have a := Real.log_le_log (by positivity) (h j (by omega))
    rw [pongee_scaled_log u] at a
    linarith only [a,(abs_le.mp (pongee_compare u)).1,Real.log_le_sub_one_of_pos c]

theorem pongee_mean_test (h : PongeeMean) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  pongee_test (pongee_cofinal (pongee_mean_iff.mp h))

theorem pongee_average (u : 1 ≤ j) :
    pongeeSignal j = 100*(j:ℝ)*
      ((∑ t ∈ range (pongeeK j), pongeeE (1200*2^j) (pongeeB j) t)/(pongeeK j:ℝ)) := by
  have v := pongee_b u
  have e : 0 < (j:ℝ) := by exact_mod_cast u
  have g : 0 < (pongeeB j:ℝ) := by exact_mod_cast (show 0 < pongeeB j by omega)
  rw [pongeeSignal,pongeeK]
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.MixedSquareTest
