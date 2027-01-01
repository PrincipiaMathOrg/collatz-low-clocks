import Collatz.Community.Ledger.MixedSquareRate
import Collatz.Community.Ledger.WeightedReciprocalRates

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
# One percent at a fixed deadline

For the fixed clock in n-46a6e13105. Given integers 2 <= r <= j,
let L = 1200*2^j, N = 2^L, b = ceil(L/r). Take precisely 50*L
shortcut steps from each x in [1,N], at initial mass 1/N+1/x^2.
At each odd departure y multiply by 1 - 2/(b*(3*y+1)^2).
The amount averaged before multiplication is 1/(3*y+1)^2 for
odd y and zero for even y.

* madras_upper. The final mass is O(D(2^j)+4^(-r)) with an
  absolute constant, D the tail of the positive stop measure.
* madras_charge and madras_test. The depth-zero opening at
  the slightly later date 50*b*r is controlled. An O(2^(-r))
  upper cofinally with r <= j implies both official steps.
* madras_one and madras_every. A mean of at least 1/100 for
  arbitrarily large r and some j >= r is equivalent to both
  steps. Conversely, if all starts arrive, then for every
  large r and all sufficiently large j depending on r the
  same mean inequality holds.

The deadline never depends on r. Neither the mean lower bound
nor a rate uniform in both indices is assumed established.
The exact iterated limit in the note is a separate paper argument.
-/

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

/-- The clock is independent of the intensity parameter r. -/
def madrasK (j : ℕ) := 60000*2^j
def madrasB (j r : ℕ) := (1200*2^j+r-1)/r

noncomputable def madrasMass (j r : ℕ) :=
  pongeeY (1200*2^j) (madrasB j r) (madrasK j)

lemma madras_clock (u : 1 ≤ r) (v : r ≤ j) :
    1200*2^j ≤ madrasB j r*r ∧ madrasB j r*r ≤ 1201*2^j := by
  have t : j < 2^j := Nat.lt_two_pow_self
  have p := (Nat.div_lt_iff_lt_mul u).mp
    (Nat.lt_succ_self ((1200*2^j+r-1)/r))
  rw [Nat.succ_mul ((1200*2^j+r-1)/r) r] at p
  have q := Nat.div_mul_le_self (1200*2^j+r-1) r
  unfold madrasB
  omega

lemma madras_b (u : 1 ≤ r) (v : r ≤ j) : 2 ≤ madrasB j r := by
  have f := (madras_clock u v).1
  have z : j < 2^j := Nat.lt_two_pow_self
  by_contra! h
  have e := Nat.mul_le_mul_right r h.le
  omega

lemma madras_limits (u : 2 ≤ r) (v : r ≤ j) :
    6121*2^j+1200*2^j+34 ≤ 18*madrasB j r*(r-1) ∧
    50*madrasB j r*(r-1) ≤ madrasK j ∧ madrasK j ≤ 50*madrasB j r*r := by
  have f := (madras_clock (by omega : 1 ≤ r) v).1
  have t' : madrasB j r*r < 1200*2^j+r := by
    have := Nat.div_mul_le_self (1200*2^j+r-1) r
    unfold madrasB
    omega
  have l : r ≤ madrasB j r :=
    le_of_mul_le_mul_right ((Nat.mul_le_mul v v).trans ((pongee_square j).trans f))
      (show 0 < r by omega)
  have m := Nat.mul_le_mul_left (madrasB j r) u
  have d : 0 < (2:ℕ)^j := by positivity
  rw [mul_assoc,mul_assoc 50,mul_assoc 50,madrasK,Nat.mul_sub_left_distrib,
    Nat.mul_one]
  omega

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

lemma madras_anti (p : 2 ≤ b) (L : ℕ) : Antitone (pongeeY L b) := by
  apply antitone_nat_of_succ_le
  intro t
  apply sum_le_sum
  intro x _
  rw [organdy_succ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (organdy_pos p _ _).le
    (organdy_factor_le _ _)) (pongee_pos ..).le

theorem madras_charge (u : 2 ≤ r) (v : r ≤ j) (a : H ≤ 1200*2^j) :
    dimityA (50*madrasB j r*r) (50*madrasB j r*r) ≤ 600*cassiaRatio^H +
      5*2^H*(121/96:ℝ)^r*madrasMass j r := by
  have t : 1 ≤ r := by omega
  have p := madras_b t v
  apply (organdy_absolute p t (a.trans (madras_clock t v).1)).trans
  apply add_le_add_right
  have y : organdyH H (madrasB j r) (50*madrasB j r*r) ≤ 2^H*madrasMass j r :=
    (pongee_sub p a _).trans (mul_le_mul_of_nonneg_left
      (madras_anti p _ (madras_limits u v).2.2) (by positivity))
  apply (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 5*(121/96:ℝ)^r)).trans
  exact le_of_eq (by ring)

lemma madras_scaled (u : 2 ≤ r) (v : r ≤ j) (a : H ≤ 1200*2^j)
    (l : (2:ℝ)^r * madrasMass j r ≤ C) :
    dimityA (50*madrasB j r*r) (50*madrasB j r*r) ≤ 600*cassiaRatio^H +
      5*2^H*C*(121/192:ℝ)^r := by
  apply (madras_charge u v a).trans
  apply add_le_add_right
  have g : madrasMass j r ≤ C/2^r := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  apply (mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ 5*2^H*(121/96:ℝ)^r)).trans
  rw [show (121/192:ℝ) = (121/96)/2 by norm_num,div_pow (121/96:ℝ) 2 r]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

/-- Both the precision and the sample size can be chosen cofinally.
The deadline is exactly 50 times the input bit exponent. -/
def MadrasCofinal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ r ≥ K, ∃ j ≥ r, (2:ℝ)^r * madrasMass j r ≤ C

def MadrasEventual : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ᶠ j : ℕ in atTop, (2:ℝ)^r * madrasMass j r ≤ 1

theorem madras_test (h : MadrasCofinal) : NoNontrivialCycle ∧ NoDivergentOrbit := by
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
  obtain ⟨M,cut⟩ := eventually_atTop.1 (f.eventually (gt_mem_nhds z))
  obtain ⟨r,l,j,q,c⟩ := w (K+H+M+2)
  have p : 2 ≤ r := by omega
  have t : j < 2^j := Nat.lt_two_pow_self
  have u := (madras_clock (by omega : 1 ≤ r) q).1
  have b : 5*2^H*C*(121/192:ℝ)^r < ε/2 := cut r (by omega)
  exact ⟨50*madrasB j r*r,by rw [mul_assoc];omega,
    (madras_scaled p q (by omega : H ≤ 1200*2^j) c).trans (by linarith only [a,b])⟩

lemma madras_cofinal (h : MadrasEventual) : MadrasCofinal := by
  refine ⟨1,by norm_num,?_⟩
  intro K
  obtain ⟨r,u,v⟩ := (h.and (eventually_ge_atTop K)).exists
  obtain ⟨j,t,f⟩ := (u.and (eventually_ge_atTop r)).exists
  exact ⟨r,v,j,f,t⟩

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

lemma madras_late :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ R, ∀ r ≥ 2, r ≤ j →
      madrasMass j r ≤ C*(tulleV (2^j)+1/(4:ℝ)^r) := by
  obtain ⟨A,p,w⟩ := tulle_anchor 2
  obtain ⟨R,v⟩ := eventually_atTop.1 w
  refine ⟨R+1,12+2*A,by positivity,?_⟩
  intro j u r l d
  have a : j < 2^j := Nat.lt_two_pow_self
  have e : 0 < (2:ℕ)^j := by positivity
  have z := (madras_limits l d).1
  have g : ∀ x ∈ Icc 1 (2^(1200*2^j):ℕ), OrgandyMiss (18*madrasB j r*(r-1)) x →
      1/(x:ℝ) ≤ A*(tulleV (2^j)+1/4^r) := by
    intro x h b
    have q := v (2^j) (by omega) _ _ _ x le_rfl z (mem_Icc.mp h).1 (mem_Icc.mp h).2 b
    rw [tulle_quartic] at q
    apply q.trans
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) d)) _) p.le
  have h := tulle_v_pos e
  have f := tulle_paid (tulle_box e)
    (by omega : 6121*2^j+33 ≤ 18*madrasB j r*(r-1))
    (by positivity : 0 ≤ A*(tulleV (2^j)+1/4^r)) g
  have k := madras_b (by omega : 1 ≤ r) d
  apply (madras_anti k _ (madras_limits l d).2.1).trans
  apply (tulle_cut k (1200*2^j) (r-1)).trans
  change _ ≤ tulleV (2^j) + _ at f
  have i : (3:ℝ)/4^(r-1) = 12*(1/4^r) := by
    rw [show (4:ℝ)^r=4^(r-1)*4 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  linarith only [f,h,i]

theorem madras_upper :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ R, ∀ r ≥ 2, r ≤ j →
      madrasMass j r ≤ C*(deltaDelay delta_gate (2^j)+1/(4:ℝ)^r) := by
  obtain ⟨M,A,p,f⟩ := madras_late
  obtain ⟨N,B,q,g⟩ := tulle_move_v
  refine ⟨M+N,A*(161+B),by positivity,?_⟩
  intro j u r a d
  have t : j < 2^j := Nat.lt_two_pow_self
  have v := g (2^j) (by omega)
  rw [tulle_quartic,← mul_one_div] at v
  apply (f j (by omega) r a d).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.le
  have y := delta_tail_nn delta_gate (2^j)
  have c := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) d)
  linarith only [v,y,mul_nonneg q.le y,mul_le_mul_of_nonneg_left c q.le,
    show 0 ≤ 1/(4:ℝ)^r by positivity]

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

lemma madras_reserve (r : ℕ) :
    (2:ℝ)^r * (1/4^r) = (1/2:ℝ)^r := by
  rw [mul_one_div,← div_pow]
  norm_num

theorem madras_eventual (h : NoNontrivialCycle ∧ NoDivergentOrbit) : MadrasEventual := by
  obtain ⟨R,C,c,g⟩ := madras_upper
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have f : Tendsto (fun r : ℕ => C*(1/2:ℝ)^r) atTop (𝓝 0) := by
    simpa only [mul_zero] using v.const_mul C
  have p := (challis_zero.mpr h).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  unfold MadrasEventual
  filter_upwards [f.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop 2] with r m t
  have z : Tendsto (fun j : ℕ => (2:ℝ)^r * (C * deltaDelay delta_gate (2^j)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (p.const_mul C).const_mul ((2:ℝ)^r)
  filter_upwards [z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (R+r)] with j a q
  apply (mul_le_mul_of_nonneg_left (g j (by omega) r t (by omega))
    (by positivity : 0 ≤ (2:ℝ)^r)).trans
  change C*(1/2:ℝ)^r < 1/2 at m
  change (2:ℝ)^r * (C * deltaDelay delta_gate (2^j)) < 1/2 at a
  linarith only [a,m,congrArg (fun x => C*x) (madras_reserve r)]

theorem madras_iff : MadrasCofinal ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨madras_test,fun h => madras_cofinal (madras_eventual h)⟩

theorem madras_all : MadrasEventual ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨fun h => madras_test (madras_cofinal h),madras_eventual⟩

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

noncomputable def madrasAverage (j r : ℕ) :=
  (∑ t ∈ range (madrasK j), pongeeE (1200*2^j) (madrasB j r) t)/(madrasK j:ℝ)

lemma madras_avg (p : 1 ≤ r) (q : r ≤ j) :
    0 ≤ madrasAverage j r ∧ madrasAverage j r ≤ 1/16 := by
  have v : 0 < (madrasK j:ℝ) := by unfold madrasK;positivity
  have u := madras_b p q
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (pongee_range u _ _).1) v.le,?_⟩
  rw [madrasAverage,div_le_iff₀ v]
  have h := sum_le_sum (s:=range (madrasK j))
    (fun t _ => (pongee_range u (1200*2^j) t).2)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (madrasK j:ℝ)] at h
  exact h

lemma madras_sig (p : 2 ≤ r) (q : r ≤ j) :
    0 ≤ 100*(r:ℝ) - 2/(madrasB j r:ℝ)*(madrasK j:ℝ) ∧
    100*(r:ℝ) - 2/(madrasB j r:ℝ)*(madrasK j:ℝ) ≤ 100 ∧
    (madrasK j:ℝ)*(1/(32*(madrasB j r:ℝ)^2)) ≤ 2 := by
  have u : 1 ≤ r := by omega
  have v : 0 < (madrasB j r:ℝ) := by
    exact_mod_cast (show 0 < madrasB j r by have := madras_b u q;omega)
  have f := (madras_limits p q).2
  have l : r ≤ madrasB j r := le_of_mul_le_mul_right
    ((Nat.mul_le_mul q q).trans ((pongee_square j).trans (madras_clock u q).1))
    (by omega : 0 < r)
  have a : ((50*madrasB j r*(r-1):ℕ):ℝ) ≤ madrasK j := by exact_mod_cast f.1
  have d : (madrasK j:ℝ) ≤ ((50*madrasB j r*r:ℕ):ℝ) := by exact_mod_cast f.2
  rw [Nat.cast_mul,Nat.cast_sub u,Nat.cast_one] at a
  push_cast at a d
  have z : (r:ℝ) ≤ madrasB j r := by exact_mod_cast l
  have y := mul_le_mul_of_nonneg_right z v.le
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith only [a,d,y,sq_nonneg (madrasB j r:ℝ)]

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

theorem madras_compare (p : 2 ≤ r) (q : r ≤ j) :
    |Real.log (madrasMass j r)+100*(r:ℝ)*madrasAverage j r| ≤ 9 := by
  have v : 0 < (madrasK j:ℝ) := by unfold madrasK;positivity
  have u : 1 ≤ r := by omega
  have w := pongee_log_bounds (madras_b u q) (1200*2^j) (madrasK j)
  have f : (∑ t ∈ range (madrasK j), pongeeE (1200*2^j) (madrasB j r) t) =
      (madrasK j:ℝ)*madrasAverage j r := by
    rw [madrasAverage,mul_div_cancel₀ _ v.ne']
  rw [f] at w
  have a := madras_sig p q
  have h := madras_avg u q
  have b := mul_nonneg a.1 h.1
  have c := mul_le_mul a.2.1 h.2 h.1 (by norm_num)
  rw [madrasMass,abs_le]
  constructor <;> linarith only [w.1,w.2,a.2.2,b,c]

lemma madras_pos (p : 2 ≤ r) (q : r ≤ j) : 0 < madrasMass j r :=
  pongee_total_pos (madras_b (by omega) q) _ _

lemma madras_log (p : 2 ≤ r) (q : r ≤ j) :
    Real.log (2^r*madrasMass j r) =
      (r:ℝ)*Real.log 2 + Real.log (madrasMass j r) := by
  rw [Real.log_mul (by positivity) (madras_pos p q).ne',Real.log_pow]

lemma madras_to_mass (p : 2 ≤ r) (q : r ≤ j)
    (g : (r:ℝ)*Real.log 2 ≤ 100*(r:ℝ)*madrasAverage j r+C) :
    (2:ℝ)^r*madrasMass j r ≤ Real.exp (C+9) := by
  have z := madras_pos p q
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [madras_log p q,Real.log_exp]
  linarith only [g,(abs_le.mp (madras_compare p q)).2]

lemma madras_from_mass (p : 2 ≤ r) (q : r ≤ j) (c : 0 < C)
    (g : (2:ℝ)^r * madrasMass j r ≤ C) :
    (r:ℝ)*Real.log 2 ≤ 100*(r:ℝ)*madrasAverage j r+(C+9) := by
  have z := madras_pos p q
  have a := Real.log_le_log (by positivity) g
  rw [madras_log p q] at a
  linarith only [a,(abs_le.mp (madras_compare p q)).1,Real.log_le_sub_one_of_pos c]

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

/-- The loss threshold is independent of the chosen intensity. -/
def MadrasOne : Prop :=
  ∀ M : ℕ, ∃ r ≥ M, ∃ j ≥ r, 1/100 ≤ madrasAverage j r

lemma madras_one_test (g : MadrasOne) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply madras_test
  refine ⟨Real.exp (0+9),Real.exp_pos _,?_⟩
  intro K
  obtain ⟨r,p,j,v,a⟩ := g (K+2)
  refine ⟨r,by omega,j,v,madras_to_mass (by omega) v ?_⟩
  have c := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have f := Nat.cast_nonneg (α:=ℝ) r
  linarith only [mul_le_mul_of_nonneg_left a f,mul_le_mul_of_nonneg_left c f]

lemma madras_full_mass (g : NoNontrivialCycle ∧ NoDivergentOrbit) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      (4:ℝ)^r*madrasMass j r ≤ B := by
  obtain ⟨R,C,c,h⟩ := madras_upper
  have p := (challis_zero.mpr g).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with r m
  filter_upwards [p.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/4^r)),
    eventually_ge_atTop (R+r)] with j a q
  change deltaDelay delta_gate (2^j) < 1/(4:ℝ)^r at a
  apply (mul_le_mul_of_nonneg_left (h j (by omega) r m (by omega))
    (by positivity : 0 ≤ (4:ℝ)^r)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_left a.le _) c.le) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma madras_high (u : 2 ≤ r) (v : r ≤ j) (c : 0 < C) (t : 3*(C+9) ≤ r)
    (g : (4:ℝ)^r*madrasMass j r ≤ C) : 1/100 ≤ madrasAverage j r := by
  have z := madras_pos u v
  have a := Real.log_le_log (by positivity) g
  rw [Real.log_mul (by positivity) z.ne',Real.log_pow,show (4:ℝ)=2^2 by norm_num,
    Real.log_pow] at a
  push_cast at a
  have p : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  apply le_of_mul_le_mul_left _ p
  have b : (2:ℝ)/3 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [a,t,(abs_le.mp (madras_compare u v)).1,Real.log_le_sub_one_of_pos c,
    mul_le_mul_of_nonneg_left b p.le]

end CollatzConjecture.Ceiling.FixedSquareClock

namespace CollatzConjecture.Ceiling.FixedSquareClock
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening SquaredDiscount PositiveStopLaw MixedSquareTest MixedSquareRate WeightedReciprocalRates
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

def MadrasAlways : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1/100 ≤ madrasAverage j r

theorem madras_always (g : NoNontrivialCycle ∧ NoDivergentOrbit) : MadrasAlways := by
  obtain ⟨B,p,w⟩ := madras_full_mass g
  obtain ⟨K,q⟩ := exists_nat_ge (3*(B+9))
  unfold MadrasAlways
  filter_upwards [w,eventually_ge_atTop (K+2)] with r h t
  filter_upwards [h,eventually_ge_atTop r] with j u v
  exact madras_high (by omega) v p (q.trans (Nat.cast_le.mpr (by omega))) u

theorem madras_some (g : MadrasAlways) : MadrasOne := by
  intro K
  obtain ⟨r,h,v⟩ := (g.and (eventually_ge_atTop K)).exists
  obtain ⟨j,w,u⟩ := (h.and (eventually_ge_atTop r)).exists
  exact ⟨r,v,j,u,w⟩

theorem madras_one : MadrasOne ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨madras_one_test,fun g => madras_some (madras_always g)⟩

theorem madras_every : MadrasAlways ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨fun g => madras_one_test (madras_some g),madras_always⟩

end CollatzConjecture.Ceiling.FixedSquareClock
