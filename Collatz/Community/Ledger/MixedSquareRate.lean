import Collatz.Community.Ledger.MixedSquareTest
import Collatz.Community.Ledger.ReciprocalSurvivalRate
import Collatz.Community.Ledger.RelativeCommonOrbit
import Collatz.Community.Ledger.MovingOddLevels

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
# The fixed-clock mean is equivalent to the rate at 4

Part 2 of n-35e70b9ea3. Uses the predecessor density and the
relative sampling laws based on Lech Mazur's work, the project
cell floor, and the survival and delay comparison n-841c13b77c.
Take the fixed sample and clock of MixedSquareTest.

* tulle_seven. Up to the first repeat a path retains at least
  7/9 by the elementary inverse-square estimate.
* tulle_anchor. If x through 2^L misses 1 up to n+L+34, then
  1/x <= C*(V(n)+t^(-a)) where V is the fraction still above 15
  on [16,2^L] through n, for all large t with 1200*t <= L.
  This is uniform in x, n and L for every fixed power a.
* tulle_upper. Unconditionally Y(j) <= C*(D(2^j)+4^(-j))
  for large j. Here D is the positive stop delay.
* tulle_rate. Conversely the rate on Y rules out nonarrival,
  then simple paths and the comparison of ordinary survival
  to the stop law give D(n) = O(1/n).
* tulle_mean, tulle_balance. Mean loss at least log(2)/100
  minus O(1/j) is equivalent to the one-sided reciprocal rate
  at 4, or to a bounded upper on the signed dyadic deficits.

No unconditional rate is claimed.
-/

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_point (u : 0 < x) : organdyLoss x ≤ 1/(x:ℝ)^2/9 := by
  rw [organdyLoss]
  split
  · field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) x]
  · positivity

lemma tulle_sum (u : 0 < x) (h : Set.InjOn (fun i => T^[i] x) ↑(range n)) :
    ∑ i ∈ range n, organdyLoss (T^[i] x) ≤ 2/9 := by
  let S := (range n).image (fun i => T^[i] x)
  have f : S ⊆ Icc 1 (S.sup id) := by
    intro y a
    refine mem_Icc.mpr ⟨?_,show id y ≤ S.sup id from le_sup a⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact shortcutIterate_pos u i
  have v := pongee_cap f (by norm_num : (0:ℝ) ≤ 1) (fun y a =>
    one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by exact_mod_cast (mem_Icc.mp
      (f a)).1) |>.trans_eq (by norm_num))
  apply (sum_le_sum (s:=range n) (fun i _ =>
    tulle_point (show 0 < T^[i] x from shortcutIterate_pos u i))).trans
  rw [← sum_div,← sum_image (f:=fun y : ℕ => 1/(y:ℝ)^2) h]
  rw [mul_one] at v
  exact div_le_div_of_nonneg_right v (by norm_num)

lemma tulle_allowance (p : 2 ≤ b) (x n : ℕ) :
    1-organdyW b n x ≤ ∑ i ∈ range n, organdyLoss (T^[i] x) := by
  induction n with
  | zero => simp [organdyW]
  | succ n ih =>
    have w : (2:ℝ) ≤ b := by exact_mod_cast p
    have d : 0 < (b:ℝ) := by linarith
    have a : 2*organdyLoss (T^[n] x)/b ≤ organdyLoss (T^[n] x) := by
      rw [div_le_iff₀ d,mul_comm]
      exact mul_le_mul_of_nonneg_left w (organdy_loss_nonneg _)
    have g := mul_le_of_le_one_left
      (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (organdy_loss_nonneg (T^[n] x))) d.le)
        (organdy_le p n x)
    rw [organdy_succ,organdyFactor,sum_range_succ,mul_sub,mul_one]
    linarith only [ih,g,a]

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_simple (h : NoNontrivialCycle ∧ NoDivergentOrbit) (u : 0 < x)
    (s : BankSafe n x) : Set.InjOn (fun i => T^[i] x) ↑(range n) := by
  have g : ∃ t, T^[t] x = 1 :=
    (reachesOne_iff_shortcut x).mp (collatz_of_open_steps h.1 h.2 x u)
  have f : n < Nat.find g := by
    by_contra! p
    have d := s _ p
    rw [Nat.find_spec g] at d
    omega
  have a {i j : ℕ} (p : i < j) (q : j < n) (v : T^[i] x = T^[j] x) : False := by
    apply Nat.find_min g (show Nat.find g - j + i < Nat.find g by omega)
    rw [Function.iterate_add_apply,v,← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : j ≤ Nat.find g)]
    exact Nat.find_spec g
  intro i l j r b
  rcases lt_trichotomy i j with p|p|p
  · exact (a p (mem_range.mp r) b).elim
  · exact p
  · exact (a p (mem_range.mp l) b.symm).elim

theorem tulle_seven (p : 2 ≤ b) (u : 0 < x)
    (v : Set.InjOn (fun i => T^[i] x) ↑(range n)) :
    7/9 ≤ organdyW b n x := by
  linarith only [tulle_allowance p x n,tulle_sum u v]

lemma tulle_count (h : NoNontrivialCycle ∧ NoDivergentOrbit) (p : 2 ≤ b)
    (L n : ℕ) :
    ((((Icc 16 (2^L:ℕ)).filter (BankSafe n)).card:ℝ) * (1/2^L*(7/9))) ≤
      pongeeY L b n := by
  let S := (Icc 16 (2^L:ℕ)).filter (BankSafe n)
  have f : S ⊆ Icc 1 (2^L) := fun x a =>
    mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 16) (mem_Icc.mp (mem_filter.mp a).1).1,
      (mem_Icc.mp (mem_filter.mp a).1).2⟩
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg f
    (f:=fun x => pongeeStart L x * organdyW b n x)
    (fun _ _ _ => mul_nonneg (pongee_pos ..).le (organdy_pos p _ _).le))
  apply sum_le_sum
  intro x a
  have r : 0 < x := (mem_Icc.mp (f a)).1
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (tulle_seven p r (tulle_simple h r (mem_filter.mp a).2)) (by norm_num)
    (pongee_pos ..).le

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_scale (a : ℕ) :
    ((2:ℕ)^(12*a))^100 = 2^(1200*a) := by
  rw [← pow_mul]
  congr 1
  omega

lemma tulle_large (l : 5 ≤ L) : 32 ≤ (2:ℝ)^L := by
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact_mod_cast (show 32 ≤ (2:ℕ)^L from v)

lemma tulle_algebra (v : 32 ≤ X) (p : 0 ≤ Y) (q : Y*(1/X*(7/9)) ≤ Z) :
    Y/(X-15) ≤ 3*Z := by
  have d : 0 < X := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 3))
  have g : 0 < X-15 := by linarith
  field_simp
  nlinarith only [p,mul_le_mul_of_nonneg_right v p]

theorem tulle_raw (h : NoNontrivialCycle ∧ NoDivergentOrbit) (u : 1 ≤ j) :
    bankRaw ((2^(12*2^j))^100) (pongeeK j) ≤ 3*pongeeMass j := by
  have w : 0 < (2:ℕ)^j := by positivity
  rw [tulle_scale,bankRaw,Nat.cast_pow,Nat.cast_ofNat]
  exact tulle_algebra (tulle_large (by omega : 5 ≤ 1200*2^j)) (by positivity)
    (tulle_count h (pongee_b u) (1200*2^j) (pongeeK j))

theorem tulle_delay (h : NoNontrivialCycle ∧ NoDivergentOrbit) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ R,
      deltaDelay delta_gate (61000*2^j) ≤ 6*pongeeMass j+C/(2:ℝ)^j := by
  obtain ⟨D,B,p,f⟩ := cliff_lower (by decide : 0 < 1)
  refine ⟨D+1,B,p,fun j v => ?_⟩
  have t : 1 ≤ j := by omega
  have g : j < 2^j := Nat.lt_two_pow_self
  have e := (pongee_k t).2
  have z := (delta_decreasing delta_gate (by omega : pongeeK j+32 ≤ 61000*2^j)).trans
    (f (12*2^j) (pongeeK j) (by omega))
  rw [pow_one] at z
  have u : (2:ℝ)^j ≤ ((12*2^j:ℕ):ℝ) := by exact_mod_cast (show 2^j ≤ 12*2^j by omega)
  linarith only [z,tulle_raw h t,div_le_div_of_nonneg_left p.le (by positivity) u]

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_dyadic (h : PongeeRate) :
    ∃ (R : ℕ) (D : ℝ), 0 < D ∧ ∀ j ≥ R,
      2^j * deltaDelay delta_gate (61000*2^j) ≤ D := by
  obtain ⟨M,C,c,u⟩ := tulle_delay (pongee_test (pongee_cofinal h))
  obtain ⟨K,B,r,t⟩ := h
  refine ⟨K+M,6*B+C,by positivity,fun j l => ?_⟩
  have v := mul_le_mul_of_nonneg_left (u j (by omega)) (by positivity : 0 ≤ (2:ℝ)^j)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at v
  linarith only [v,t j (by omega)]

theorem tulle_rate (h : PongeeRate) : WharfRate (deltaDelay delta_gate) := by
  obtain ⟨R,C,c,g⟩ := tulle_dyadic h
  apply cliff_stride (d:=61000) (by decide)
  refine ⟨2^R,2*C,by positivity,fun n p => ?_⟩
  have z : 0 < n := lt_of_lt_of_le (by positivity) p
  let j := Nat.log 2 n
  have q : R ≤ j := Nat.le_log_of_pow_le (by decide) p
  have l : 2^j ≤ n := Nat.pow_log_le_self _ z.ne'
  have r : n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ'] at r
  have f : (n:ℝ) ≤ 2*2^j := by exact_mod_cast r.le
  apply (mul_le_mul f (delta_decreasing delta_gate (Nat.mul_le_mul_left 61000 l))
    (delta_tail_nn delta_gate _) (by positivity)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (g j q) (by norm_num)

theorem tulle_four (h : PongeeMean) : WharfRate (fun n => scale - lakeLevel n) :=
  wharf_delay_iff.mpr (tulle_rate (pongee_mean_iff.mp h))

theorem tulle_window (h : PongeeMean) : WharfWindow :=
  wharf_equivalence.mp (tulle_four h)

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_move (h : OrgandyMiss n x) (q : s+i ≤ n) : OrgandyMiss s (T^[i] x) := by
  intro t u
  rw [← Function.iterate_add_apply]
  exact h _ (by omega)

lemma tulle_before (p : 1 ≤ n) (h : OrgandyMiss n y) (e : T^[i] x = y) :
    OrgandyMiss n x := by
  intro t u g
  rcases le_total i t with a|a
  · apply h (t-i) (by omega)
    rw [← e,← Function.iterate_add_apply,Nat.sub_add_cancel a,g]
  · rcases organdy_orbit g a with v|v
    · exact h 0 (by omega) (by rw [Function.iterate_zero_apply,← e,v])
    · exact h 1 p (by rw [Function.iterate_one,← e,v];rfl)

lemma tulle_doubles (i x : ℕ) : T^[i] (2^i*x) = x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,T_even]
    exact ih

lemma tulle_transfer (o : Odd x) : T^[3] (4*x+1) = T x := by
  have v : Odd (4*x+1) := by rw [Nat.odd_iff];omega
  have a : T (4*x+1) = 2*(2*T x) := by have := T_odd v; have := T_odd o; omega
  rw [Function.iterate_succ_apply,a,Function.iterate_succ_apply,T_even,
    Function.iterate_one,T_even]

lemma tulle_unit (e : 0 < x) (r : x ≤ 2^L) (p : 1 ≤ n)
    (a : n+L+1 ≤ s) (h : OrgandyMiss s x) :
    ∃ z, Odd z ∧ ¬3 ∣ z ∧ z ≤ 5*x ∧ OrgandyMiss n z := by
  obtain ⟨i,u,o,g⟩ := Nat.exists_eq_two_pow_mul_odd e.ne'
  have l : u ≤ x := by rw [g]; exact Nat.le_mul_of_pos_left u (by positivity)
  have w : 2^i ≤ x := by rw [g]; exact Nat.le_mul_of_pos_right _ o.pos
  have t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (w.trans r)
  have v : OrgandyMiss (n+1) u := by
    have d := tulle_move h (show n+1+i ≤ s by omega)
    rwa [g,tulle_doubles] at d
  by_cases b : 3 ∣ u
  · refine ⟨4*u+1,by rw [Nat.odd_iff];omega,by omega,by omega,?_⟩
    exact tulle_before p (tulle_move v le_rfl) (tulle_transfer o)
  · exact ⟨u,o,b,by omega,fun _ z => v _ (by omega)⟩

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_safe (u : 0 < x) (q : n+33 ≤ t) (h : OrgandyMiss t x) :
    BankSafe n x := by
  intro i r
  by_contra! a
  have b : Settled 32 (T^[i] x) := pilot_bottom (shortcutIterate_pos u i) (by omega)
  rcases b with b|b
  · rw [← Function.iterate_add_apply] at b
    exact h (32+i) (by omega) b
  · rw [← Function.iterate_add_apply] at b
    exact h (32+i+1) (by omega) (by rw [Function.iterate_succ_apply',b]; rfl)

lemma tulle_nn (l : 16 ≤ N) (n : ℕ) : 0 ≤ bankRaw N n := by
  have g : (16:ℝ) ≤ N := by exact_mod_cast l
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

lemma tulle_fraction {Q : ℕ → Prop} (l : 16 ≤ N)
    (h : ∀ x ∈ Icc 1 N, Q x → BankSafe n x) :
    positiveStartsFraction Q N ≤ bankRaw N n := by
  have g : (16:ℝ) ≤ N := by exact_mod_cast l
  rw [positiveStartsFraction,bankRaw]
  refine div_le_div₀ (Nat.cast_nonneg _) ?_ (by linarith) (by linarith)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun i => i+1) ?_ ?_
  · intro i u
    obtain ⟨v,f⟩ := mem_filter.mp u
    have d := mem_range.mp v
    have z := h (i+1) (mem_Icc.mpr ⟨by omega,by omega⟩) f
    have b := z 0 (Nat.zero_le _)
    rw [Function.iterate_zero_apply] at b
    change i+1 ∈ (Icc 16 N).filter (BankSafe n)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,z⟩
  · exact fun _ _ _ _ e => Nat.add_right_cancel e

lemma tulle_visitors (l : 16 ≤ N) (o : Odd z) (v : OrgandyMiss (n+33) z) :
    positiveStartsFraction (reachesTarget z) N ≤ bankRaw N n := by
  apply tulle_fraction l
  intro x a b
  obtain ⟨i,h⟩ := arrive_ordinary_odd o b
  exact tulle_safe (mem_Icc.mp a).1 le_rfl (tulle_before (by omega) v h)

lemma tulle_ordinary (l : 16 ≤ N) (u : n+33 ≤ s) :
    positiveStartsFraction (OrgandyMiss s) N ≤ bankRaw N n :=
  tulle_fraction l fun _ a h => tulle_safe (mem_Icc.mp a).1 u h

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_density (p : DensityList f) (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ N ≥ 2^(1200*t), ∀ z,
    f z ≤ 2*positiveStartsFraction (reachesTarget z) N + B/(t:ℝ)^a := by
  obtain ⟨B,h,v⟩ := mist_visits a (by norm_num : (0:ℝ) < 1)
  refine ⟨B,h,?_⟩
  filter_upwards [v] with t u N l z
  apply le_of_tendsto (p z)
  filter_upwards [eventually_ge_atTop (2^(1200*t))] with M q
  exact (u M N q l z).trans_eq (by norm_num)

lemma tulle_conversion (a : 0 < x) (o : Odd z) (r : z ≤ 5*x) :
    1/(x:ℝ) ≤ 5*(1/(z:ℝ)) := by
  have v := o.pos
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast r

/-- One late start forces ordinary late mass, uniformly over the start.
This also covers starts divisible by 2 or by 3. -/
theorem tulle_anchor (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ L n s x,
    1200*t ≤ L → n+L+34 ≤ s → 0 < x → x ≤ 2^L → OrgandyMiss s x →
    1/(x:ℝ) ≤ C*(bankRaw (2^L) n + 1/(t:ℝ)^a) := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨A,u⟩ := dahlia_floor
  obtain ⟨B,w,r⟩ := tulle_density p a
  have d := u.1
  refine ⟨5*A*(2+B),by positivity,?_⟩
  filter_upwards [r,eventually_ge_atTop 1] with t v l L n s x e g j q k
  have m : 16 ≤ (2:ℕ)^L :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ L)
  obtain ⟨z,o,f₀,b,h⟩ := tulle_unit j q (show 1 ≤ n+33 by omega) (by omega) k
  have z₁ := v (2^L) (Nat.pow_le_pow_right (by decide : 0 < 2) e) z
  have z₂ := tulle_visitors m o h
  apply (tulle_conversion j o b).trans
  apply (mul_le_mul_of_nonneg_left (u.2 _ p z o f₀) (by norm_num : (0:ℝ) ≤ 5)).trans
  rw [← mul_assoc,mul_assoc (5*A)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z₃ := mul_nonneg w.le (tulle_nn m n)
  rw [← mul_one_div] at z₁
  linarith only [z₁,z₂,z₃,show 0 ≤ 1/(t:ℝ)^a by positivity]

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_penalty (l : 16 ≤ (2:ℕ)^L) (u : n+33 ≤ s) :
    ∑ _x ∈ (Icc 1 (2^L:ℕ)).filter (OrgandyMiss s), (1:ℝ)/2^L ≤
      bankRaw (2^L) n := by
  have g : (16:ℝ) ≤ ((2^L:ℕ):ℝ) := by exact_mod_cast l
  have v : (Icc 1 (2^L:ℕ)).filter (OrgandyMiss s) ⊆
      (Icc 16 (2^L)).filter (BankSafe n) := by
    intro x h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨p,q⟩ := mem_Icc.mp a
    have d := tulle_safe p u b
    have e := d 0 (Nat.zero_le _)
    rw [Function.iterate_zero_apply] at e
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨e,q⟩,d⟩
  rw [sum_const,nsmul_eq_mul,mul_one_div,bankRaw]
  rw [Nat.cast_pow,Nat.cast_ofNat] at g ⊢
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card v))
    (by linarith) (by linarith)

lemma tulle_paid (l : 16 ≤ (2:ℕ)^L) (u : n+33 ≤ s) (v : 0 ≤ C)
    (h : ∀ x ∈ Icc 1 (2^L), OrgandyMiss s x → 1/(x:ℝ) ≤ C) :
    ∑ x ∈ (Icc 1 (2^L:ℕ)).filter (OrgandyMiss s), pongeeStart L x ≤
      bankRaw (2^L) n + 2*C := by
  simp only [pongeeStart,sum_add_distrib]
  exact add_le_add (tulle_penalty l u) (pongee_cap (filter_subset _ _) v
    (fun x q => h x (mem_filter.mp q).1 (mem_filter.mp q).2))

lemma tulle_cut (p : 2 ≤ b) (L j : ℕ) :
    pongeeY L b (50*b*j) ≤
      (∑ x ∈ (Icc 1 (2^L:ℕ)).filter (OrgandyMiss (18*b*j)), pongeeStart L x) + 3/4^j := by
  have a : ∑ x ∈ Icc 1 (2^L:ℕ), pongeeStart L x ≤ 3 := by
    simpa only [pongeeY,organdyW,range_zero,prod_empty,mul_one] using pongee_initial L b
  apply le_trans _ (add_le_add_right
    (div_le_div_of_nonneg_right a (by positivity : 0 ≤ (4:ℝ)^j)) _)
  rw [pongeeY,sum_filter,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have f := pongee_pos L x
  split
  next =>
    exact (mul_le_of_le_one_right f.le (organdy_le p _ _)).trans
      (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [zero_add,← mul_one_div]
    exact mul_le_mul_of_nonneg_left (organdy_return p h) f.le

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

noncomputable def tulleV (a : ℕ) := bankRaw (2^(1200*a)) (6121*a)

lemma tulle_box (u : 0 < a) : 16 ≤ (2:ℕ)^(1200*a) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 1200*a)

lemma tulle_v_pos (u : 0 < a) : 0 ≤ tulleV a := tulle_nn (tulle_box u) _

lemma tulle_late_bound :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ R,
    pongeeMass j ≤ C*(tulleV (2^j)+1/(4:ℝ)^j) := by
  obtain ⟨A,p,w⟩ := tulle_anchor 2
  obtain ⟨R,v⟩ := eventually_atTop.1 w
  refine ⟨R+1,3+2*A,by positivity,?_⟩
  intro j u
  have t : 1 ≤ j := by omega
  have a : j < 2^j := Nat.lt_two_pow_self
  have d : 0 < (2:ℕ)^j := by positivity
  have q := (pongee_clock t).1
  have z : 6121*2^j+1200*2^j+34 ≤ 18*pongeeB j*j := by rw [mul_assoc];omega
  have g : ∀ x ∈ Icc 1 (2^(1200*2^j):ℕ), OrgandyMiss (18*pongeeB j*j) x →
      1/(x:ℝ) ≤ A*(tulleV (2^j)+1/4^j) := by
    intro x h b
    have e := v (2^j) (by omega) _ _ _ x le_rfl z (mem_Icc.mp h).1 (mem_Icc.mp h).2 b
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm j, pow_mul (2:ℝ) 2 j,
      show (2:ℝ)^2=4 by norm_num] at e
    exact e
  have h := tulle_v_pos d
  have f := tulle_paid (tulle_box d)
    (by omega : 6121*2^j+33 ≤ 18*pongeeB j*j)
    (by positivity : 0 ≤ A*(tulleV (2^j)+1/4^j)) g
  apply (tulle_cut (pongee_b t) (1200*2^j) j).trans
  change _ ≤ tulleV (2^j) + _ at f
  rw [← mul_one_div (3:ℝ)]
  linarith only [f,h]

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

lemma tulle_quartic (j : ℕ) : ((2^j:ℕ):ℝ)^2 = 4^j := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm j,pow_mul (2:ℝ) 2 j]
  norm_num

lemma tulle_move_v :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ a ≥ R,
    tulleV a ≤ 160*deltaDelay delta_gate a + C/(a:ℝ)^2 := by
  obtain ⟨D,B,p,f⟩ := moor_upper (by decide : 0 < 2)
  refine ⟨D+1,B,p,?_⟩
  intro a u
  have g : 0 < a := by omega
  have v := f (12*a) a (6121*a) (by omega) (by omega)
  rw [tulle_scale] at v
  apply v.trans
  apply add_le_add_right
  exact div_le_div_of_nonneg_left p.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show a ≤ 12*a by omega)) 2)

theorem tulle_upper :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ j ≥ R,
    pongeeMass j ≤ C*(deltaDelay delta_gate (2^j)+1/(4:ℝ)^j) := by
  obtain ⟨M,A,p,f⟩ := tulle_late_bound
  obtain ⟨N,B,q,g⟩ := tulle_move_v
  refine ⟨M+N,A*(161+B),by positivity,?_⟩
  intro j u
  have t : j < 2^j := Nat.lt_two_pow_self
  have v := g (2^j) (by omega)
  rw [tulle_quartic,← mul_one_div] at v
  apply (f j (by omega)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.le
  have d := delta_tail_nn delta_gate (2^j)
  linarith only [v,d,mul_nonneg q.le d,show 0 ≤ 1/(4:ℝ)^j by positivity]

end CollatzConjecture.Ceiling.MixedSquareRate

namespace CollatzConjecture.Ceiling.MixedSquareRate
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ParitySurvivors PositiveStopLaw PrefixScoreComparison UnweightedSurvivalTransfer FutureReciprocalLevels ReciprocalSurvivalRate RelativeCommonOrbit MovingOddLevels MaximalOccupation SquaredDiscount MixedSquareTest
open Frontier (DensityList density_list)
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

theorem tulle_reverse (g : WharfRate (deltaDelay delta_gate)) : PongeeRate := by
  obtain ⟨R,C,c,h⟩ := tulle_upper
  obtain ⟨L,B,p,v⟩ := g
  refine ⟨R+L,C*(B+1),by positivity,?_⟩
  intro j u
  have a : j < 2^j := Nat.lt_two_pow_self
  have q := v (2^j) (by omega)
  rw [Nat.cast_pow,Nat.cast_ofNat] at q
  apply (mul_le_mul_of_nonneg_left (h j (by omega)) (by positivity : 0 ≤ (2:ℝ)^j)).trans
  rw [mul_left_comm,mul_add,mul_one_div]
  apply mul_le_mul_of_nonneg_left _ c.le
  exact add_le_add q ((div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j))

theorem tulle_iff : PongeeRate ↔ WharfRate (deltaDelay delta_gate) :=
  ⟨tulle_rate,tulle_reverse⟩

theorem tulle_mean : PongeeMean ↔ WharfRate (fun n => scale - lakeLevel n) :=
  (pongee_mean_iff.trans tulle_iff).trans wharf_delay_iff.symm

theorem tulle_balance : PongeeMean ↔ WharfWindow := tulle_mean.trans wharf_equivalence

end CollatzConjecture.Ceiling.MixedSquareRate
