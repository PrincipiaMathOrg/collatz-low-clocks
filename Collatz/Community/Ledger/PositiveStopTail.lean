import Collatz.Community.Ledger.SelectedLandingRates
import Collatz.Community.Ledger.AnyDateVisit
import Collatz.Community.Ledger.SquareRootClock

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
# Power tail for the positive stop measure and same-date entry bounds

For Matthew Hart n-9443a4ec93, Anton Shakov n-a9bd8a5d1a and
Ryan Sandford n-070bb2b0c9. Builds on Eric Hou's slow sites,
the community shortcut moments, AnyDateVisit, and the trit and
density modules by jtsonis based on work by Lech Mazur.

Let P consist of the PassageCount slow sites and x < 2^150.
Let kappa be the positive stop measure of PositiveStopLaw on P.
* bluff_tail. Total mass on values y >= 2^(2000 q) is O(2^(-23 q)).
  This is a power in y itself. No assumption on post-stop behavior.
* bluff_recovery. First enter at or below R, using zero on a miss,
  then take the first P-stop. Its law differs from normalized kappa
  by O(R^(-23/2000)) uniformly over every subset of stops.
* bluff_delay. If rho_R(n) is the ordinary density still unsettled
  n steps after entry (including blanks), D_n <= lambda rho_R(n)
  + O(R^(-23/2000)), with no advance of the observation on P.
* bluff_hundred. At R=k^100 even k times this error tends to zero.

The remaining delay itself is open.
-/

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

/-- If the first stop is high, every earlier minimum is at least half
as high in binary length. Its age is less than the available bit count. -/
lemma bluff_age (h : i ≤ deltaDate delta_gate x)
    (a : T^[i] x < 2^(u+1))
    (p : ∀ s ≤ deltaDate delta_gate x, 2^u ≤ T^[s] x) :
    deltaDate delta_gate x-i ≤ u := by
  rcases h.eq_or_lt with e|e
  · rw [e,Nat.sub_self];omega
  let z := T^[i] x
  have v : ¬DeltaStop z := fun w => e.not_ge (delta_first delta_gate w)
  have f : 2^150 ≤ z := le_of_not_gt fun t => v (Or.inl t)
  have l : 150 ≤ u := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (f.trans_lt a)
    omega
  have g : shortcutOddCount (150*(u/150)) z ≤ 93*(u/150) :=
    le_of_not_gt fun w => v (Or.inr ⟨u,mem_filter.mpr ⟨mem_Ico.mpr ⟨p i h,a⟩,w⟩⟩)
  obtain ⟨t,r,w⟩ := good_crossing a (show u+1 ≤ u+u/150 by omega)
    (by omega : 7 ≤ u) g
  rw [← Function.iterate_add_apply] at w
  have y : deltaDate delta_gate x < t+i := lt_of_not_ge (fun m => w.not_ge (p _ m))
  omega

lemma bluff_growth (x t : ℕ) : T^[t] x ≤ 2^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (show T (T^[t] x) ≤ 2*T^[t] x by rw [T];split <;> omega).trans
      (Nat.mul_le_mul_left _ ih)

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open NeighbourSlopeWalk

/-- Prefix gains tested on full binary periods at the earlier minimum. -/
def bluffRise (j u i : ℕ) :=
  (range (2^(u+1))).filter fun z => 2^j ≤ T^[i] z

lemma bluff_rise_weight (p : i ≤ u) (h : x ∈ bluffRise j u i) :
    (2:ℝ)^i*2^j ≤ 3^shortcutOddCount i x * 2^(u+2) := by
  obtain ⟨l,r⟩ := mem_filter.mp h
  have b := (shortcut_affine_bounds x i).2
  rw [odds_count] at b
  have t : x+2^i ≤ 2^(u+2) := by
    have := mem_range.mp l
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ u+1)
    rw [show u+2=u+1+1 by omega,pow_succ _ (u+1)]
    omega
  exact_mod_cast ((Nat.mul_le_mul_left _ r).trans b).trans (Nat.mul_le_mul_left _ t)

lemma bluff_odd_sum (p : i ≤ u) :
    ∑ x ∈ range (2^(u+1)), (3:ℝ)^shortcutOddCount i x = 2^(u+1)*2^i := by
  have h := sum_shortcutOddCount_pow_dyadic (3:ℝ) i (2^(u+1-i))
  rw [← pow_add,Nat.add_sub_of_le (by omega : i ≤ u+1)] at h
  rw [h,nsmul_eq_mul,show (1:ℝ)+3=2*2 by norm_num,mul_pow,← mul_assoc]
  push_cast
  rw [← pow_add,Nat.sub_add_cancel (by omega : i ≤ u+1)]

lemma bluff_rise_card (p : i ≤ u) :
    ((bluffRise j u i).card:ℝ) * 2^j ≤ 2^(u+1)*2^(u+2) := by
  apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ) < 2) i)
  have f := sum_le_sum (fun x (h : x ∈ bluffRise j u i) => bluff_rise_weight p h)
  rw [sum_const,nsmul_eq_mul,← sum_mul] at f
  have e : ∑ x ∈ bluffRise j u i, (3:ℝ)^shortcutOddCount i x ≤ 2^(u+1)*2^i :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans_eq
      (bluff_odd_sum p)
  linarith only [f,mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^(u+2))]

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

lemma bluff_slow_card (p : 2000*q ≤ j) :
    ((slowSites j).card:ℝ)*2^(40*q) ≤ 32*2^(j-40*q) := by
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℝ) < 2) (6*(j/150)))
  rw [mul_right_comm _ (2^(40*q):ℝ)]
  refine (mul_le_mul_of_nonneg_right (slow_card j) (by positivity)).trans ?_
  rw [show (32:ℝ)=2^5 by norm_num,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma bluff_far_card (p : i ≤ u) (v : u+40*q ≤ j) :
    ((bluffRise j u i).card:ℝ)*2^(40*q) ≤ 32*2^u := by
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℝ) < 2) j)
  rw [mul_right_comm _ (2^(40*q):ℝ)]
  refine (mul_le_mul_of_nonneg_right (bluff_rise_card p) (by positivity)).trans ?_
  rw [show (32:ℝ)=2^5 by norm_num,← pow_add,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma bluff_square (q : ℕ) :
    ((↑(5*q:ℕ):ℝ)+1)^2 ≤ 36*2^(5*q) := by
  have v : (q:ℝ)+1 ≤ 2^q := by exact_mod_cast (show q+1 ≤ 2^q from Nat.lt_two_pow_self)
  have f : (↑(5*q:ℕ):ℝ)+1 ≤ 6*(2:ℝ)^q := by push_cast;linarith
  refine (pow_le_pow_left₀ (by positivity) f 2).trans ?_
  rw [mul_pow,← pow_mul,show (6:ℝ)^2=36 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (by omega : q*2 ≤ 5*q)) (by norm_num)

lemma bluff_price (p : (A.card:ℝ)*2^(40*q) ≤ 32*2^u) :
    visitPrice u (5*q) A ≤ 500000000*2^u := by
  have v := mul_le_mul_of_nonneg_right (bluff_square q)
    (by positivity : 0 ≤ (A.card:ℝ)*2^(7*(5*q)))
  rw [mul_assoc 36,← mul_assoc ((2:ℝ)^(5*q)),mul_right_comm ((2:ℝ)^(5*q)) (A.card:ℝ),← pow_add,
      show 5*q+7*(5*q)=40*q by omega] at v
  unfold visitPrice
  linarith only [v,p,show 0 ≤ (2:ℝ)^u by positivity]

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

def BluffHit (q j x : ℕ) :=
  BeforeFloor (j-40*q) (slowSites j) x ∨
    ∃ u ∈ Ico (875*q) (j-40*q), ∃ i ∈ range (u+1), BeforeFloor u (bluffRise j u i) x

lemma bluff_move (v : 2^u ≤ x) (q : x ∉ A) : BeforeFloor u A (T x) ↔ BeforeFloor u A x := by
  constructor
  · rintro ⟨t,a,h⟩
    refine ⟨t+1,?_,by rwa [Function.iterate_succ_apply]⟩
    intro i p
    cases i with
    | zero => exact v
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact a i (by omega)
  rintro ⟨_|t,a,h⟩
  · exact (q h).elim
  rw [Function.iterate_succ_apply] at h
  refine ⟨t,?_,h⟩
  intro i p
  rw [← Function.iterate_succ_apply]
  exact a _ (by omega)

lemma bluff_rule (q j : ℕ) : AboveRule (2^(j+1)) (BluffHit q j) := by
  intro x v
  have l : BeforeFloor (j-40*q) (slowSites j) (T x) ↔
      BeforeFloor (j-40*q) (slowSites j) x :=
    bluff_move ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j-40*q ≤ j+1)).trans v)
      (fun p => (mem_Ico.mp (mem_filter.mp p).1).2.not_ge v)
  have f {u : ℕ} (a : u ∈ Ico (875*q) (j-40*q)) (i : ℕ) :
      BeforeFloor u (bluffRise j u i) (T x) ↔ BeforeFloor u (bluffRise j u i) x := by
    have := (mem_Ico.mp a).2
    have g : 2^(u+1) ≤ x :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u+1 ≤ j+1)).trans v
    exact bluff_move ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ u+1)).trans g)
      (fun p => (mem_range.mp (mem_filter.mp p).1).not_ge g)
  unfold BluffHit
  rw [l]
  exact or_congr Iff.rfl (Iff.intro
    (by rintro ⟨u,a,i,b,c⟩;exact ⟨u,a,i,b,(f a i).mp c⟩)
    (by rintro ⟨u,a,i,b,c⟩;exact ⟨u,a,i,b,(f a i).mpr c⟩))

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

lemma bluff_locate (p : 2000*q ≤ j) (h : deltaSite delta_gate x ∈ slowSites j) :
    BluffHit q j x := by
  let t := deltaDate delta_gate x
  have b : 2^j ≤ T^[t] x := (mem_Ico.mp (mem_filter.mp h).1).1
  have a : ∀ i ≤ t, 2^0 ≤ T^[i] x := by
    intro i u
    have r := bluff_growth (T^[i] x) (t-i)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel u] at r
    by_contra! e
    rw [show T^[i] x = 0 by omega,mul_zero] at r
    exact (Nat.two_pow_pos j).not_ge (b.trans r)
  obtain ⟨u,_,d,s,f,g⟩ := shell_minimum a
  have l : t-s ≤ u := bluff_age f g d
  have r : T^[t-s] (T^[s] x) = T^[t] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel f]
  have z : j ≤ 2*u := by
    have e := (bluff_growth (T^[s] x) (t-s)).trans_lt
      (Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos _))
    rw [r,← pow_add] at e
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (b.trans_lt e)
    omega
  rcases le_or_gt (j-40*q) u with e|e
  · exact Or.inl ⟨t,fun i v => (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans (d i v),h⟩
  refine Or.inr ⟨u,mem_Ico.mpr ⟨by omega,e⟩,t-s,mem_range.mpr (by omega),s,
    fun i v => d i (v.trans f),mem_filter.mpr ⟨mem_range.mpr g,?_⟩⟩
  rwa [r]

lemma bluff_slow (p : 150 ≤ j) (h : x ∈ Ico (2^j) (2^(j+1))) (a : DeltaStop x) :
    x ∈ slowSites j := by
  obtain ⟨l,r⟩ := mem_Ico.mp h
  rcases a with v|⟨k,v⟩
  · exact (v.not_ge ((Nat.pow_le_pow_right (by decide) p).trans l)).elim
  obtain ⟨c,d⟩ := mem_Ico.mp (mem_filter.mp v).1
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (l.trans_lt d)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (c.trans_lt r)
  rwa [show j=k by omega]

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

def BluffVisit (B : ℝ) :=
  ∀ q u N : ℕ, 1 ≤ q → 875*q ≤ u → ∀ A : Finset ℕ,
    (A.card:ℝ)*2^(40*q) ≤ 32*2^u →
    ((population (BeforeFloor u A) N).card:ℝ)*2^(25*q) ≤ B*N

lemma bluff_visits : ∃ B : ℝ, 0 < B ∧ BluffVisit B := by
  obtain ⟨B,h,v⟩ := arbitrary_visit
  refine ⟨B*500000000,by positivity,?_⟩
  intro q u N p g A e
  have t := v u (5*q) N (by omega) (by omega) A
  rw [show 5*(5*q)=25*q by omega] at t
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℝ) < 2) u)
  exact t.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (bluff_price e) h.le) (Nat.cast_nonneg _)).trans_eq (by ring))

lemma bluff_visit_union {F : ℕ → Prop} {g : ℕ → ℕ → Prop}
    (u : ∀ i ∈ S, ((population (g i) N).card:ℝ)*2^(25*q) ≤ B)
    (v : ∀ x, F x → ∃ i ∈ S, g i x) :
    ((population F N).card:ℝ)*2^(25*q) ≤ S.card*B := by
  have a : population F N ⊆ S.biUnion fun i => population (g i) N := by
    intro x h
    obtain ⟨l,r⟩ := mem_filter.mp h
    obtain ⟨i,p,e⟩ := v x r
    exact mem_biUnion.mpr ⟨i,p,mem_filter.mpr ⟨l,e⟩⟩
  have t := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card a).trans card_biUnion_le)
  rw [Nat.cast_sum] at t
  refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
  rw [sum_mul]
  exact (sum_le_sum u).trans_eq (by rw [sum_const,nsmul_eq_mul])

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

def BluffFar (j u x : ℕ) :=
  ∃ i ∈ range (u+1), BeforeFloor u (bluffRise j u i) x

lemma bluff_far (p : 0 < B) (v : BluffVisit B) (r : 1 ≤ q)
    (a : u ∈ Ico (875*q) (j-40*q)) (N : ℕ) :
    ((population (BluffFar j u) N).card:ℝ)*2^(25*q) ≤ (j+1:ℝ)*(B*N) := by
  obtain ⟨l,h⟩ := mem_Ico.mp a
  refine (bluff_visit_union (S:=range (u+1))
    (g:=fun i => BeforeFloor u (bluffRise j u i)) (B:=B*N) ?_ (fun _ z => z)).trans ?_
  · intro i e
    exact v q u N r l _ (bluff_far_card (Nat.le_of_lt_succ (mem_range.mp e)) (by omega))
  rw [card_range]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show u+1 ≤ j+1 by omega)) (by positivity)

def BluffMany (q j x : ℕ) :=
  ∃ u ∈ Ico (875*q) (j-40*q), BluffFar j u x

lemma bluff_many (p : 0 < B) (v : BluffVisit B) (r : 1 ≤ q) (j N : ℕ) :
    ((population (BluffMany q j) N).card:ℝ)*2^(25*q) ≤ (j+1:ℝ)^2*(B*N) := by
  refine (bluff_visit_union (S:=Ico (875*q) (j-40*q)) (g:=BluffFar j)
    (fun u h => bluff_far p v r h N) (fun _ z => z)).trans ?_
  rw [Nat.card_Ico,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-40*q-875*q ≤ j+1 by omega))
    (by positivity)

lemma bluff_population (p : 0 < B) (v : BluffVisit B) (r : 1 ≤ q)
    (b : 2000*q ≤ j) (N : ℕ) :
    ((population (BluffHit q j) N).card:ℝ)*2^(25*q) ≤ (1+(j+1:ℝ)^2)*(B*N) := by
  have g : population (BluffHit q j) N ⊆ population (BeforeFloor (j-40*q) (slowSites j)) N ∪
      population (BluffMany q j) N := by
    intro x h
    obtain ⟨a,e|e⟩ := mem_filter.mp h
    · exact mem_union_left _ (mem_filter.mpr ⟨a,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,e⟩)
  have f := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card g).trans (card_union_le ..))
  rw [Nat.cast_add] at f
  refine (mul_le_mul_of_nonneg_right f (by positivity)).trans ?_
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (v q _ N r (by omega) _ (bluff_slow_card b)) (bluff_many p v r j N)

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

lemma bluff_factor (g : j < 2000*(q+1)) :
    1+((j:ℝ)+1)^2 ≤ 4000001 * 2^(2*q) := by
  have a : (q:ℝ)+1 ≤ 2^q := by exact_mod_cast (show q+1 ≤ 2^q from Nat.lt_two_pow_self)
  have f : (j:ℝ)+1 ≤ 2000*((q:ℝ)+1) := by
    exact_mod_cast (show j+1 ≤ 2000*(q+1) by omega)
  have t := pow_le_pow_left₀ (by positivity) (f.trans (mul_le_mul_of_nonneg_left a
    (by norm_num : (0:ℝ) ≤ 2000))) 2
  rw [mul_pow,← pow_mul,Nat.mul_comm q 2] at t
  linarith only [t,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*q)]

lemma bluff_count (p : 0 < B) (v : BluffVisit B) (r : 1 ≤ q)
    (b : 2000*q ≤ j) (g : j < 2000*(q+1)) (N : ℕ) :
    ((population (BluffHit q j) N).card:ℝ)*2^(23*q) ≤ (4000001*B)*N := by
  apply le_of_mul_le_mul_right _ (pow_pos (by norm_num : (0:ℝ) < 2) (2*q))
  rw [mul_assoc,← pow_add,show 23*q+2*q=25*q by omega]
  exact (bluff_population p v r b N).trans ((mul_le_mul_of_nonneg_right
    (bluff_factor g) (by positivity)).trans_eq (by ring))

lemma bluff_mean (p : 0 < B) (v : BluffVisit B) (r : 1 ≤ q)
    (b : 2000*q ≤ j) (g : j < 2000*(q+1)) :
    ∃ ρ : ℝ, Tendsto (positiveStartsFraction (BluffHit q j)) atTop (𝓝 ρ) ∧
      ρ ≤ 4000001*B/2^(23*q) := by
  obtain ⟨ρ,l⟩ := AboveRule.limit (bluff_rule q j)
  refine ⟨ρ,l,le_of_tendsto l ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N h
  rw [← population_rate,div_le_div_iff₀ (by positivity) (by positivity)]
  exact bluff_count p v r b g N

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

noncomputable def bluffMass (j : ℕ) :=
  ∑ y ∈ Ico (2^j) (2^(j+1)), deltaAtom delta_gate y

lemma bluff_interval (l r : ℕ) :
    deltaMass delta_gate (fun y => flag (y ∈ Ico l r)) =
      ∑ y ∈ Ico l r, deltaAtom delta_gate y := by
  rw [delta_discrete _ (delta_flag _)]
  rw [tsum_eq_sum (s:=Ico l r) (fun y e => by rw [flag_no e,zero_mul])]
  exact sum_congr rfl fun y h => by rw [flag_yes h,one_mul]

lemma bluff_transfer (v : 1 ≤ q) (b : 2000*q ≤ j)
    (u : Tendsto (positiveStartsFraction (BluffHit q j)) atTop (𝓝 ρ)) :
    bluffMass j ≤ scale*ρ := by
  let c := delta_region (2^(j+1))
  have a : deltaMass c (fun y => flag (BluffHit q j y)) = scale*ρ :=
    delta_density c (R:=2^(j+1)) (Q:=BluffHit q j)
      (fun x d => bluff_rule q j x (le_of_not_gt (fun e => d (Or.inl e.le))))
      (fun x d => bluff_rule q j x d.le) u
  rw [bluffMass,← bluff_interval,← a,← estuary_nest delta_gate c (fun _ z => Or.inr z)]
  refine delta_mono c (fun x => (flag_bounds _).1) (fun x => ?_) (fun x => (flag_bounds _).2)
  rw [Function.comp_apply]
  by_cases e : deltaSite delta_gate x ∈ Ico (2^j) (2^(j+1))
  · have g := bluff_locate b (bluff_slow (by omega : 150 ≤ j) e (delta_hit delta_gate x))
    rw [flag_yes e,flag_yes g]
  rw [flag_no e]
  exact (flag_bounds _).1

theorem bluff_shell :
    ∃ B : ℝ, 0 < B ∧ ∀ q j : ℕ, 1 ≤ q → 2000*q ≤ j → j < 2000*(q+1) →
      bluffMass j ≤ B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := bluff_visits
  have y := scale_pos
  refine ⟨scale*(4000001*B),by positivity,?_⟩
  intro q j e l r
  obtain ⟨ρ,u,a⟩ := bluff_mean h v e l r
  rw [mul_div_assoc]
  exact (bluff_transfer e l u).trans (mul_le_mul_of_nonneg_left a y.le)

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

noncomputable def bluffPrefix (j : ℕ) :=
  ∑ y ∈ range (2^j), deltaAtom delta_gate y

lemma bluff_group (s : ∀ q j : ℕ, 1 ≤ q → 2000*q ≤ j → j < 2000*(q+1) →
    bluffMass j ≤ B/2^(23*q)) (p : 1 ≤ q) (i : ℕ) (u : i ≤ 2000) :
    bluffPrefix (2000*q+i) ≤ bluffPrefix (2000*q) + i * (B/2^(23*q)) := by
  induction i with
  | zero => simp
  | succ i e =>
    have h := s q (2000*q+i) p (by omega) (by omega)
    have t : bluffPrefix (2000*q+i+1) = bluffPrefix (2000*q+i) + bluffMass (2000*q+i) := by
      exact (sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 2000*q+i ≤ 2000*q+i+1))).symm
    rw [← Nat.add_assoc,t]
    exact (add_le_add (e (by omega)) h).trans_eq (by push_cast;ring)

lemma bluff_step (g : 0 < B) (s : ∀ q j : ℕ, 1 ≤ q → 2000*q ≤ j → j < 2000*(q+1) →
    bluffMass j ≤ B/2^(23*q)) (p : 1 ≤ q) :
    bluffPrefix (2000*(q+1)) + 4000*B/2^(23*(q+1)) ≤
      bluffPrefix (2000*q) + 4000*B/2^(23*q) := by
  have t := bluff_group s p 2000 le_rfl
  rw [← show 2000*(q+1)=2000*q+2000 by omega] at t
  change _ ≤ _ + 2000 * (B/2^(23*q)) at t
  have f : 4000*B/2^(23*(q+1)) ≤ 4000*B/2^(23*q+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [pow_succ] at f
  simp only [div_eq_mul_inv,mul_inv_rev] at t f ⊢
  linarith only [t,f]

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

lemma bluff_iterate (g : 0 < B) (s : ∀ q j : ℕ, 1 ≤ q → 2000*q ≤ j → j < 2000*(q+1) →
    bluffMass j ≤ B/2^(23*q)) (p : 1 ≤ q) (n : ℕ) :
    bluffPrefix (2000*(q+n)) + 4000*B/2^(23*(q+n)) ≤
      bluffPrefix (2000*q) + 4000*B/2^(23*q) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    exact (bluff_step g s (by omega : 1 ≤ q+n)).trans ih

/-- A power tail in the actual stop value, with no hypothesis
on settling after that stop. -/
theorem bluff_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 1 ≤ q →
      scale - (∑ y ∈ range (2^(2000*q)), deltaAtom delta_gate y) ≤ B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := bluff_shell
  refine ⟨4000*B,by positivity,?_⟩
  intro q p
  have a : Tendsto (fun n : ℕ => 2000*(q+n)) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop t] with n l
    omega
  have u : Tendsto (fun n : ℕ => 2^(2000*(q+n))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp a
  rw [← delta_point_total delta_gate,sub_le_iff_le_add']
  refine le_of_tendsto' ((delta_point_sum delta_gate).hasSum.tendsto_sum_nat.comp u) fun n => ?_
  exact (le_add_of_nonneg_right (by positivity)).trans (bluff_iterate h v p n)

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

/-- Retest an arbitrary event on the low stops with any observation
that is invariant until the first low entry. -/
lemma bluff_low {Q : ℕ → Prop} (d : AboveRule (R+1) Q)
    (u : Tendsto (positiveStartsFraction Q) atTop (𝓝 ρ))
    (p : ∀ y ≤ R, P (deltaSite delta_gate y) → Q y) :
    deltaMass delta_gate (fun y => flag (y ≤ R ∧ P y)) ≤ scale*ρ := by
  let c := delta_region R
  let f := (fun y => flag (y ≤ R ∧ P y)) ∘ deltaSite delta_gate
  let g := fun x => flag (Q x)
  have e : deltaMass c g = scale*ρ :=
    delta_density c (R:=R) (Q:=Q)
      (fun x z => d x (lt_of_not_ge (fun v => z (Or.inl v))))
      (fun x z => d x z) u
  rw [← e,← estuary_nest delta_gate c (fun _ z => Or.inr z)]
  rw [estuary_retest c (f:=f) (g:=f ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h]),
      estuary_retest c (f:=g) (g:=g ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h])]
  refine delta_mono c (fun _ => (flag_bounds _).1) (fun x => ?_) (fun _ => (flag_bounds _).2)
  change f (deltaSite c x) ≤ g (deltaSite c x)
  generalize e : deltaSite c x = y
  have a : DeltaRegion R y := e ▸ delta_hit c x
  unfold f g
  rw [Function.comp_apply]
  by_cases b : deltaSite delta_gate y ≤ R ∧ P (deltaSite delta_gate y)
  · have l : y ≤ R := by
      rcases a with v|v
      · exact v
      simpa only [delta_fix delta_gate v] using b.1
    rw [flag_yes b,flag_yes (p y l b.2)]
  rw [flag_no b]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

lemma bluff_error (P : ℕ → Prop) (q R : ℕ) (u : 2^(2000*q) ≤ R+1) :
    deltaMass delta_gate (fun y => flag (P y)) -
      deltaMass delta_gate (fun y => flag (y ≤ R ∧ P y)) ≤
      scale - (∑ y ∈ range (2^(2000*q)), deltaAtom delta_gate y) := by
  let L := 2^(2000*q)
  have f : (∑ y ∈ range L, deltaAtom delta_gate y) =
      deltaMass delta_gate (fun y => flag (y < L)) := by
    have := bluff_interval 0 L
    simpa only [Nat.Ico_zero_eq_range,mem_range] using this.symm
  rw [← delta_linear delta_gate (delta_flag P) (delta_flag (fun y => y ≤ R ∧ P y)),f,
    ← delta_total delta_gate,← delta_linear delta_gate (f:=fun _ => 1)
      (fun _ => by norm_num) (delta_flag (fun y => y < L))]
  have v : ∀ y, 0 ≤ flag (P y)-flag (y ≤ R ∧ P y) := by
    intro y
    by_cases t : y ≤ R ∧ P y
    · rw [flag_yes t,flag_yes t.2,sub_self]
    rw [flag_no t,sub_zero]
    exact (flag_bounds _).1
  refine delta_mono delta_gate v ?_ (fun _ => sub_le_self _ (flag_bounds _).1)
  intro y
  by_cases a : y < L
  · have l : y ≤ R := by unfold L at a;omega
    rw [and_iff_right l,flag_yes a,sub_self,sub_self]
  rw [flag_no a,sub_zero]
  exact (sub_le_self _ (flag_bounds _).1).trans (flag_bounds _).2

theorem bluff_compare :
    ∃ B : ℝ, 0 < B ∧ ∀ q R : ℕ, 1 ≤ q → 2^(2000*q) ≤ R+1 →
    ∀ P Q : ℕ → Prop, AboveRule (R+1) Q → ∀ ρ, Tendsto (positiveStartsFraction Q) atTop (𝓝 ρ) →
    (∀ y ≤ R, P (deltaSite delta_gate y) → Q y) →
      deltaMass delta_gate (fun y => flag (P y)) ≤ scale*ρ + B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := bluff_tail
  refine ⟨B,h,?_⟩
  intro q R p u P Q e ρ t g
  have b := (bluff_error P q R u).trans (v q p)
  exact (sub_le_iff_le_add'.mp b).trans (add_le_add (bluff_low e t g) le_rfl)

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open MovingLanding (entry immediate entry_above)
def BluffReplay (R : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  P (deltaSite delta_gate (entry R x))

lemma bluff_replay (R : ℕ) (P : ℕ → Prop) : AboveRule (R+1) (BluffReplay R P) := by
  intro x v
  rw [BluffReplay,BluffReplay,entry_above v]

lemma bluff_event (P : ℕ → Prop) :
    deltaMass delta_gate (fun x => flag (¬P x)) =
      scale - deltaMass delta_gate (fun x => flag (P x)) := by
  rw [← delta_total delta_gate,← delta_linear delta_gate (f:=fun _ => 1)
    (fun _ => by norm_num) (delta_flag P)]
  congr 1
  funext x
  by_cases a : P x
  · rw [flag_no (not_not.mpr a),flag_yes a,sub_self]
  rw [flag_yes a,flag_no a,sub_zero]

/-- Total variation on arbitrary first-stop events after observing
only the first landing at R, with the blank recorded as zero. -/
theorem bluff_recovery :
    ∃ B : ℝ, 0 < B ∧ ∀ q R : ℕ, 1 ≤ q → 2^(2000*q) ≤ R+1 →
    ∀ P : ℕ → Prop, ∃ ρ : ℝ,
      Tendsto (positiveStartsFraction (BluffReplay R P)) atTop (𝓝 ρ) ∧
      |deltaMass delta_gate (fun y => flag (P y)) - scale*ρ| ≤ B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := bluff_compare
  refine ⟨B,h,?_⟩
  intro q R p u P
  obtain ⟨ρ,t⟩ := AboveRule.limit (bluff_replay R P)
  refine ⟨ρ,t,?_⟩
  have g : deltaMass delta_gate (fun y => flag (P y)) ≤ scale*ρ + B/2^(23*q) :=
    v q R p u P _ (bluff_replay R P) _ t
      (fun y a z => by rwa [BluffReplay,immediate a])
  let Q := fun x => ¬P x
  have r : Tendsto (positiveStartsFraction (BluffReplay R Q)) atTop (𝓝 (1-ρ)) := by
    refine (t.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n a
    change 1-positiveStartsFraction (BluffReplay R P) n =
      positiveStartsFraction (fun x => ¬BluffReplay R P x) n
    exact (eq_sub_of_add_eq (positiveStartsFraction_not_add _ a)).symm
  have e := v q R p u Q _ (bluff_replay R Q) _ r
      (fun y a z => by rwa [BluffReplay,immediate a])
  unfold Q at e
  rw [bluff_event] at e
  rw [abs_le]
  constructor <;> linarith only [e,g]

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

open MovingLanding (entry immediate entry_above)

lemma bluff_seen (g : Settled n x) (t : ℕ) : Settled n (T^[t] x) := by
  induction t with
  | zero => exact g
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have a := settled_next ih
    rwa [Settled,Function.iterate_succ_apply] at a

/-- All delays with no advance at the first stop. -/
theorem bluff_delay :
    ∃ B : ℝ, 0 < B ∧ ∀ q R n : ℕ, 1 ≤ q → 2^(2000*q) ≤ R+1 → ∀ ρ,
    Tendsto (positiveStartsFraction (EstuaryLate R n)) atTop (𝓝 ρ) →
      deltaDelay delta_gate n ≤ scale*ρ + B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := bluff_compare
  refine ⟨B,h,?_⟩
  intro q R n p u ρ a
  rw [← estuary_complement]
  refine v q R p u (fun x => ¬Settled n x) _ (fun _ z => estuary_above z _) _ a ?_
  intro y l b
  rw [EstuaryLate,immediate l]
  exact fun g => b (bluff_seen g _)

end CollatzConjecture.Ceiling.PositiveStopTail

namespace CollatzConjecture.Ceiling.PositiveStopTail
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit ParitySurvivors FirstExitPredecessors
open SquareRootClock (shortcut_affine_bounds)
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

lemma bluff_cut (v : 2^20 ≤ k) :
    1 ≤ Nat.log 2 k/20 ∧ 2^(2000*(Nat.log 2 k/20)) ≤ k^100 + 1 := by
  have g : 20 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) v
  refine ⟨by omega,?_⟩
  have z : 2^(20*(Nat.log 2 k/20)) ≤ k :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le ..)).trans
      (Nat.pow_log_le_self _ (by omega))
  have p := Nat.pow_le_pow_left z 100
  rw [← pow_mul,show 20*(Nat.log 2 k/20)*100=2000*(Nat.log 2 k/20) by omega] at p
  exact p.trans (Nat.le_succ _)

lemma bluff_scale (k : ℕ) :
    (k:ℝ) * 2^(3*(Nat.log 2 k/20)) ≤ 2^20*2^(23*(Nat.log 2 k/20)) := by
  have a : (k:ℝ) ≤ 2^(Nat.log 2 k+1) :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- On the lower landing k^100, even k copies of the error vanish. -/
theorem bluff_hundred :
    ∃ B : ℝ, 0 < B ∧ ∀ k n : ℕ, 2^20 ≤ k → ∀ ρ,
    Tendsto (positiveStartsFraction (EstuaryLate (k^100) n)) atTop (𝓝 ρ) →
      k*(deltaDelay delta_gate n-scale*ρ) ≤ B/2^(3*(Nat.log 2 k/20)) := by
  obtain ⟨B,h,v⟩ := bluff_delay
  refine ⟨2^20*B,by positivity,?_⟩
  intro k n p ρ t
  have f := sub_le_iff_le_add'.mpr (v _ _ n (bluff_cut p).1 (bluff_cut p).2 _ t)
  refine (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (le_of_eq (mul_right_comm ..)) ((mul_le_mul_of_nonneg_right
    (bluff_scale k) h.le).trans_eq (mul_right_comm ..))

end CollatzConjecture.Ceiling.PositiveStopTail
