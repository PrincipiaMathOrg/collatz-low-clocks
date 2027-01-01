import Collatz.Community.Ledger.ComponentContrast
import Collatz.Community.Ledger.PassageCount
import Collatz.Community.Ledger.ParitySurvivors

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
# A single positive distribution for the two-parent test and the delay at 4

For Matthew Hart n-9443a4ec93, especially the conclusion of Part V.
Uses the tilted signed supply of n-bcdadd621a, based on the community
density and trit work by jtsonis and Lech Mazur, the project slow sites
in PassageCount based on Eric Hou's method, and n-9dbcb86095.

Let P include the slow sites and bottom interval, with finite log moment
in the tilted weight. It suffices to have the two properties DeltaGate.
Write a(x) for the first visit to P under the shortcut T, H for the
tilted vertex weight and V for incoming H minus H. Define

  nu(g) = sum_x V(x) g(a(x)) + sum_{x in P} H(x) (g(x)-g(a(Tx))).

* delta_gate, delta_region. Concrete stops exist even after adjoining
  an arbitrary finite initial interval.
* delta_nonnegative, delta_discrete, delta_point_total. Positive weights
  on P of total mass scale = log(4/3)/2 represent nu on all bounded tests.
* delta_visit_sum, delta_matrix. With [0,R] included, each ordinary
  visit density through R is recovered from this one law. R >= max(2K,8)
  gives exactly scale^2 times the ordinary two-parent excess at K.
* delta_decreasing, delta_delay_sum, delta_comparison. The deficit
  scale minus the reciprocal level on T^n x=4 differs in l^1 from
  nu([T^n x outside {1,2}]), a nonnegative decreasing sequence.
* delta_overshoot. Upward excursions above the actual limiting level
  have finite total size. The downward deficit estimate remains open.
-/

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- One moment beyond absolute convergence, in the ternary shell number. -/
lemma delta_price {v : ℝ} (s₀ : 0 ≤ v) (s₁ : v < 1) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*v^n) := by
  have a := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖v‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg s₀];exact s₁)
  simpa only [pow_one,Nat.cast_succ,add_mul,one_mul] using
    a.add (summable_geometric_of_lt_one s₀ s₁)

lemma delta_lift {q : ℕ} (u : 0 < q)
    (v : ∀ i, 0 ≤ w i) (a : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*w n)) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*w (n/q)) := by
  have g := pond_groups a (fun i => mul_nonneg (Nat.cast_nonneg _) (v i)) u
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Nat.cast_nonneg _) (v _))
    (fun i => ?_) (g.mul_left (q:ℝ))
  have b : i+1 ≤ q*(i/q+1) := by
    have := (Nat.div_lt_iff_lt_mul u).mp (Nat.lt_succ_self (i/q))
    rw [mul_comm] at this
    exact this
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (v _)

lemma delta_six :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*(1/((n+1:ℕ):ℝ)^6)) := by
  have s : Summable (fun n : ℕ => 1/(n:ℝ)^5) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine ((summable_nat_add_iff 1).mpr s).congr (fun i => ?_)
  field_simp

lemma delta_weight (v : ∀ x, 0 ≤ f x)
    (a : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*w n))
    (b : ∀ L : ℕ, 1 ≤ L → ∑ x ∈ Ico (3^L) (3^(L+1)), f x ≤ w L) :
    Summable (fun x => (kk x:ℝ)*f x) := by
  refine shell_summable (b:=3) (by decide) _ (fun x => mul_nonneg (Nat.cast_nonneg _) (v x))
    _ a (fun L u => ?_)
  refine le_trans (b:=((L+1:ℕ):ℝ)*∑ x ∈ Ico (3^L) (3^(L+1)), f x) ?_
    (mul_le_mul_of_nonneg_left (b L u) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum (fun x m => le_of_eq ?_)
  obtain ⟨l,r⟩ := mem_Ico.mp m
  rw [kk,shell_kk l r]

lemma delta_mix (a : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*w n)) (α β : ℝ) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ) * (α / ((n+1:ℕ):ℝ)^6 + β*w n)) := by
  refine ((delta_six.mul_left α).add (a.mul_left β)).congr (fun n => ?_)
  ring

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

lemma delta_abs (y : ℕ) : |supply y| ≤ fall y + changeUp y + unitGain y := by
  apply abs_le.mpr
  have g : -supply y ≤ fall y := le_max_left ..
  have h : changeAt y ≤ changeUp y := le_max_left ..
  constructor
  · linarith only [g,changeUp_nonneg y,unitGain_nonneg y]
  linarith only [source_split y,h,fall_nonneg y]

lemma delta_gain (u : 1 ≤ L) :
    ∑ y ∈ Ico (3^L) (3^(L+1)), unitGain y ≤ (9/2:ℝ)*(1/3)^L := by
  obtain ⟨j,rfl⟩ : ∃ j, L = j+1 := ⟨L-1, by omega⟩
  have z : 3^(j+1)-1+1 = (3:ℕ)^(j+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have a := gain_outside (K:=3^(j+1)-1) (L:=j) (N:=3^(j+1+1))
    (by rw [z];exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [z,pow_succ];omega)
  rw [z] at a
  exact a.trans_eq (by rw [pow_succ];ring)

/-- The signed vertex supply has a finite first logarithmic moment. -/
theorem delta_supply : Summable (fun x => (kk x:ℝ)*|supply x|) := by
  obtain ⟨c,h⟩ := some_bound
  refine delta_weight (fun _ => abs_nonneg _)
    (delta_mix (delta_price (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)) (6*c) (9/2)) ?_
  intro L l
  refine (sum_le_sum (fun y _ => delta_abs y)).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add ?_ (delta_gain l)
  exact (add_le_add (shell_fall h L) (shell_up h L)).trans_eq (by ring)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- The project slow sites plus a fixed bottom interval. -/
def DeltaStop (x : ℕ) : Prop :=
  x < 2^150 ∨ ∃ j, x ∈ slowSites j

set_option maxRecDepth 4096 in
lemma delta_time (x : ℕ) :
    ∃ t ≤ 300 * kk x, DeltaStop (T^[t] x) := by
  rcases lt_or_ge x (2^150) with a|a
  · exact ⟨0,Nat.zero_le _,Or.inl a⟩
  have b : x < 2^(2*kk x) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) x).trans_le
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  obtain ⟨t,r,y,i|j⟩ := short_or_slow (by decide : 150 ≤ 150) a b
  · exact ⟨t,by omega,Or.inl (i.1.trans_lt i.2.1)⟩
  obtain ⟨l,m⟩ := j
  unfold slowBand at m
  obtain ⟨k,_,v⟩ := mem_biUnion.mp m
  exact ⟨t,by omega,Or.inr ⟨k,by rw [l.1];exact v⟩⟩

noncomputable def deltaSlice (L : ℕ) :=
  (Ico (3^L) (3^(L+1))).filter DeltaStop

lemma delta_subset (l : 150 ≤ L) :
    deltaSlice L ⊆ slowBand L (2*(L+1)) := by
  intro x m
  obtain ⟨a,b⟩ := mem_filter.mp m
  obtain ⟨g,f⟩ := mem_Ico.mp a
  have h : 2^L ≤ x := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) L).trans g
  have z : x < 2^(2*(L+1)) := by
    rw [pow_mul]
    exact f.trans_le (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  rcases b with u|⟨j,r⟩
  · exact (u.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) l).trans h)).elim
  obtain ⟨w,v⟩ := mem_Ico.mp (mem_filter.mp r).1
  refine mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨?_,?_⟩,r⟩
  · by_contra! e
    exact v.not_ge ((Nat.pow_le_pow_right (by decide) e).trans h)
  by_contra! e
  exact z.not_ge ((Nat.pow_le_pow_right (by decide) e).trans w)

lemma delta_fee (l : 150 ≤ L) :
    targetFee (deltaSlice L) ≤ 310/(2:ℝ)^(6*(L/150)) :=
  (target_smaller (delta_subset l)).trans (slow_total _ _)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

lemma delta_below (m : x ∈ deltaSlice L) : 3^L ≤ x ∧ x < 3^(L+1) :=
  mem_Ico.mp (mem_filter.mp m).1

lemma delta_cover (L : ℕ) : deltaSlice L ⊆ range (3^(L+1)) :=
  fun _ m => mem_range.mpr (delta_below m).2

lemma delta_cap (L : ℕ) :
    ∑ y ∈ deltaSlice L, TaoDensity.H y ≤ 3 := by
  refine le_trans (b:=(∑ y ∈ deltaSlice L, h (L+1) y)/(3:ℝ)^L) ?_ ?_
  · rw [sum_div]
    refine sum_le_sum (fun y m => ?_)
    obtain ⟨l,r⟩ := delta_below m
    rw [TaoDensity.H,kk,shell_kk l r]
    exact div_le_div_of_nonneg_left (h_nonneg ..) (by positivity) (by exact_mod_cast l)
  have v := sum_le_sum_of_subset_of_nonneg (f:=h (L+1)) (delta_cover L)
    (fun _ _ _ => h_nonneg ..)
  rw [h_sum,pow_succ] at v
  rw [div_le_iff₀ (by positivity)]
  exact v.trans_eq (mul_comm ..)

lemma delta_local (o : PondOsc η) (u : 1 ≤ p) (e : p ≤ L+1) :
    ∑ y ∈ deltaSlice L, TaoDensity.H y ≤
      3 * (η/(p:ℝ)^6) + 3^p * targetFee (deltaSlice L) := by
  let a := fun y => |h (L+1) y-h p y|
  have v := (sum_le_sum_of_subset_of_nonneg (f:=a) (delta_cover L)
    (fun _ _ _ => abs_nonneg _)).trans (o _ _ u e)
  have g : (∑ y ∈ deltaSlice L, a y)/(3:ℝ)^L ≤ 3 * (η/(p:ℝ)^6) := by
    rw [div_le_iff₀ (by positivity)]
    exact v.trans_eq (by rw [pow_succ];ring)
  refine le_trans ?_ (add_le_add_left g _)
  rw [targetFee,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun y m => ?_)
  obtain ⟨l,r⟩ := delta_below m
  rw [TaoDensity.H,kk,shell_kk l r,mul_one_div]
  refine le_trans (b:=a y/(y:ℝ)+3^p/(y:ℝ)) ?_
    (add_le_add_left (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by exact_mod_cast l)) _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (by dsimp only [a];linarith only [le_abs_self (h (L+1) y-h p y),h_le p y])
    (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

lemma delta_shrink (n : ℕ) :
    (3:ℝ)^(n+1)*(310/2^(6*n)) ≤ 930*(1/16:ℝ)^n := by
  rw [pow_succ,pow_mul]
  have e : (3:ℝ)^n*3*(310/(2^6)^n) = 930*(3/2^6:ℝ)^n := by
    rw [div_pow];ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

lemma delta_outer (c : 0 < η) (o : PondOsc η) (L : ℕ) :
    ∑ y ∈ deltaSlice L, TaoDensity.H y ≤
       3*η / ((L/150+1:ℕ):ℝ)^6 + 930*(1/16:ℝ)^(L/150) := by
  rcases lt_or_ge L 150 with l|l
  · rw [Nat.div_eq_of_lt l,pow_zero,mul_one]
    exact (delta_cap L).trans (by linarith only
      [show 0 ≤ 3*η / ((0+1:ℕ):ℝ)^6 by positivity])
  refine (delta_local (L:=L) (p:=L/150+1) o (by omega) (by omega)).trans ?_
  rw [← mul_div_assoc]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (delta_fee l) (by positivity)).trans
    (delta_shrink _))

noncomputable def deltaCash (x : ℕ) := flag (DeltaStop x) * TaoDensity.H x

lemma delta_cash_nn (x : ℕ) : 0 ≤ deltaCash x :=
  mul_nonneg (flag_bounds _).1 (H_nonneg _)

/-- The stopped part of the tilted weight has a finite log moment as well. -/
theorem delta_cash : Summable (fun x => (kk x:ℝ)*deltaCash x) := by
  obtain ⟨c,hc,o⟩ := h_osc
  have a := delta_mix (delta_price (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)) (3*c) 930
  refine delta_weight delta_cash_nn (delta_lift (by decide : 0 < 150)
    (fun _ => by positivity) a) ?_
  intro L _
  convert delta_outer hc o L using 1
  rw [deltaSlice,sum_filter]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases m : DeltaStop x
  · rw [deltaCash,flag_yes m,one_mul,ite_eq_left m]
  rw [deltaCash,flag_no m,zero_mul,ite_eq_right m]

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- Any stop with a short deadline and a finite first moment in log height. -/
structure DeltaGate (P : ℕ → Prop) : Prop where
  fast : ∀ x : ℕ, ∃ t ≤ 300 * kk x, P (T^[t] x)
  fee : Summable (fun x => (kk x:ℝ)*(flag (P x) * TaoDensity.H x))

theorem delta_gate : DeltaGate DeltaStop := ⟨delta_time,delta_cash⟩

variable (c : DeltaGate P)

lemma delta_reach (x : ℕ) (u : DeltaGate P) : ∃ t, P (T^[t] x) := by
  obtain ⟨t,_,e⟩ := u.fast x
  exact ⟨t,e⟩

noncomputable def deltaDate (c : DeltaGate P) (x : ℕ) := Nat.find (delta_reach x c)
noncomputable def deltaSite (c : DeltaGate P) (x : ℕ) := T^[deltaDate c x] x

lemma delta_hit (x : ℕ) : P (deltaSite c x) := Nat.find_spec (delta_reach x c)

lemma delta_first (h : P (T^[n] x)) : deltaDate c x ≤ n := Nat.find_min' (delta_reach x c) h

lemma delta_short (x : ℕ) : deltaDate c x ≤ 300 * kk x := by
  obtain ⟨t,l,v⟩ := c.fast x
  exact (delta_first c v).trans l

lemma delta_zero (h : P x) : deltaDate c x = 0 :=
  Nat.eq_zero_of_le_zero (delta_first c (n:=0) h)

lemma delta_fix (h : P x) : deltaSite c x = x := by rw [deltaSite,delta_zero c h];rfl

lemma delta_next (h : ¬ P x) : deltaDate c x = deltaDate c (T x)+1 := by
  have a : deltaDate c x ≤ deltaDate c (T x)+1 :=
    delta_first c (by rw [Function.iterate_succ_apply];exact delta_hit c (T x))
  have b := delta_hit c x
  rw [deltaSite] at b
  cases t : deltaDate c x with
  | zero =>
    rw [t] at b
    exact (h b).elim
  | succ j =>
    rw [t,Function.iterate_succ_apply] at b
    have := delta_first c b
    omega

lemma delta_inherit (h : ¬ P x) : deltaSite c x = deltaSite c (T x) := by
  rw [deltaSite,delta_next c h,Function.iterate_succ_apply,deltaSite]

lemma delta_height (x : ℕ) : kk (T x) ≤ 2*kk x := by
  have a : T x ≤ 2*x := by rw [T];split <;> omega
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 3) x
  have b : T x < 3^(kk x+1) := by rw [pow_succ,kk];omega
  have g : Nat.log 3 (T x) < kk x+1 := by
    rcases Nat.eq_zero_or_pos (T x) with u|u
    · rw [u,show Nat.log 3 0 = 0 by decide];omega
    exact Nat.log_lt_of_lt_pow u.ne' b
  unfold kk at *
  omega

lemma delta_again (x : ℕ) : deltaDate c (T x)+1 ≤ 601 * kk x := by
  have a := delta_short c (T x)
  have b := delta_height x
  have d : 0 < kk x := Nat.succ_pos _
  omega

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- The extra contribution at a stop removes the outgoing transition. -/
noncomputable def deltaMark (P : ℕ → Prop) (x : ℕ) := flag (P x) * TaoDensity.H x

noncomputable def deltaEntry (P : ℕ → Prop) (f : ℕ → ℝ) (x : ℕ) :=
  f x * supply x + (f x - f (T x)) * deltaMark P x

noncomputable def deltaFlux (P : ℕ → Prop) (f : ℕ → ℝ) := ∑' x, deltaEntry P f x

noncomputable def deltaMass (c : DeltaGate P) (f : ℕ → ℝ) :=
  deltaFlux P (f ∘ deltaSite c)

lemma delta_positive (P : ℕ → Prop) (x : ℕ) : 0 ≤ deltaMark P x :=
  mul_nonneg (flag_bounds _).1 (H_nonneg _)

lemma delta_digit (x : ℕ) : (1:ℝ) ≤ kk x := by
  exact_mod_cast (show 1 ≤ kk x by unfold kk;omega)

lemma delta_mark_sum (c : DeltaGate P) : Summable (deltaMark P) :=
  Summable.of_nonneg_of_le (delta_positive P)
    (fun x => le_mul_of_one_le_left (delta_positive P x) (delta_digit x)) c.fee

lemma delta_entry_bound (P : ℕ → Prop) (b : ∀ i, |f i| ≤ 1) (x : ℕ) :
    ‖deltaEntry P f x‖ ≤ |supply x| + 2 * deltaMark P x := by
  rw [Real.norm_eq_abs,deltaEntry]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (delta_positive P x)]
  refine add_le_add (mul_le_of_le_one_left (abs_nonneg _) (b x)) ?_
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith only [b x,b (T x)]))
    (delta_positive P x)

lemma delta_entry_sum (c : DeltaGate P) (b : ∀ i, |f i| ≤ 1) :
    Summable (deltaEntry P f) :=
  Summable.of_norm_bounded (supply_summable.abs.add ((delta_mark_sum c).mul_left 2))
    (delta_entry_bound _ b)

theorem delta_total (c : DeltaGate P) : deltaMass c (fun _ => 1) = scale := by
  simp only [deltaMass,deltaFlux,deltaEntry,Function.comp_apply,one_mul,sub_self,zero_mul,add_zero]
  exact supply_total

lemma delta_linear (c : DeltaGate P) {q : ℕ → ℝ} (a : ∀ x, |f x| ≤ 1)
    (b : ∀ x, |q x| ≤ 1) :
    deltaMass c (fun x => f x-q x) = deltaMass c f - deltaMass c q := by
  rw [deltaMass,deltaMass,deltaMass,deltaFlux,deltaFlux,deltaFlux,
    ← (delta_entry_sum c (f:=f ∘ deltaSite c) (fun _ => a _)).tsum_sub
      (delta_entry_sum c (f:=q ∘ deltaSite c) (fun _ => b _))]
  refine tsum_congr fun x => ?_
  simp only [deltaEntry,Function.comp_apply]
  ring

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

lemma delta_eventual (c : DeltaGate P) {q : ℕ → ℕ → ℝ}
    (b : ∀ i x, |q i x| ≤ 1) (u : ∀ x, ∀ᶠ i in atTop, q i x = f x) :
    Tendsto (fun i => deltaFlux P (q i)) atTop (𝓝 (deltaFlux P f)) := by
  refine tendsto_tsum_of_dominated_convergence
    (supply_summable.abs.add ((delta_mark_sum c).mul_left 2)) ?_
    (Eventually.of_forall (fun i x => delta_entry_bound P (b i) x))
  intro x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [u x,u (T x)] with i v w
  simp only [deltaEntry,v,w]

/-- Cut a test on the first stop by BOTH the date and the stop location. -/
noncomputable def deltaCut (c : DeltaGate P) (f : ℕ → ℝ) (i x : ℕ) :=
  if deltaDate c x ≤ i ∧ deltaSite c x < i then f (deltaSite c x) else 0

variable (c : DeltaGate P)

lemma delta_late (f : ℕ → ℝ) (x : ℕ) :
    ∀ᶠ i in atTop, deltaCut c f i x = (f ∘ deltaSite c) x := by
  filter_upwards [eventually_ge_atTop (deltaDate c x),
    eventually_gt_atTop (deltaSite c x)] with i a b
  rw [deltaCut,ite_eq_left ⟨a,b⟩,Function.comp_apply]

lemma delta_cutoff (f : ℕ → ℝ) (i : ℕ) :
    ∀ x ≥ 2^i*i, deltaCut c f i x = 0 := by
  intro x h
  unfold deltaCut
  split
  · rename_i b
    have d : x ≤ 2^i*deltaSite c x := (lower_clock x (deltaDate c x)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b.1))
    exact ((Nat.mul_lt_mul_of_pos_left b.2 (by positivity : 0 < 2^i)).not_ge (h.trans d)).elim
  rfl

lemma delta_consistent (a : ∀ y, 0 ≤ f y) (i : ℕ) (u : ¬ P x) :
    deltaCut c f i x ≤ deltaCut c f i (T x) := by
  rw [deltaCut,deltaCut,delta_inherit c u,delta_next c u]
  split
  · rename_i b
    rw [ite_eq_left ⟨by omega,b.2⟩]
  split
  · exact a _
  exact le_rfl

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- Only terms on non-stops remain. At an actual stop the reset cancels exactly. -/
lemma delta_edge (P : ℕ → Prop) (a : ∀ x, ¬ P x → f x ≤ f (T x)) (x : ℕ) :
    0 ≤ (f (T x) - f x) * TaoDensity.H x + (f x - f (T x)) * deltaMark P x := by
  by_cases m : P x
  · rw [deltaMark,flag_yes m,one_mul]
    exact le_of_eq (by ring)
  rw [deltaMark,flag_no m,zero_mul,mul_zero,add_zero]
  exact mul_nonneg (sub_nonneg.mpr (a x m)) (H_nonneg x)

lemma delta_compact (P : ℕ → Prop) (v : ∀ x ≥ R, f x = 0)
    (a : ∀ x, ¬ P x → f x ≤ f (T x)) : 0 ≤ deltaFlux P f := by
  have r : R ≤ 2*R := by omega
  have u : ∀ x ≥ 2*R, f (T x) = 0 := by
    intro x h
    have q : x ≤ 2*T x := by simpa using lower_clock x 1
    exact v _ (by omega)
  have e : ∑ x ∈ range (2*R), f x*supply x = ∑ x ∈ range R, f x*supply x := by
    symm
    apply sum_subset (range_mono r)
    intro x _ h
    rw [v x (le_of_not_gt (fun b => h (mem_range.mpr b))),zero_mul]
  have z : deltaFlux P f = ∑ x ∈ range (2*R), deltaEntry P f x := by
    apply tsum_eq_sum
    intro x l
    have m : 2*R ≤ x := le_of_not_gt (fun b => l (mem_range.mpr b))
    rw [deltaEntry,u x m,v x (r.trans m),sub_self,zero_mul,zero_mul,add_zero]
  rw [z]
  unfold deltaEntry
  rw [sum_add_distrib,e,finite_transport v (le_refl _),← sum_add_distrib]
  exact sum_nonneg (fun x _ => delta_edge P a x)

theorem delta_nonnegative (c : DeltaGate P) (a : ∀ y, 0 ≤ f y) (b : ∀ y, f y ≤ 1) :
    0 ≤ deltaMass c f := by
  have k : ∀ i x, |deltaCut c f i x| ≤ 1 := by
    intro i x
    unfold deltaCut
    split
    · rw [abs_of_nonneg (a _)]
      exact b _
    norm_num
  apply ge_of_tendsto (delta_eventual c k (delta_late c f))
  exact Eventually.of_forall fun i =>
    delta_compact P (delta_cutoff c f i) (fun _ u => delta_consistent c a i u)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

lemma delta_bounded {f : ℕ → ℝ} (a : ∀ i, 0 ≤ f i) (b : ∀ i, f i ≤ 1) :
    ∀ x, |f x| ≤ 1 := fun x => by rw [abs_of_nonneg (a _)]; exact b _

lemma delta_flag (Q : ℕ → Prop) (x : ℕ) : |flag (Q x)| ≤ 1 :=
  delta_bounded (f:=fun i => flag (Q i)) (fun _ => (flag_bounds _).1)
    (fun _ => (flag_bounds _).2) x

lemma delta_mono (c : DeltaGate P) {q : ℕ → ℝ} (a : ∀ x, 0 ≤ f x)
    (b : ∀ x, f x ≤ q x) (e : ∀ x, q x ≤ 1) : deltaMass c f ≤ deltaMass c q := by
  have v := delta_nonnegative c (f:=fun x => q x-f x)
    (fun x => sub_nonneg.mpr (b x)) (fun x => (sub_le_self _ (a x)).trans (e x))
  rw [delta_linear c (delta_bounded (fun x => (a x).trans (b x)) e)
    (delta_bounded a (fun x => (b x).trans (e x)))] at v
  exact sub_nonneg.mp v

lemma delta_agree (c : DeltaGate P) {Q : ℕ → Prop}
    (a : ∀ x, ¬ P x → (Q (T x) ↔ Q x)) (x : ℕ) : Q (deltaSite c x) ↔ Q x := by
  suffices h : ∀ t y, deltaDate c y ≤ t → (Q (deltaSite c y) ↔ Q y) from
    h _ _ le_rfl
  intro t
  induction t with
  | zero =>
    intro y h
    rw [deltaSite,Nat.eq_zero_of_le_zero h,Function.iterate_zero_apply]
  | succ t ih =>
    intro y h
    by_cases v : P y
    · rw [delta_fix c v]
    rw [delta_inherit c v]
    rw [delta_next c v] at h
    exact (ih (T y) (by omega)).trans (a y v)

/-- Exact test for every predicate invariant outside a bounded set of stops. -/
theorem delta_density (c : DeltaGate P) {Q : ℕ → Prop}
    (a : ∀ x, ¬ P x → (Q (T x) ↔ Q x))
    (l : ∀ x > R, Q (T x) ↔ Q x)
    (m : Tendsto (positiveStartsFraction Q) atTop (𝓝 ρ)) :
    deltaMass c (fun x => flag (Q x)) = scale*ρ := by
  have z : ∀ x ≥ 2*(R+1), fluxToll Q x = 0 := by
    intro x h
    rw [fluxToll,l _ (by omega),sub_self,zero_mul]
  have k : Summable (fluxToll Q) := summable_of_ne_finset_zero
    (s:=range (2*(R+1))) (fun x t => z x (le_of_not_gt (fun u => t (mem_range.mpr u))))
  have v : (∑' x, fluxToll Q x) = ∑ x ∈ range (2*(R+1)), fluxToll Q x :=
    tsum_eq_sum fun x t => z x (le_of_not_gt (fun u => t (mem_range.mpr u)))
  rw [← eventual_flux l m,← v,signedBill,
    ← (masked_sum supply_summable Q).tsum_sub k,deltaMass,deltaFlux]
  refine tsum_congr fun x => ?_
  simp only [deltaEntry,Function.comp_apply,delta_agree c a,deltaMark,fluxToll]
  by_cases h : P x
  · rw [flag_yes h];ring
  rw [a x h,sub_self,zero_mul,zero_mul,add_zero,sub_zero]

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

def DeltaRegion (R x : ℕ) := x ≤ R ∨ DeltaStop x

/-- Adding any prescribed initial interval to the stop set is harmless. -/
theorem delta_region (R : ℕ) : DeltaGate (DeltaRegion R) where
  fast x := by
    obtain ⟨t,l,v⟩ := delta_time x
    exact ⟨t,l,Or.inr v⟩
  fee := by
    apply (summable_nat_add_iff (R+1)).mp
    refine ((summable_nat_add_iff (R+1)).mpr delta_cash).congr (fun i => ?_)
    have e : DeltaRegion R (i+(R+1)) ↔ DeltaStop (i+(R+1)) :=
      or_iff_right (by omega)
    simp only [deltaCash,e]

lemma delta_tail (a : x ≠ z) : reachesTarget z (collatzStep x) ↔ reachesTarget z x := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,by rw [Function.iterate_succ_apply];exact h⟩
  rintro ⟨_|n,h⟩
  · exact (a h).elim
  exact ⟨n,by rw [Function.iterate_succ_apply] at h;exact h⟩

lemma delta_skip (a : z < x) : reachesTarget z (T x) ↔ reachesTarget z x := by
  rw [← delta_tail a.ne']
  by_cases b : Even x
  · rw [T,collatzStep,ite_eq_left b,ite_eq_left b]
  have e : collatzStep x = 3*x+1 := by rw [collatzStep,ite_eq_right b]
  have u : T x = collatzStep (collatzStep x) := by
    rw [T,ite_eq_right b,e,collatzStep,ite_eq_left (show Even (3*x+1) by
      rw [Nat.even_iff] at b ⊢
      omega)]
  rw [u,delta_tail (show collatzStep x ≠ z by omega)]

noncomputable def deltaVisit (R z : ℕ) :=
  deltaMass (delta_region R) (fun x => flag (reachesTarget z x))

/-- The same positive law reproduces every ordinary visiting density through R. -/
theorem delta_visit (p : DensityList f) (h : z ≤ R) : deltaVisit R z = scale*f z :=
  delta_density (delta_region R) (Q:=reachesTarget z) (R:=z)
    (fun _ a => delta_skip (h.trans_lt (lt_of_not_ge (fun e => a (Or.inl e)))))
    (fun _ a => delta_skip a) (p z)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

lemma delta_balance (p : DensityList f) (z : ℕ) (h : 2*z ≤ R) :
    targetBalance (deltaVisit R) z = scale^2 * targetBalance f z := by
  rw [targetBalance,targetBalance,delta_visit p (show z ≤ R by omega),mul_pow,mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl fun x m => ?_
  have t := mem_range.mp (mem_filter.mp m).1
  rw [delta_visit p (show x ≤ R by omega), mul_pow]

/-- With the stops through 2K and 8 included, the two-parent test is unchanged
apart from its common positive factor. -/
theorem delta_matrix (p : DensityList f) (h : 2*K ≤ R) (u : 8 ≤ R) :
    targetExcess K (deltaVisit R) = scale^2 * targetExcess K f := by
  rw [targetExcess,targetExcess,delta_visit p u,mul_pow,mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl (fun z m => ?_)
  have t := mem_range.mp (mem_of_mem_erase m)
  rw [delta_balance p z (by omega : 2*z ≤ R),abs_mul,abs_of_nonneg (sq_nonneg _)]

theorem delta_test :
    (∀ K : ℕ, targetExcess K (deltaVisit (max (2*K) 8)) ≤ 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  rw [← target_test p]
  refine forall_congr' (fun K => ?_)
  rw [delta_matrix p (le_max_left ..) (le_max_right ..),
    ← mul_zero (scale^2),mul_le_mul_iff_right₀ (pow_pos scale_pos _),targetExcess,sub_nonpos]

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

noncomputable def deltaAtom (c : DeltaGate P) (y : ℕ) :=
  deltaMass c (fun x => flag (x=y))

variable (c : DeltaGate P)

lemma delta_atom_nn (y : ℕ) : 0 ≤ deltaAtom c y :=
  delta_nonnegative c (f:=fun x => flag (x=y)) (fun _ => (flag_bounds _).1)
    (fun _ => (flag_bounds _).2)

lemma delta_atom_off (h : ¬ P y) : deltaAtom c y = 0 := by
  have v (x : ℕ) : deltaSite c x ≠ y := fun e => h (e ▸ delta_hit c x)
  simp only [deltaAtom,deltaMass,deltaFlux,deltaEntry,Function.comp_apply,
    flag_no (v _),sub_self,zero_mul,add_zero,tsum_zero]

lemma delta_scale (α : ℝ) (f : ℕ → ℝ) :
    deltaMass c (fun x => α*f x) = α*deltaMass c f := by
  rw [deltaMass,deltaMass,deltaFlux,deltaFlux,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [deltaEntry,Function.comp_apply]
  ring

noncomputable def deltaHead (f : ℕ → ℝ) (n x : ℕ) :=
  if x < n then f x else 0

lemma delta_head_bound (a : ∀ i, |f i| ≤ 1) (n x : ℕ) :
    |deltaHead f n x| ≤ 1 := by
  rw [deltaHead]
  split
  · exact a x
  norm_num

lemma delta_point (a : ∀ i, |f i| ≤ 1) (n : ℕ) :
    deltaMass c (deltaHead f (n+1)) - deltaMass c (deltaHead f n) =
      f n * deltaAtom c n := by
  rw [← delta_linear c (delta_head_bound a _) (delta_head_bound a _),
    deltaAtom,← delta_scale]
  apply congrArg (deltaMass c)
  funext x
  by_cases h : x=n
  · subst x
    rw [flag_yes rfl,mul_one,deltaHead,deltaHead,ite_eq_left (Nat.lt_succ_self _),
      ite_eq_right (lt_irrefl _),sub_zero]
  simp only [flag_no h,mul_zero,deltaHead,show x < n+1 ↔ x < n by omega,sub_self]

theorem delta_finite (a : ∀ i, |f i| ≤ 1) (n : ℕ) :
    ∑ y ∈ range n, f y*deltaAtom c y = deltaMass c (deltaHead f n) := by
  simp_rw [← delta_point c a]
  rw [sum_range_sub (fun i => deltaMass c (deltaHead f i))]
  have z : deltaMass c (deltaHead f 0) = 0 := by
    simp [deltaHead,deltaMass,deltaFlux,deltaEntry]
  rw [z,sub_zero]

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

variable (c : DeltaGate P)

lemma delta_point_sum : Summable (deltaAtom c) := by
  apply summable_of_sum_range_le (c:=scale) (delta_atom_nn c)
  intro n
  have g := delta_finite c (f:=fun _ => 1) (fun _ => by norm_num) n
  simp only [one_mul] at g
  rw [g,← delta_total c]
  apply delta_mono c
  · intro x
    unfold deltaHead
    split <;> norm_num
  · intro x
    unfold deltaHead
    split <;> norm_num
  exact fun _ => le_rfl

/-- Countable representation for all bounded tests. -/
theorem delta_discrete (a : ∀ i, |f i| ≤ 1) :
    deltaMass c f = ∑' y, f y * deltaAtom c y := by
  have g : Summable (fun y => f y*deltaAtom c y) := by
    refine Summable.of_norm_bounded (delta_point_sum c) (fun i => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (delta_atom_nn c _)]
    exact mul_le_of_le_one_left (delta_atom_nn c _) (a _)
  have t : Tendsto (fun n => deltaMass c (deltaHead f n)) atTop (𝓝 (deltaMass c f)) := by
    refine delta_eventual c (q:=fun n => deltaHead f n ∘ deltaSite c)
      (fun i _ => delta_head_bound a i _) ?_
    intro x
    filter_upwards [eventually_gt_atTop (deltaSite c x)] with i v
    rw [Function.comp_apply,Function.comp_apply,deltaHead,ite_eq_left v]
  exact tendsto_nhds_unique (t.congr (fun n => (delta_finite c a n).symm))
    g.hasSum.tendsto_sum_nat

theorem delta_point_total : ∑' y, deltaAtom c y = scale := by
  have g := delta_discrete c (f:=fun _ => 1) (fun _ => by norm_num)
  simpa only [one_mul,delta_total] using g.symm

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- A displacement of n dates costs at most n, over all observations. -/
noncomputable def deltaSeen (i x : ℕ) := flag (Settled i x)

lemma delta_move (n x M : ℕ) :
    ∑ i ∈ range M, |deltaSeen i (T^[n] x)-deltaSeen i x| ≤ (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e (i : ℕ) :
        |deltaSeen i (T^[n+1] x) - deltaSeen i x| ≤
          flag (InLevel i (T^[n] x)) + |deltaSeen i (T^[n] x)-deltaSeen i x| := by
      refine (abs_sub_le _ (deltaSeen i (T^[n] x)) _).trans ?_
      rw [Function.iterate_succ_apply',deltaSeen,deltaSeen,settled_delta,
        abs_of_nonneg (flag_bounds _).1]
    refine (sum_le_sum (fun i _ => e i)).trans ?_
    rw [sum_add_distrib,Nat.cast_succ,add_comm]
    exact add_le_add ih (lake_single _ M)

lemma delta_shift (c : DeltaGate P) (x M : ℕ) :
    ∑ i ∈ range M, |deltaSeen i (deltaSite c x) - deltaSeen i x| ≤ 300 * (kk x:ℝ) :=
  (delta_move (deltaDate c x) x M).trans (by exact_mod_cast delta_short c x)

lemma delta_shift_next (c : DeltaGate P) (a : P x) (M : ℕ) :
    ∑ i ∈ range M, |deltaSeen i (deltaSite c x) - deltaSeen i (deltaSite c (T x))| ≤
      601 * (kk x:ℝ) := by
  have v : deltaSite c (T x) = T^[deltaDate c (T x)+1] x := by
    rw [deltaSite,Function.iterate_succ_apply]
  rw [delta_fix c a,v]
  simp_rw [abs_sub_comm (deltaSeen _ x)]
  exact (delta_move _ _ _).trans (by exact_mod_cast delta_again c x)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

noncomputable def deltaExpense (c : DeltaGate P) (i x : ℕ) :=
  deltaEntry P (deltaSeen i ∘ deltaSite c) x - deltaSeen i x * supply x

noncomputable def deltaBudget (P : ℕ → Prop) (x : ℕ) :=
  300 * ((kk x:ℝ) * |supply x|) + 601 * ((kk x:ℝ) * deltaMark P x)

variable (c : DeltaGate P)

include c in
lemma delta_budget : Summable (deltaBudget P) :=
  (delta_supply.mul_left 300).add (c.fee.mul_left 601)

lemma delta_expense_sum (i : ℕ) : Summable (deltaExpense c i) :=
  (delta_entry_sum c (f:=deltaSeen i ∘ deltaSite c)
    (fun _ => delta_flag (Settled i) _)).sub (masked_sum supply_summable (Settled i))

lemma delta_pay (x i : ℕ) : ‖deltaExpense c i x‖ ≤
    |deltaSeen i (deltaSite c x) - deltaSeen i x| * |supply x| +
    |deltaSeen i (deltaSite c x) - deltaSeen i (deltaSite c (T x))| * deltaMark P x := by
  rw [Real.norm_eq_abs,deltaExpense,deltaEntry,Function.comp_apply,Function.comp_apply,
    add_sub_right_comm,← sub_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (delta_positive P x)]

lemma delta_pay_all (N x : ℕ) :
    ∑ i ∈ range N, ‖deltaExpense c i x‖ ≤ deltaBudget P x := by
  refine (sum_le_sum (fun i _ => delta_pay c x i)).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,deltaBudget,← mul_assoc,← mul_assoc 601]
  refine add_le_add (mul_le_mul_of_nonneg_right (delta_shift c x N) (abs_nonneg _)) ?_
  by_cases a : P x
  · exact mul_le_mul_of_nonneg_right (delta_shift_next c a N) (delta_positive P _)
  rw [deltaMark,flag_no a,zero_mul,mul_zero,mul_zero]

lemma delta_expenses : Summable (fun i => ∑' x, ‖deltaExpense c i x‖) := by
  refine summable_of_sum_range_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
    (c:=∑' x, deltaBudget P x) fun N => ?_
  have h (i : ℕ) (_ : i ∈ range N) : Summable (fun x => ‖deltaExpense c i x‖) :=
    (delta_expense_sum c i).norm
  rw [← Summable.tsum_finsetSum h]
  exact (summable_sum h).tsum_le_tsum (delta_pay_all c N) (delta_budget c)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- A nonnegative tail counting delays and permanent misses at the same stop. -/
noncomputable def deltaDelay (c : DeltaGate P) (n : ℕ) :=
  scale - deltaMass c (deltaSeen n)

variable (c : DeltaGate P)

theorem delta_decreasing : Antitone (deltaDelay c) := by
  apply antitone_nat_of_succ_le
  intro i
  apply sub_le_sub_left
  refine delta_mono c (fun _ => (flag_bounds _).1) (fun x => ?_) (fun _ => (flag_bounds _).2)
  exact sub_nonneg.mp ((flag_bounds (InLevel i x)).1.trans_eq (settled_jump i x).symm)

theorem delta_tail_nn (n : ℕ) : 0 ≤ deltaDelay c n := by
  rw [deltaDelay,← delta_total c,sub_nonneg]
  exact delta_mono c (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2) (fun _ => le_rfl)

theorem delta_delay_sum (n : ℕ) :
    deltaDelay c n = ∑' x, flag (¬ Settled n x) * deltaAtom c x := by
  rw [deltaDelay,← delta_total c,← delta_linear c (f:=fun _ => 1) (q:=deltaSeen n) (fun _ => by norm_num)
    (delta_flag (Settled n))]
  have e : (fun x => 1-deltaSeen n x) = fun x => flag (¬ Settled n x) := by
    funext x
    unfold deltaSeen
    by_cases v : Settled n x
    · rw [flag_yes v,flag_no (not_not.mpr v),sub_self]
    rw [flag_no v,flag_yes v,sub_zero]
  rw [e]
  exact delta_discrete c (delta_flag _)

theorem delta_tilted : Summable (fun n => scale-fourthLevel n-deltaDelay c n) := by
  refine Summable.of_norm_bounded (delta_expenses c) (fun i => ?_)
  have g : ∑' x, deltaExpense c i x =
      scale-fourthLevel i-deltaDelay c i := by
    rw [deltaDelay,level_sum,sub_sub_sub_cancel_left,deltaMass,deltaFlux]
    exact (Summable.tsum_sub (delta_entry_sum c (f:=deltaSeen i ∘ deltaSite c)
      (fun _ => delta_flag (Settled i) _)) (masked_sum supply_summable (Settled i)))
  rw [← g]
  exact norm_tsum_le_tsum_norm (delta_expense_sum c i).norm

/-- Matthew Hart's delay comparison at 4 with the project slow sites and
a measure computed from signed tilted supply. The levels themselves are unweighted
apart from the reciprocal 1/x. -/
theorem delta_comparison : Summable (fun n => scale-lakeLevel n-deltaDelay c n) := by
  refine ((delta_tilted c).add lake_absolute).congr (fun i => ?_)
  ring

theorem delta_limit (p : DensityList f) :
    Tendsto (deltaDelay c) atTop (𝓝 (scale*(1-f 1))) := by
  have v := ((lake_limit (p 1)).const_sub scale).sub (delta_comparison c).tendsto_atTop_zero
  rw [sub_zero,show scale-scale*f 1=scale*(1-f 1) by ring] at v
  exact v.congr (fun _ => sub_sub_cancel ..)

end CollatzConjecture.Ceiling.PositiveStopLaw

namespace CollatzConjecture.Ceiling.PositiveStopLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux ComponentContrast PassageCount IntegerEntryTrace HarmonicParity ParitySurvivors
open Fork FirstExitPredecessors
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

/-- The probability of a permanent miss is present at every finite date. -/
theorem delta_missing (c : DeltaGate P) (p : DensityList f) (n : ℕ) :
    scale*(1-f 1) ≤ deltaDelay c n := by
  refine le_of_tendsto (delta_limit c p) ?_
  filter_upwards [eventually_ge_atTop n] with i a
  exact delta_decreasing c a

/-- All upward excursions above the actual limiting level have finite total size. -/
theorem delta_overshoot (p : DensityList f) :
    Summable (fun n => max (lakeLevel n - scale*f 1) 0) := by
  refine Summable.of_nonneg_of_le (fun _ => le_max_right ..) (fun n => ?_)
    (delta_comparison delta_gate).abs
  refine max_le ?_ (abs_nonneg _)
  exact le_trans (b:=-(scale-lakeLevel n-deltaDelay delta_gate n))
    (by linarith only [delta_missing delta_gate p n]) (neg_le_abs _)

theorem delta_visit_sum (p : DensityList f) (h : z ≤ R) :
    (∑' x, flag (reachesTarget z x) * deltaAtom (delta_region R) x) = scale*f z :=
  (delta_discrete (delta_region R) (delta_flag (reachesTarget z))).symm.trans (delta_visit p h)

end CollatzConjecture.Ceiling.PositiveStopLaw
