import Collatz.Community.Ledger.SelectedLandingRates
import Collatz.Community.Ledger.UniformPassagePower
import Collatz.Community.Ledger.SelectedScoreAtFour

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
# Absolute comparison of all post-entry delays with the reciprocal levels at 4

For Matthew Hart n-9443a4ec93, Anton Shakov n-a9bd8a5d1a and
Ryan Sandford n-00a7c0ba54. Uses the trit and density modules by
jtsonis based on work by Lech Mazur, Eric Hou's slow sites, the
positive stop law, nesting in SelectedLandingRates and the uniform
record exception in UniformPassagePower.

Let rho_R(n) be the density of starts whose first landing at or below
R is still outside {1,2} after n more shortcuts, counting missing
entries as survivors. Let H_n be the reciprocal sum on T^n x=4.

* strait_moment. The positive law has finite first moment in log height.
* strait_compare. Observing each stop y 300 kk(y) steps later changes
  the delay sequence by an absolutely summable amount.
* strait_lower. The adjusted delay at n is at most scale*rho_R(n)
  plus O(2^(-5 floor(k/350))) whenever 2^k <= R+1. The proof charges
  one simultaneous restart exception across all observed heights.
* strait_gap. The sum through n<M of |scale-H_n-scale*rho_R(n)| is
  at most C + 300 scale kk(R) + B M/2^(5 floor(k/350)).

The result includes permanent misses. It does not bound the reciprocal
deficit or provide a lower estimate after arbitrary further selections.
-/

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

/-- The accounting length of a project stop grows at most linearly on the
path up to first arrival. This statement includes the input zero. -/
lemma strait_step (x : ℕ) : kk (T x) ≤ kk x + 1 := by
  have a : T x ≤ 2*x := by rw [T];split <;> omega
  have e : x < 3^kk x := Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
  have g : T x < 3^(kk x+1) := by rw [pow_succ];omega
  rcases Nat.eq_zero_or_pos (T x) with h|h
  · rw [h,show kk 0 = 1 by decide];omega
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow h.ne' g)

lemma strait_path (x n : ℕ) : kk (T^[n] x) ≤ kk x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (strait_step _).trans (by omega)

lemma strait_length (c : DeltaGate P) (x : ℕ) :
    kk (deltaSite c x) ≤ 301*kk x :=
  (strait_path _ _).trans (by have := delta_short c x;omega)

lemma strait_single (c : DeltaGate P) (x y : ℕ) :
    deltaEntry P ((fun z => flag (z=y)) ∘ deltaSite c) x ≤
    flag (deltaSite c x = y) * (|supply x|+deltaMark P x) := by
  simp only [deltaEntry,Function.comp_apply,mul_add,sub_mul]
  have h := mul_le_mul_of_nonneg_left (le_abs_self (supply x))
    (flag_bounds (deltaSite c x=y)).1
  have v := mul_nonneg (flag_bounds (deltaSite c (T x)=y)).1 (delta_positive P x)
  linarith only [h,v]

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

lemma strait_fee (c : DeltaGate P) (x N : ℕ) :
    ∑ y ∈ range N, (kk y:ℝ) * deltaEntry P ((fun z => flag (z=y)) ∘ deltaSite c) x ≤
    301*((kk x:ℝ)*|supply x|+(kk x:ℝ)*deltaMark P x) := by
  let z := deltaSite c x
  have g : (kk z:ℝ) ≤ 301*kk x := by exact_mod_cast strait_length c x
  let r := |supply x|+deltaMark P x
  have h : 0 ≤ r := add_nonneg (abs_nonneg _) (delta_positive _ _)
  have w (y : ℕ) : (kk y:ℝ)*deltaEntry P ((fun u => flag (u=y)) ∘ deltaSite c) x ≤
      if z=y then (kk z:ℝ)*r else 0 := by
    refine (mul_le_mul_of_nonneg_left (strait_single c x y) (Nat.cast_nonneg _)).trans ?_
    by_cases v : z=y
    · rw [flag_yes v,one_mul,ite_eq_left v,← v]
    rw [flag_no v,zero_mul,mul_zero,ite_eq_right v]
  refine (sum_le_sum (fun y _ => w y)).trans ?_
  rw [sum_ite_eq,← mul_add,← mul_assoc]
  split
  · exact mul_le_mul_of_nonneg_right g h
  exact mul_nonneg (by positivity) h

/-- Finite first moment in logarithmic height at any admissible stop. -/
theorem strait_moment (c : DeltaGate P) :
    Summable (fun y => (kk y:ℝ) * deltaAtom c y) := by
  have q : Summable (fun x => 301*((kk x:ℝ)*|supply x|+(kk x:ℝ)*deltaMark P x)) :=
    (delta_supply.add c.fee).mul_left _
  apply summable_of_sum_range_le (fun y =>
    mul_nonneg (Nat.cast_nonneg _) (delta_atom_nn c y)) (c:=∑' x,
    301*((kk x:ℝ)*|supply x|+(kk x:ℝ)*deltaMark P x))
  intro N
  have u (y : ℕ) (_ : y ∈ range N) : Summable (fun x =>
      (kk y:ℝ)*deltaEntry P ((fun z => flag (z=y)) ∘ deltaSite c) x) :=
    (delta_entry_sum c (f:=(fun z => flag (z=y)) ∘ deltaSite c)
      (fun x => delta_flag _ _)).mul_left _
  refine le_trans ?_ ((summable_sum u).tsum_le_tsum (fun x => strait_fee c x N) q)
  rw [Summable.tsum_finsetSum u]
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  rw [tsum_mul_left]
  rfl

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

/-- Use a separate allowance for each stop, chosen from its own height. -/
def StraitLate (n x : ℕ) := ¬Settled (n+300*kk x) x

noncomputable def straitDelay (c : DeltaGate P) (n : ℕ) :=
  deltaMass c (fun x => flag (StraitLate n x))

noncomputable def straitChange (c : DeltaGate P) (n y : ℕ) :=
  (deltaSeen n (T^[300*kk y] y) - deltaSeen n y)*deltaAtom c y

variable (c : DeltaGate P)

lemma strait_line (n y : ℕ) :
    straitChange c n y = flag (¬ Settled n y)*deltaAtom c y -
      flag (StraitLate n y)*deltaAtom c y := by
  have v : Settled n (T^[300*kk y] y) ↔ Settled (n+300*kk y) y := by
    simp only [Settled,Function.iterate_add_apply]
  have e (p : Prop) : flag (¬p) = 1 - flag p := by
    by_cases h : p
    · rw [flag_no (not_not.mpr h),flag_yes h,sub_self]
    rw [flag_yes h,flag_no h,sub_zero]
  simp only [straitChange,deltaSeen,StraitLate,v,e]
  ring

lemma strait_item (Q : ℕ → Prop) : Summable (fun y => flag (Q y)*deltaAtom c y) := by
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (flag_bounds _).1 (delta_atom_nn c y))
    (fun y => ?_) (delta_point_sum c)
  exact mul_le_of_le_one_left (delta_atom_nn c _) (flag_bounds _).2

lemma strait_sum (n : ℕ) : Summable (straitChange c n) := by
  simp_rw [funext (strait_line c n)]
  exact (strait_item c _).sub (strait_item c _)

lemma strait_cost (y M : ℕ) :
    ∑ n ∈ range M, ‖straitChange c n y‖ ≤ 300*((kk y:ℝ)*deltaAtom c y) := by
  simp only [straitChange,Real.norm_eq_abs,abs_mul,abs_of_nonneg (delta_atom_nn c y)]
  rw [← sum_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (delta_atom_nn c y)
  simpa using delta_move (300*kk y) y M

/-- The extra observation time is absolutely summable in the delay sequence. -/
theorem strait_change : Summable (fun n => deltaDelay c n - straitDelay c n) := by
  have g : Summable (fun n => ∑' y, ‖straitChange c n y‖) := by
    refine summable_of_sum_range_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (c:=∑' y, 300*((kk y:ℝ)*deltaAtom c y)) fun N => ?_
    have h (i : ℕ) (_ : i ∈ range N) : Summable (fun y => ‖straitChange c i y‖) :=
      (strait_sum c i).norm
    rw [← Summable.tsum_finsetSum h]
    exact (summable_sum h).tsum_le_tsum (fun y => strait_cost c y N) ((strait_moment c).mul_left 300)
  refine Summable.of_norm_bounded g (fun n => ?_)
  have e : ∑' y, straitChange c n y = deltaDelay c n - straitDelay c n := by
    simp_rw [strait_line]
    rw [straitDelay,delta_delay_sum,delta_discrete c (delta_flag (StraitLate n))]
    exact (strait_item c _).tsum_sub (strait_item c _)
  rw [← e]
  exact norm_tsum_le_tsum_norm (strait_sum c n).norm

theorem strait_compare :
    Summable (fun n => scale-lakeLevel n-straitDelay c n) := by
  refine ((delta_comparison c).add (strait_change c)).congr (fun n => ?_)
  ring

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

/-- The record before the chosen position is enough. Its first landing
need not be the chosen position. -/
lemma strait_record (s : ℕ) (u : 2^k ≤ R+1) (g : ¬SlowRestart k x) :
    ∃ t ≤ s + 300*kk (T^[s] x), T^[t] x ≤ R := by
  let L := 2*kk (T^[s] x)
  have w : T^[s] x < 2^L := by
    rw [show L=2*kk (T^[s] x) from rfl,pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).trans_le
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  have d : ∃ t ≤ s, ∃ y, DropsBelow (2^L) t x y := by
    rcases lt_or_ge x (2^L) with h|h
    · exact ⟨0,Nat.zero_le _,x,rfl,h,fun _ e => by omega⟩
    obtain ⟨t,a,y,e,_⟩ := drops_first h (D:=s) ⟨s,le_rfl,w⟩
    exact ⟨t,a,y,e⟩
  obtain ⟨t,a,y,e⟩ := d
  have v : ¬ LateThrough k L y := fun m => g ⟨L,t,y,e,m⟩
  unfold LateThrough at v
  push Not at v
  obtain ⟨i,p,b⟩ := v
  refine ⟨i+t,by unfold L at p;omega,?_⟩
  rw [Function.iterate_add_apply,e.1]
  omega

lemma strait_settled (s : ℕ) (u : 2^k ≤ R+1) (g : ¬SlowRestart k x)
    (a : Settled n (entry R x)) : ¬StraitLate n (T^[s] x) := by
  obtain ⟨t,l,v⟩ := strait_record s u g
  have e : ∃ i, T^[i] x ≤ R := ⟨t,v⟩
  have b := (Nat.find_min' e v).trans l
  rw [entry,dite_eq_left e] at a
  have z : Settled (n + Nat.find e) x := by
    simpa only [Settled,Function.iterate_add_apply] using a
  have h := estuary_future z
    (show n+Nat.find e ≤ n+300*kk (T^[s] x)+s by omega)
  refine not_not.mpr ?_
  simpa only [Settled,Function.iterate_add_apply] using h

/-- Read the desired stop mark at a first entry far above R. -/
def StraitRead (W n x : ℕ) := StraitLate n (deltaSite delta_gate (entry W x))

lemma strait_stable (W n : ℕ) : AboveRule (W+1) (StraitRead W n) := by
  intro x v
  rw [StraitRead,StraitRead,entry_above v]

lemma strait_bad {W : ℕ} (l : R ≤ W) (u : 2^k ≤ R+1) (e : StraitRead W n x) :
    EstuaryLate R n x ∨ SlowRestart k x := by
  by_cases g : SlowRestart k x
  · exact Or.inr g
  obtain ⟨t,_,a⟩ := strait_record 0 u g
  have h : ∃ i, T^[i] x ≤ W := ⟨t,a.trans l⟩
  rw [StraitRead,deltaSite,entry,dite_eq_left h,← Function.iterate_add_apply] at e
  exact Or.inl (fun r => strait_settled _ u g r e)

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

lemma strait_dominance (a : ∀ x, P x → EstuaryLate R n x ∨ SlowRestart k x)
    (b : ∀ N : ℕ, ((population (SlowRestart k) N).card : ℝ)*2^(5*(k/350)) ≤ B*N)
    (v : Tendsto (positiveStartsFraction P) atTop (𝓝 X))
    (p : Tendsto (positiveStartsFraction (EstuaryLate R n)) atTop (𝓝 ρ)) :
    X ≤ ρ + B/2^(5*(k/350)) := by
  refine le_of_tendsto_of_tendsto v (p.add_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with N h
  have g : population P N ⊆ population (EstuaryLate R n) N ∪ population (SlowRestart k) N := by
    intro x m
    obtain ⟨e,f⟩ := mem_filter.mp m
    rcases a x f with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨e,u⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨e,u⟩)
  have w := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card g).trans (card_union_le _ _))
  rw [Nat.cast_add] at w
  have c : ((population (SlowRestart k) N).card : ℝ)/N ≤ B/2^(5*(k/350)) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (b N)
  simp only [← population_rate]
  exact (div_le_div_of_nonneg_right w (by positivity)).trans
    ((add_div ..).le.trans (add_le_add le_rfl c))

open MovingLanding (entry immediate entry_above)

/-- At height W, mass placed at higher stops contributes nothing
to the truncated test. At all other sites the test agrees with
that obtained from the moving first entry. -/
lemma strait_cut (u : Tendsto (positiveStartsFraction (StraitRead L n)) atTop (𝓝 X)) :
    deltaMass delta_gate (deltaHead (fun x => flag (StraitLate n x)) (L+1)) ≤
      scale*X := by
  let c := delta_region L
  let f := deltaHead (fun x => flag (StraitLate n x)) (L+1) ∘ deltaSite delta_gate
  let g := fun x => flag (StraitRead L n x)
  have e : deltaMass c g = scale*X :=
    delta_density c (R:=L) (Q:=StraitRead L n)
      (fun x d => strait_stable L n x (lt_of_not_ge (fun v => d (Or.inl v))))
      (fun x d => strait_stable L n x d) u
  rw [← e,← estuary_nest delta_gate c (fun _ z => Or.inr z)]
  rw [estuary_retest c (f:=f) (g:=f ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h]),
      estuary_retest c (f:=g) (g:=g ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h])]
  refine delta_mono c (fun x => ?_) (fun x => ?_) (fun _ => (flag_bounds _).2)
  · change 0 ≤ f (deltaSite c x)
    unfold f
    rw [Function.comp_apply,deltaHead]
    split
    · exact (flag_bounds _).1
    exact le_rfl
  change f (deltaSite c x) ≤ g (deltaSite c x)
  generalize e : deltaSite c x = y
  have p : DeltaRegion L y := e ▸ delta_hit c x
  unfold f g
  rw [Function.comp_apply,deltaHead]
  rcases le_or_gt y L with v|v
  · rw [StraitRead,immediate v]
    split
    · exact le_rfl
    exact (flag_bounds _).1
  rw [delta_fix delta_gate (p.resolve_left v.not_ge),ite_eq_right (not_lt.mpr v)]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

/-- A reverse comparison which charges unusually long descents to a
single restart exception, independently of the size and date of the
fixed project stop. -/
theorem strait_lower :
    ∃ B : ℝ, 0 < B ∧ ∀ k R n : ℕ, 2^k ≤ R+1 → ∀ ρ,
    Tendsto (positiveStartsFraction (EstuaryLate R n)) atTop (𝓝 ρ) →
    straitDelay delta_gate n ≤ scale*ρ + B/2^(5*(k/350)) := by
  obtain ⟨B,hB,b⟩ := simultaneous_restart
  have p := scale_pos
  refine ⟨scale*B,by positivity,?_⟩
  intro k R n q ρ a
  let f := fun y => flag (StraitLate n y)
  have g : Tendsto (fun L => deltaMass delta_gate (deltaHead f L)) atTop
      (𝓝 (straitDelay delta_gate n)) := by
    refine delta_eventual delta_gate (q:=fun L => deltaHead f L ∘ deltaSite delta_gate)
      (fun i _ => delta_head_bound (delta_flag (StraitLate n)) i _) ?_
    intro x
    filter_upwards [eventually_gt_atTop (deltaSite delta_gate x)] with L v
    rw [Function.comp_apply,Function.comp_apply,deltaHead,ite_eq_left v]
  refine le_of_tendsto g ?_
  filter_upwards [eventually_gt_atTop R] with L v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  obtain ⟨X,z⟩ := AboveRule.limit (strait_stable j n)
  have u := strait_dominance (fun _ m => strait_bad (show R ≤ j by omega) q m) (b k) z a
  exact (strait_cut z).trans ((mul_le_mul_of_nonneg_left u p.le).trans_eq (by ring))

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

/-- Pad the decreasing tail by h dates of full mass. -/
noncomputable def straitPad (h n : ℕ) :=
  if n < h then scale else deltaDelay delta_gate (n-h)

lemma strait_pad_nn (h n : ℕ) : deltaDelay delta_gate n ≤ straitPad h n := by
  rw [straitPad]
  split
  · have g := delta_nonnegative delta_gate (f:=deltaSeen n) (fun _ => (flag_bounds _).1)
      (fun _ => (flag_bounds _).2)
    exact sub_le_self _ g
  exact delta_decreasing delta_gate (Nat.sub_le ..)

lemma strait_pad_price (h M : ℕ) :
    ∑ n ∈ range M, (straitPad h n - deltaDelay delta_gate n) ≤ h*scale := by
  have v : ∑ i ∈ range M, straitPad h i ≤ ∑ i ∈ range (h+M), straitPad h i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
      (fun i _ _ => (delta_tail_nn delta_gate i).trans (strait_pad_nn h i))
  have a : ∑ i ∈ range h, straitPad h i = h*scale := by
    refine (sum_congr rfl (g:=fun _ => scale) (fun i w => ?_)).trans ?_
    · rw [straitPad,ite_eq_left (mem_range.mp w)]
    rw [sum_const,card_range,nsmul_eq_mul]
  have b (i : ℕ) : straitPad h (h+i) = deltaDelay delta_gate i := by
    rw [straitPad,ite_eq_right (by omega : ¬h+i<h),Nat.add_sub_cancel_left]
  rw [sum_range_add,a] at v
  simp_rw [b] at v
  rwa [sum_sub_distrib,sub_le_iff_le_add]

lemma strait_upper (r : 2 ≤ R)
    (a : Tendsto (positiveStartsFraction (EstuaryLate R n)) atTop (𝓝 ρ)) :
    scale*ρ ≤ straitPad (300*kk R) n := by
  rw [straitPad]
  split
  · have e := delta_density (delta_region R) (R:=R) (Q:=EstuaryLate R n)
      (fun _ v => estuary_above (lt_of_not_ge (fun d => v (Or.inl d))) _)
      (fun _ v => estuary_above v _) a
    rw [← e,← delta_total (delta_region R)]
    exact delta_mono _ (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2) (fun _ => le_rfl)
  exact estuary_reduce r (by omega) a

end CollatzConjecture.Ceiling.LandingDelayComparison

namespace CollatzConjecture.Ceiling.LandingDelayComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast ParitySurvivors FirstExitPredecessors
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

lemma strait_exists (R : ℕ) :
    ∃ f : ℕ → ℝ, ∀ n, Tendsto (positiveStartsFraction (EstuaryLate R n)) atTop (𝓝 (f n)) := by
  have v (n : ℕ) : AboveRule (R+1) (EstuaryLate R n) :=
    fun _ a => estuary_above a n
  exact Classical.axiomOfChoice (fun n => AboveRule.limit (v n))

noncomputable def straitError (n : ℕ) :=
  |scale - lakeLevel n - deltaDelay delta_gate n| +
  |scale - lakeLevel n - straitDelay delta_gate n|

lemma strait_err_sum : Summable straitError :=
  (delta_comparison delta_gate).abs.add (strait_compare delta_gate).abs

lemma strait_err_nn (n : ℕ) : 0 ≤ straitError n :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma strait_both (r : 2 ≤ R) (a : Tendsto (positiveStartsFraction (EstuaryLate R n))
    atTop (𝓝 ρ)) (p : 0 ≤ X) (v : straitDelay delta_gate n ≤ scale*ρ + X) :
    |scale-lakeLevel n-scale*ρ| ≤ straitError n +
      (straitPad (300*kk R) n - deltaDelay delta_gate n) + X := by
  have h := strait_upper r a
  have b := strait_pad_nn (300*kk R) n
  unfold straitError
  rw [abs_le]
  have u := abs_nonneg (scale - lakeLevel n - deltaDelay delta_gate n)
  have w := abs_nonneg (scale - lakeLevel n - straitDelay delta_gate n)
  constructor
  · linarith only [h,p,w,neg_le_abs (scale - lakeLevel n - deltaDelay delta_gate n)]
  linarith only [b,v,u,le_abs_self (scale - lakeLevel n - straitDelay delta_gate n)]

/-- Entire survival sequence after a moving lower entry, compared with
all reciprocal levels at 4 in absolute sum. -/
theorem strait_gap :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ k R M : ℕ, 2 ≤ R → 2^k ≤ R+1 →
    ∀ f : ℕ → ℝ, (∀ n, Tendsto (positiveStartsFraction (EstuaryLate R n)) atTop (𝓝 (f n))) →
      ∑ n ∈ range M, |scale-lakeLevel n-scale*f n| ≤
        C + 300*kk R*scale + M*(B/2^(5*(k/350))) := by
  obtain ⟨B,hB,b⟩ := strait_lower
  refine ⟨∑' n, straitError n,B,tsum_nonneg strait_err_nn,hB,?_⟩
  intro k R M r q f m
  have a := strait_err_sum.sum_le_tsum (range M) (fun n _ => strait_err_nn n)
  have u := strait_pad_price (300*kk R) M
  push_cast at u
  refine (sum_le_sum (s:=range M) (fun n _ => strait_both r (m n) (by positivity)
    (b k R n q _ (m n)))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (add_le_add a u) le_rfl

end CollatzConjecture.Ceiling.LandingDelayComparison
