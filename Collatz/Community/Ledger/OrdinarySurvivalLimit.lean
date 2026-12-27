import Collatz.Community.Ledger.UnweightedSurvivalTransfer
import Collatz.Community.Ledger.StoppingDateMargin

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
# Survival from 16 through 2^(100m) on a linear clock

For the unweighted count in Ryan Sandford n-070bb2b0c9,
the stop comparison after Matthew Hart n-9443a4ec93,
and the fixed-list inequality of LocalVisitTests.
Uses the project slow-site method of Eric Hou, the community
density and trit modules by jtsonis based on work by Lech Mazur,
and the shortcut affine and parity calculations.

* gulf_power. From original starts below 2^L a first drop below 2^k
  takes at most 5(L-k)+k steps outside an exceptional proportion
  O(L 2^(-5 floor(k/857500))) for k >= 13720000. A 350m-bit
  block with at most 176m odd departures saves at least 70m bits.
* gulf_diagonal. With every date 0 through t(m) required to be
  above 15 and t(m) eventually at least 512m, the fraction among
  ALL inputs in [16,2^(100m)] tends to exactly 1-b(1), with b the
  natural visiting densities for the ordinary Collatz map.
* gulf_sign, gulf_exact. At t(m)=512m, an upper on this fraction
  along any unbounded subsequence suffices to sign the target test
  at a given K if twice the branch count times the squared fraction
  is at most 1. Having this for every K is equivalent to Collatz.

No vanishing or decay rate of the ordinary fraction is asserted.
No selected-row, decorrelation or lower-landing hypothesis.
-/

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

set_option exponentiation.threshold 800 in
/-- Exponential tilt at 88/87 priced in units of 350 bits. -/
theorem gulf_rare (a : S ⊆ range (2^(350*m)*n))
    (p : ∀ x ∈ S, 176*m < shortcutOddCount (350*m) x) :
    (S.card:ℝ) * ((176:ℝ)/175)^m ≤ (2:ℝ)^(350*m)*n := by
  let r : ℝ := 88/87
  have g : 1 ≤ r := by norm_num [r]
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le g) (176*m))
  have z : ((S.card:ℝ))*r^(176*m) ≤ n*(1+r)^(350*m) := by
    calc
      _ = ∑ _x ∈ S, r^(176*m) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, r^shortcutOddCount (350*m) x := sum_le_sum fun x h =>
        pow_le_pow_right₀ g (p x h).le
      _ ≤ ∑ x ∈ range (2^(350*m)*n), r^shortcutOddCount (350*m) x :=
        sum_le_sum_of_subset_of_nonneg a fun _ _ _ => by unfold r; positivity
      _ = _ := by rw [sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
  have h : (1+r)^(350*m)*((176:ℝ)/175)^m ≤ 2^(350*m)*r^(176*m) := by
    simp only [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by unfold r;positivity) (by norm_num [r]) _
  linarith only [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ ((176:ℝ)/175)^m by positivity),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

def gulfSites (j : ℕ) :=
  (Ico (2^j) (2^(j+1))).filter fun x =>
    176*(j/350) < shortcutOddCount (350*(j/350)) x

lemma gulf_card (j : ℕ) :
    ((gulfSites j).card:ℝ) * ((176:ℝ)/175)^(j/350) ≤ 2^(j+1) := by
  let m := j/350
  let n := 2^(j+1-350*m)
  have e : (2:ℕ)^(350*m)*n = 2^(j+1) := by
    unfold n
    rw [← pow_add,show 350*m+(j+1-350*m)=j+1 by unfold m;omega]
  have a : gulfSites j ⊆ range (2^(350*m)*n) := by
    rw [e]
    exact fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  exact (gulf_rare a (fun _ h => (mem_filter.mp h).2)).trans_eq (by exact_mod_cast e)



lemma gulf_price {c : ℝ} (u : 0 ≤ c) (v : c * ((176:ℝ)/175)^m ≤ 2^j)
    (w : 2450*n ≤ m) : c * 2^(14*n) ≤ 2^j := by
  have p := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/175 by norm_num) 175
  have h : (2:ℝ) ≤ ((176:ℝ)/175)^175 := by
    rw [show (176:ℝ)/175 = 1+1/175 by norm_num]
    refine le_trans ?_ p
    norm_num
  apply le_trans _ v
  apply mul_le_mul_of_nonneg_left _ u
  refine (pow_le_pow_left₀ (by norm_num) h _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma gulf_depth (u : 16 ≤ j/857500) : j+1 ≤ longDepth (j/857500) := by
  have g (a : ℕ) (u : 16 ≤ a) : 2450*(a+1) ≤ (2:ℕ)^a := by
    induction a,u using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ];omega
  have v := g _ u
  unfold longDepth
  omega

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

set_option exponentiation.threshold 800 in
/-- The extra bit for the intercept still leaves 70m bits saved in 350m steps. -/
lemma gulf_drop (u : x < 2^L) (a : 350*m ≤ L) (v : L+1 ≤ R+71*m)
    (q : shortcutOddCount (350*m) x ≤ 176*m) : T^[350*m] x < 2^R := by
  have b := (shortcut_affine_bounds x (350*m)).2
  rw [odds_count] at b
  have e : 3^shortcutOddCount (350*m) x ≤ 2^(279*m) :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) q).trans
      (by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^176 ≤ 2^279) _)
  have f : x + 2^(350*m) < 2^(L+1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) a
    rw [pow_succ]
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^(350*m)))
  refine b.trans_lt ((Nat.mul_lt_mul_of_le_of_lt e f (by positivity)).trans_le ?_)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

def GulfAt (j : ℕ) := HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (gulfSites j))

lemma GulfAt.start (u : x ∈ gulfSites j) : GulfAt j x := by
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp u).1
  exact ⟨by rw [pow_succ];omega,(selected_immediate r).mpr u⟩

lemma GulfAt.pull (p : DropsBelow (2^R) t x y) (l : j < R) (u : GulfAt j y) :
    GulfAt j x := by
  have v := p.record.start
  exact ⟨u.1.trans (Nat.mul_le_mul_left _ v),
    (UniformPassagePower.DropsBelow.carries p (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt l))
      (selected_rule _ _)).mp u.2⟩


theorem gulf_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 13720000 ≤ j → ∀ N,
      ((population (GulfAt j) N).card:ℝ) * 2^(5*(j/857500)) ≤ B*N := by
  obtain ⟨A,t,g⟩ := half_power
  refine ⟨A,t,fun j l N => ?_⟩
  have v : FewMarks (j+1) (j/857500) (SelectedBelow (2^(j+1)) (gulfSites j)) := by
    apply selected_few
    exact gulf_price (by positivity) (gulf_card j) (by omega)
  exact g (j+1) _ (by omega) (by omega) (gulf_depth (by omega)) _ (selected_rule _ _) v N

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

/-- Missing the upper part of the clock. -/
def GulfSlow (h L x : ℕ) := ∀ t ≤ 5*(L-h)+h, 2^h ≤ T^[t] x

theorem gulf_cross (u : 350 ≤ k) (q : x < 2^L) (late : GulfSlow k L x) :
    ∃ j ∈ Ico k L, GulfAt j x := by
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    have e : 2^k ≤ x := late 0 (Nat.zero_le _)
    have v := Nat.lt_of_not_ge (fun a : L ≤ k => q.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans e))
    let j := L-1
    have d : j+1=L := by unfold j;omega
    by_cases c : x < 2^j
    · obtain ⟨i,r,b⟩ := ih j (by omega) c (fun t l => late t (by omega))
      obtain ⟨s,t⟩ := mem_Ico.mp r
      exact ⟨i,mem_Ico.mpr ⟨s,by omega⟩,b⟩
    let m := j/350
    have a : 1 ≤ m := by unfold m;omega
    have b : 350*m ≤ j := Nat.mul_div_le _ _
    rcases lt_or_ge (176*m) (shortcutOddCount (350*m) x) with f|f
    · exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,
        GulfAt.start (mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp c,by rwa [d]⟩,f⟩)⟩
    let R := L-70*m
    have r : R ≤ j := by unfold R;omega
    have z := gulf_drop q (by omega : 350*m ≤ L) (by unfold R;omega : L+1 ≤ R+71*m) f
    have w : k < R := lt_of_not_ge (fun l => z.not_ge ((Nat.pow_le_pow_right
      (by decide : 0 < 2) l).trans (late _ (by omega))))
    obtain ⟨i,g,y,p,_⟩ := drops_first ((Nat.pow_le_pow_right (by decide) r).trans (not_lt.mp c))
      (D:=350*m) ⟨_,le_rfl,z⟩
    have h : GulfSlow k R y := by
      intro t o
      rw [← p.1,← Function.iterate_add_apply]
      exact late _ (by unfold R at *;omega)
    obtain ⟨t,l,A⟩ := ih R (by omega) p.2.1 h
    obtain ⟨s,t'⟩ := mem_Ico.mp l
    exact ⟨t,mem_Ico.mpr ⟨s,by omega⟩,GulfAt.pull p t' A⟩

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

lemma gulf_union {F : ℕ → ℕ → Prop} (p : 0 ≤ B)
    (u : ∀ j ∈ Ico k L, ((population (F j) N).card : ℝ) * 2^(5*(j/857500)) ≤ B*N)
    (v : ∀ x ∈ S, x ∈ Icc 1 N ∧ ∃ j ∈ Ico k L, F j x) :
    (S.card:ℝ) * 2^(5*(k/857500)) ≤ L*(B*N) := by
  have g : S ⊆ (Ico k L).biUnion fun j => population (F j) N := by
    intro x h
    obtain ⟨e,j,t,a⟩ := v x h
    exact mem_biUnion.mpr ⟨j,t,mem_filter.mpr ⟨e,a⟩⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card g).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [sum_mul]
  have r : ((Ico k L).card:ℝ) ≤ L := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le L k
  refine (sum_le_sum (g:=fun _ => B*N) fun j a => ?_).trans (by
    rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right r (by positivity))
  have b := (mem_Ico.mp a).1
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (by omega)) (by positivity)) (u j a)

/-- Five steps per binary digit between levels, with a final allowance
of k steps. Uniform on original starts, not just a density limit. -/
theorem gulf_power :
    ∃ B : ℝ, 0 < B ∧ ∀ k L N : ℕ, 13720000 ≤ k → N < 2^L →
      ((population (GulfSlow k L) N).card : ℝ)*2^(5*(k/857500)) ≤ L*(B*N) := by
  obtain ⟨A,t,g⟩ := gulf_uniform
  refine ⟨A,t,fun k L N f v => gulf_union (F:=GulfAt) t.le ?_ ?_⟩
  · intro j a
    exact g j (f.trans (mem_Ico.mp a).1) N
  intro x r
  obtain ⟨l,p⟩ := mem_filter.mp r
  exact ⟨l,gulf_cross (by omega : 350 ≤ k) ((mem_Icc.mp l).2.trans_lt v) p⟩

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

lemma gulf_exp (a d : ℕ) (p : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ m n : ℕ, 0 < m → m ≤ d*n →
      (m:ℝ)/2^n ≤ B/(m:ℝ)^a := by
  obtain ⟨A,t,g⟩ := headland_exp (a+1) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨A*(d:ℝ)^(a+1),by positivity,?_⟩
  intro m n v h
  have b : 0 < n := Nat.pos_of_ne_zero (fun r => by rw [r,mul_zero] at h;omega)
  have f := g n b
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at f
  rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_succ']
  have c := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m)
    (show (m:ℝ) ≤ d*n by exact_mod_cast h) (a+1)
  rw [mul_pow] at c
  exact c.trans ((mul_le_mul_of_nonneg_left f (by positivity)).trans_eq (by ring))

lemma gulf_one (p : 0 < m) (n : ℕ) : (1:ℝ)/2^n ≤ (m:ℝ)/2^n :=
  div_le_div_of_nonneg_right (by exact_mod_cast p) (by positivity)

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

theorem gulf_rate (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 439040000 ≤ m →
      let X := (2:ℕ)^(100*m)
      ((population (GulfSlow (m/32) (100*m+1)) X).card:ℝ) ≤
        (X:ℝ)*(B/(m:ℝ)^a) := by
  obtain ⟨A,t,g⟩ := gulf_power
  obtain ⟨B,h,b⟩ := gulf_exp a 54880000 (by decide)
  refine ⟨101*A*B,by positivity,?_⟩
  intro m u X
  have v := g (m/32) (100*m+1) X (by omega)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have p := b m (5*(m/32/857500)) (by omega) (by omega)
  have c : (↑(100*m+1:ℕ):ℝ) ≤ 101*m := by exact_mod_cast (show 100*m+1 ≤ 101*m by omega)
  have w := (le_div_iff₀ (by positivity)).mpr
    (v.trans (mul_le_mul_of_nonneg_right c (by positivity)))
  refine w.trans ?_
  rw [show 101*(m:ℝ)*(A*X)/2^(5*(m/32/857500)) =
    101*A*X*((m:ℝ)/2^(5*(m/32/857500))) by ring]
  exact (mul_le_mul_of_nonneg_left p (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

open MovingLanding (entry)

/-- Ordinary survival in the interval [1,2^(100m)], with every date
through t included. Below 16 the indicator already vanishes at date 0. -/
noncomputable def gulfRaw (m t : ℕ) :=
  positiveStartsFraction (BankSafe t) (2^(100*m))

def gulfFloor (m : ℕ) := 2^(m/32)-1

lemma gulf_floor (v : 64 ≤ m) :
    2 ≤ gulfFloor m ∧ 2^(m/32) = gulfFloor m + 1 ∧ kk (gulfFloor m) ≤ m/32 := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ m/32 by omega)
  have f : gulfFloor m < 2^(m/32) := by unfold gulfFloor;omega
  have g : gulfFloor m < 3^(m/32) :=
    f.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h : 0 < gulfFloor m := by unfold gulfFloor;omega
  exact ⟨by unfold gulfFloor;omega,by unfold gulfFloor;omega,
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow h.ne' g)⟩

lemma gulf_clock (c : 64 ≤ m) (q : 512*m ≤ n) (w : BankSafe n x)
    (u : ¬ GulfSlow (m/32) (100*m+1) x) :
    EstuaryLate (gulfFloor m) (m+300*kk (gulfFloor m)) x := by
  obtain ⟨_,e,g⟩ := gulf_floor c
  unfold GulfSlow at u
  push Not at u
  obtain ⟨i,p,b⟩ := u
  have h : ∃ t, T^[t] x ≤ gulfFloor m := ⟨i,by omega⟩
  have a : Nat.find h ≤ i := Nat.find_min' h (by omega)
  intro z
  rw [Settled,entry,dite_eq_left h,← Function.iterate_add_apply] at z
  have f := w (m+300*kk (gulfFloor m)+Nat.find h) (by omega)
  omega

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

def GulfLate (m : ℕ) := EstuaryLate (gulfFloor m) (m+300*kk (gulfFloor m))

lemma gulf_window (c : 64 ≤ m) (q : 512*m ≤ n) :
    gulfRaw m n ≤ positiveStartsFraction (GulfLate m) (2^(100*m)) +
      positiveStartsFraction (GulfSlow (m/32) (100*m+1)) (2^(100*m)) := by
  let X := (2:ℕ)^(100*m)
  have f : population (BankSafe n) X ⊆
      population (GulfLate m) X ∪ population (GulfSlow (m/32) (100*m+1)) X := by
    intro x h
    obtain ⟨e,z⟩ := mem_filter.mp h
    by_cases v : GulfSlow (m/32) (100*m+1) x
    · exact mem_union_right _ (mem_filter.mpr ⟨e,v⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨e,gulf_clock c q z v⟩)
  rw [gulfRaw,← population_rate,← population_rate,← population_rate,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card f).trans (card_union_le ..)) (by positivity)

lemma gulf_wide : MovingLanding.Wide gulfFloor (fun m => 2^(100*m)) := by
  intro a
  filter_upwards [eventually_ge_atTop (a+64)] with m h
  have v := (gulf_floor (m:=m) (by omega)).2.1
  have d : a ≤ 2^m := (show a ≤ m by omega).trans Nat.lt_two_pow_self.le
  rw [← v]
  refine (Nat.mul_le_mul_right _ d).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma gulf_mean : ∃ f : ℕ → ℝ, (∀ m, facetMean (GulfLate m) (f m)) ∧
    Tendsto (fun m => positiveStartsFraction (GulfLate m) (2^(100*m))-f m)
      atTop (𝓝 0) := by
  have v (m : ℕ) : facetStable (gulfFloor m+1) (GulfLate m) := fun _ h => estuary_above h _
  choose f h using (fun m => facet_mean (v m))
  exact ⟨f,h,MovingLanding.late_event gulf_wide (fun _ _ g => estuary_above g _) h⟩

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

lemma gulf_miss (m n : ℕ) :
    positiveStartsFraction Miss (2^(100*m)) ≤ gulfRaw m n := by
  rw [gulfRaw,← population_rate,← population_rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr (card_le_card fun x h => ?_)
  obtain ⟨e,z⟩ := mem_filter.mp h
  have v : EstuaryLate x (n+32) x := by
    intro w
    rw [MovingLanding.immediate le_rfl] at w
    exact z (settled_one w)
  have p := (mem_Icc.mp e).1
  have q : 2 ≤ x := by
    by_contra! a
    exact z (settled_one (pilot_bottom p (by omega)))
  exact mem_filter.mpr ⟨e,bank_safe p q v⟩

lemma gulf_high : Tendsto (fun m : ℕ => (2:ℕ)^(100*m)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with m h
  exact (show b ≤ 100*m by omega).trans Nat.lt_two_pow_self.le

lemma gulf_miss_limit (p : DensityList f) :
    Tendsto (fun m => positiveStartsFraction Miss (2^(100*m))) atTop (𝓝 (1 - f 1)) := by
  have h : Tendsto (positiveStartsFraction Miss) atTop (𝓝 (1 - f 1)) := by
    apply ((p 1).const_sub 1).congr'
    filter_upwards [eventually_gt_atTop 0] with N n
    exact (miss_sample n).symm.trans (total_norm N Miss)
  exact h.comp gulf_high

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

lemma gulf_delay (a : 64 ≤ m) (q : facetMean (GulfLate m) ρ) :
    ρ ≤ deltaDelay delta_gate m / scale := by
  rw [le_div_iff₀ scale_pos,mul_comm]
  exact estuary_reduce (gulf_floor a).1 le_rfl q

/-- On any clock eventually at least 512m, ordinary input survival
has exactly the limiting mass of paths that never reach 1. -/
theorem gulf_limit (p : DensityList f) {τ : ℕ → ℕ} (u : ∀ᶠ m in atTop, 512*m ≤ τ m) :
    Tendsto (fun m => gulfRaw m (τ m)) atTop (𝓝 (1 - f 1)) := by
  obtain ⟨A,_,g⟩ := gulf_rate 1
  obtain ⟨r,h,v⟩ := gulf_mean
  have d := (delta_limit delta_gate p).div_const scale
  rw [mul_div_cancel_left₀ _ scale_pos.ne'] at d
  have e : Tendsto (fun m : ℕ => A/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have w := (d.add v).add e
  rw [add_zero,add_zero] at w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (gulf_miss_limit p) w
    (Eventually.of_forall fun m => gulf_miss m _) ?_
  filter_upwards [u,eventually_ge_atTop 439040000] with m b a
  have z := g m a
  dsimp only at z
  rw [pow_one,mul_comm _ (A/(m:ℝ))] at z
  refine (gulf_window (by omega) b).trans (add_le_add ?_ ?_)
  · linarith only [gulf_delay (by omega : 64 ≤ m) (h m)]
  rw [← population_rate]
  exact (div_le_iff₀ (by positivity)).mpr z

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

lemma gulf_raw (m n : ℕ) :
    bankRaw ((2^m)^100) n = gulfRaw m n / (1-15/(↑((2:ℕ)^(100*m)):ℝ)) := by
  let L := (2:ℕ)^(100*m)
  have f : population (BankSafe n) L = (Icc 16 L).filter (BankSafe n) := by
    ext x
    simp only [population,mem_filter,mem_Icc]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨b 0 (Nat.zero_le _),a.2⟩,b⟩,fun ⟨a,b⟩ => ⟨⟨by omega,a.2⟩,b⟩⟩
  have v : (L:ℝ) ≠ 0 := by unfold L;positivity
  have z : ((L:ℝ)-15)/L = 1-15/(L:ℝ) := by rw [sub_div,div_self v]
  rw [bankRaw,← pow_mul,mul_comm m 100,gulfRaw,← population_rate,f,← z,div_div_div_cancel_right₀ v]

theorem gulf_diagonal (p : DensityList f) {τ : ℕ → ℕ}
    (u : ∀ᶠ m in atTop, 512*m ≤ τ m) :
    Tendsto (fun m => bankRaw ((2^m)^100) (τ m)) atTop (𝓝 (1 - f 1)) := by
  have e : Tendsto (fun m : ℕ => 15/(↑((2:ℕ)^(100*m)):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp gulf_high)
  have g := e.const_sub 1
  rw [sub_zero] at g
  have v := (gulf_limit p u).div g one_ne_zero
  rw [div_one] at v
  exact v.congr fun m => (gulf_raw m _).symm

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit

namespace CollatzConjecture.Ceiling.OrdinarySurvivalLimit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower RareOctaveFlux SelectedLandingRates PositiveStopLaw PrefixLandingLaw PrefixScoreComparison UnweightedSurvivalTransfer FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (shortcut_affine_bounds)
open CertifiedTargetMargin (Miss miss_sample total_norm branches excess_mono_list)
open StoppingDateMargin (certified_by_density)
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

/-- Eight blocks of 64 steps per 100 bits. Only ordinary starts are
counted. No upper test, restart, inverse weighting or second arm. -/
noncomputable def gulfEight (m : ℕ) := bankRaw ((2^m)^100) (512*m)

theorem gulf_eight (p : DensityList f) :
    Tendsto gulfEight atTop (𝓝 (1 - f 1)) :=
  gulf_diagonal p (τ:=fun m => 512*m) (Eventually.of_forall fun _ => le_rfl)

/-- A bound only along an unbounded subsequence suffices at each target list. -/
theorem gulf_sign (p : DensityList f) (k : 16 ≤ K)
    (u : ∀ L : ℕ, ∃ m ≥ L, 2 * branches K * gulfEight m ^ 2 ≤ 1) :
    targetExcess K f ≤ 0 := by
  apply certified_by_density p k
  by_contra! h
  have v := ((gulf_eight p).pow 2).const_mul (2*(branches K:ℝ))
  obtain ⟨L,w⟩ := eventually_atTop.1 (v.eventually (lt_mem_nhds h))
  obtain ⟨m,l,e⟩ := u L
  exact e.not_gt (w m l)

theorem gulf_exact :
    (∀ K : ℕ, 16 ≤ K → ∀ L : ℕ, ∃ m ≥ L, 2 * branches K * gulfEight m ^ 2 ≤ 1) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  constructor
  · intro h
    apply (target_test p).mp
    intro K
    have e : 16 ≤ max K 16 := le_max_right ..
    exact sub_nonpos.mp ((excess_mono_list b (le_max_left K 16)).trans
      (gulf_sign p e (h _ e)))
  intro h K _ L
  have s : b 1 = 1 := by
    refine tendsto_nhds_unique (p 1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n a
    have g : ∀ i : ℕ, reachesTarget 1 (i+1) := fun i => h _ (by omega)
    simp [predecessorFraction,positiveStartsFraction,g,a.ne']
  have v := ((gulf_eight p).pow 2).const_mul (2*(branches K:ℝ))
  rw [s,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at v
  obtain ⟨m,l,w⟩ :=
    ((eventually_ge_atTop L).and (v.eventually (gt_mem_nhds (zero_lt_one: (0:ℝ)<1)))).exists
  exact ⟨m,l,le_of_lt w⟩

end CollatzConjecture.Ceiling.OrdinarySurvivalLimit
