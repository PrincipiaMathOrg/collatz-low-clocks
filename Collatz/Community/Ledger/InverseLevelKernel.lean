import Collatz.Community.Ledger.CentralFirstArrival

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
# The raw central interval at 4 to within O(1/m)

For Matthew Hart n-9443a4ec93. Based on the community trit and density
work of jtsonis, Lech Mazur, Eric Hou and the preceding first-arrival
and finite-return results n-2420257816, n-9dbcb86095 and n-17bb19852c.

Write b = log 2, D = log 3, lambda = log(4/3)/2. Let H(t) be the
reciprocal sum over T^t x = 4, with H(-1)=0. Let p(n,j) be the fair
binomial probability, zero off the row. For r=2m-2 the reciprocal
sum on T^r x = 4, (4/3)^m <= x < 3*(4/3)^m, is
  sum_{0<=t<=r} p(r-t, m-floor((t+2)b/D)) (H(t)-H(t-1)) + O(1/m).
No error estimate on the limit of H is assumed.

* cape_decay and cape_grid. The summed absolute one-step errors
  at every fixed log endpoint and their first spatial moment.
* cape_select. A finite rotation average controls the entire set
  of date-dependent grids at a single suitable initial shift.
* cape_balance and cape_identity. The exact column sums of the
  signed sources and their propagation to one central interval.
* cape_transfer. A general binomial test suffices to obtain the rate.
* cape_match and cape_rate. An explicit successful kernel.

This compares two tests. The density or delay bound required for
Collatz remains open.
-/

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

/-- Reciprocal inverse level at 4 restricted to one log tile. -/
noncomputable def capeBand (r : ℕ) (X : ℝ) :=
  shoalMass (fun y => flag (y = 4)) r X

noncomputable def capeFault (r : ℕ) (X : ℝ) :=
  capeBand (r+1) X - (capeBand r (X-harborLeft)+capeBand r (X+harborRight))/2

lemma cape_band (r : ℕ) (X : ℝ) :
    capeBand r X = ∑ x ∈ Ico (strandCut X) (strandCut (X+shoreWidth)),
      flag (InLevel r x)/(x:ℝ) := rfl

lemma cape_mark (w : ℕ → ℝ) (n k : ℕ) (X : ℝ) :
    shoalMass (lakeMark w n) k X =
      ∑ i ∈ range n, w i * capeBand (k+i) X := by
  simp only [shoalMass,shoalWindow,shoalBand,shoalRead,lakeMark,cape_band,
    sum_div,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by
    rw [mul_div_assoc,show InLevel i (T^[k] x) = InLevel (k+i) x by
      unfold InLevel
      rw [Nat.add_comm k i,Function.iterate_add_apply]]

lemma cape_fault (w : ℕ → ℝ) (n k : ℕ) (X : ℝ) :
    shoalMass (lakeMark w n) (k+1) X -
      (shoalMass (lakeMark w n) k (X-harborLeft) +
      shoalMass (lakeMark w n) k (X+harborRight))/2 =
    ∑ i ∈ range n, w i * capeFault (k+i) X := by
  simp only [cape_mark,capeFault,mul_sub,← mul_div_assoc,mul_add,sum_sub_distrib,
    ← sum_div,sum_add_distrib,show ∀ i, k+1+i=k+i+1 from fun i => by omega]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_tail (hc : 0 < C) (a : PondEstimate D C)
    (t : 0 < k) (d : D ≤ k) (p : 5*k ≤ X) (n : ℕ) :
    ∑ i ∈ range n, |capeFault (k+i) X| ≤
      6/(brookHalf (strandCut X):ℝ) + 9 * elmRate 6 C k := by
  let w : ℕ → ℝ := fun i => if 0 ≤ capeFault (k+i) X then 1 else -1
  have b : ∀ i, |w i| ≤ 1 := by intro i;unfold w;split <;> norm_num
  have h := shoal_rule hc a (lake_mark_bound b n) (show 0 ≤ shoreWidth by linarith only [shore_const.2.2.2.2.1]) le_rfl
    t d le_rfl p
  change |shoalMass _ _ _ - (shoalMass _ _ _ + shoalMass _ _ _)/2| ≤ _ at h
  rw [cape_fault] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  refine sum_congr rfl fun i _ => ?_
  unfold w
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (by linarith)]

lemma cape_vanish (u : 16^k ≤ strandCut X) (b : i < k) : capeBand i X = 0 := by
  rw [cape_band]
  refine sum_eq_zero fun x h => ?_
  rw [flag_no (lake_none (u.trans (mem_Ico.mp h).1) b),zero_div]

lemma cape_zero (t : 0 < k) (p : 10*k ≤ X) (b : i < k) : capeFault i X = 0 := by
  have q : (1:ℝ) ≤ k := by exact_mod_cast t
  have l := shoal_high (show 0 < k+1 by omega)
    (show 5*((k+1:ℕ):ℝ) ≤ X by push_cast;linarith only [p,q])
  have f : 16^(k+1) ≤ strandCut (X-harborLeft) := by rwa [strand_left]
  have g : 16^(k+1) ≤ strandCut (X+harborRight) :=
    f.trans (shoal_le (by linarith only [harbor_slopes.1,harbor_slopes.2.1]))
  have h : 16^(k+1) ≤ strandCut X := f.trans (shoal_le (by linarith only [harbor_slopes.1]))
  rw [capeFault,cape_vanish h (by omega : i+1 < k+1),cape_vanish f (by omega : i < k+1),
    cape_vanish g (by omega : i < k+1)]
  norm_num

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeCost (C : ℝ) (k : ℕ) :=
  6/(16:ℝ)^k + 9*elmRate 6 C k

lemma cape_cost_nn (hc : 0 ≤ C) (k : ℕ) : 0 ≤ capeCost C k :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (elm_nn 6 hc k))

lemma cape_cost_sum (C : ℝ) : Summable (fun k : ℕ => (k:ℝ)^2*capeCost C k) := by
  have g : Summable (fun k : ℕ => (k:ℝ)^2 * (1/16:ℝ)^k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (show ‖(1/16:ℝ)‖ < 1 by norm_num)
  refine ((g.mul_left 6).add ((brook_weighted C).mul_left 9)).congr fun i => ?_
  unfold capeCost
  rw [one_div,inv_pow]
  ring

lemma cape_cost (hc : 0 < C) (a : PondEstimate D C)
    (t : 0 < k) (d : D ≤ k) (p : 10*k ≤ X) (n : ℕ) :
    ∑ i ∈ range n, |capeFault i X| ≤ capeCost C k := by
  have h : 5*k ≤ X := by linarith only [p,Nat.cast_nonneg (α:=ℝ) k]
  have z : ∑ i ∈ range k, |capeFault i X| = 0 := by
    refine sum_eq_zero fun i v => ?_
    rw [cape_zero t p (mem_range.mp v),abs_zero]
  have e := sum_range_add (fun i => |capeFault i X|) k n
  rw [z,zero_add] at e
  have y : (16:ℝ)^k ≤ brookHalf (strandCut X) := by exact_mod_cast shoal_high t h
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n k))
    (fun _ _ _ => abs_nonneg _)).trans (e.le.trans ((cape_tail hc a t d h n).trans ?_))
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) y) le_rfl

/-- At one spatial position, all dates may use different signs.
One bound controls the sum of absolute values over all dates. -/
theorem cape_estimate :
    ∃ (D : ℕ) (w : ℕ → ℝ), 2 ≤ D ∧ (∀ k : ℕ, 0 ≤ w k) ∧ Summable (fun k : ℕ => (k:ℝ)^2*w k) ∧
      ∀ k ≥ D, ∀ X : ℝ, 10*k ≤ X → ∀ n : ℕ, ∑ i ∈ range n, |capeFault i X| ≤ w k := by
  obtain ⟨D,C,d,c,a⟩ := pond_estimate
  exact ⟨D,capeCost C,d,cape_cost_nn c.le,cape_cost_sum C,
    fun k h _ u n => cape_cost c a (by omega) h u n⟩

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

/-- Start with the level at zero. All further terms are signed errors. -/
noncomputable def capeSource : ℕ → ℝ → ℝ
  | 0 => capeBand 0
  | i+1 => capeFault i

noncomputable def capeTotal (n : ℕ) (X : ℝ) :=
  ∑ i ∈ range n, |capeSource i X|

lemma cape_total (n : ℕ) (X : ℝ) :
    capeTotal (n+1) X = ∑ i ∈ range n, |capeFault i X| + |capeBand 0 X| := by
  rw [capeTotal,sum_range_succ']
  rfl

lemma cape_nn (n : ℕ) (X : ℝ) : 0 ≤ capeTotal n X :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma cape_limit (n : ℕ) (X : ℝ) :
    ∑ i ∈ range n, |capeBand i X| ≤ 2 := by
  let w : ℕ → ℝ := fun i => if 0 ≤ capeBand i X then 1 else -1
  have b : ∀ i, |w i| ≤ 1 := by intro i;unfold w;split <;> norm_num
  have h : |shoalMass (lakeMark w n) 0 X| ≤ 2 :=
    shoal_bound (lake_mark_bound b n)
      (by linarith only [shore_const.2.2.2.2.1]) le_rfl _ _
  rw [cape_mark] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.zero_add]
  unfold w
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  · rw [neg_one_mul,abs_of_neg (by linarith)]

lemma cape_size (n : ℕ) (X : ℝ) : capeTotal n X ≤ 4 := by
  cases n with
  | zero => simp [capeTotal]
  | succ n =>
    have h (i : ℕ) : |capeFault i X| ≤ |capeBand (i+1) X|+
        (|capeBand i (X-harborLeft)|+|capeBand i (X+harborRight)|)/2 := by
      refine (abs_sub ..).trans (add_le_add le_rfl ?_)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)
    have f := sum_le_sum (s:=range n) (fun i _ => h i)
    rw [sum_add_distrib,← sum_div,sum_add_distrib] at f
    have e := cape_limit (n+1) X
    rw [sum_range_succ'] at e
    rw [cape_total]
    linarith only [e,f,cape_limit n (X-harborLeft),cape_limit n (X+harborRight)]

lemma cape_early (t : 0 < k) (p : 10*k ≤ X) :
    capeBand 0 X = 0 := by
  have h := shoal_high t (by linarith only [p,Nat.cast_nonneg (α:=ℝ) k] : 5*k ≤ X)
  exact cape_vanish (show 16^k ≤ strandCut X by unfold brookHalf at h;omega) t

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_empty (r : ℕ) (g : X ≤ -2) : capeBand r X = 0 := by
  have b : strandCut (X+shoreWidth) ≤ 1 := by
    rw [strandCut,Nat.ceil_le,Nat.cast_one,Real.exp_le_one_iff]
    linarith only [g,shore_const.2.2.2.2.2.1]
  have h := strand_cut_pos X
  rw [cape_band,Ico_eq_empty_of_le (by omega : strandCut (X+shoreWidth) ≤ strandCut X),
    sum_empty]

lemma cape_low (n : ℕ) (g : X ≤ -3) : capeTotal n X = 0 := by
  refine sum_eq_zero fun i _ => ?_
  cases i with
  | zero => rw [capeSource,cape_empty 0 (by linarith only [g]),abs_zero]
  | succ i =>
    obtain ⟨a,_,_,b,_⟩ := shore_const
    rw [capeSource,capeFault,cape_empty (i+1) (by linarith only [g]),
      cape_empty i (by linarith only [a,g] : X-harborLeft ≤ -2),
      cape_empty i (by linarith only [b,g] : X+harborRight ≤ -2)]
    norm_num

lemma cape_cube_sum (C : ℝ) : Summable (fun k : ℕ => (k:ℝ)^3*capeCost C k) := by
  have g : Summable (fun k : ℕ => (k:ℝ)^3 * (1/16:ℝ)^k) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (show ‖(1/16:ℝ)‖ < 1 by norm_num)
  have f : Summable (fun k : ℕ => (k:ℝ)^3 * (1/2:ℝ)^k) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have t := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)
  refine ((g.mul_left 6).add (((t.mul_left C).add (f.mul_left 15)).mul_left 9)).congr fun i => ?_
  unfold capeCost elmRate
  rcases Nat.eq_zero_or_pos i with rfl|u
  · norm_num
  rw [one_div (16:ℝ),inv_pow]
  field_simp

lemma cape_cube_cap (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, (k:ℝ)^3*capeCost C k ≤ B := by
  have z (k : ℕ) : 0 ≤ (k:ℝ)^3*capeCost C k :=
    mul_nonneg (by positivity) (cape_cost_nn hc k)
  refine ⟨∑' k : ℕ, (k:ℝ)^3*capeCost C k,tsum_nonneg z,fun k => ?_⟩
  simpa only [sum_singleton] using (cape_cube_sum C).sum_le_tsum {k} (fun _ _ => z _)

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_late (hc : 0 < C) (a : PondEstimate D C)
    (t : 0 < k) (d : D ≤ k) (p : 10*k ≤ X) (n : ℕ) :
    capeTotal n X ≤ capeCost C k := by
  cases n with
  | zero =>
    rw [capeTotal,range_zero,sum_empty]
    exact cape_cost_nn hc.le k
  | succ n =>
    rw [cape_total,cape_early t p,abs_zero,add_zero]
    exact cape_cost hc a t d p n

/-- Summation over the whole time axis is allowed before choosing
the spatial weight. -/
theorem cape_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (X : ℝ), -3 < X → (X+4)^3*capeTotal n X ≤ C := by
  obtain ⟨D,C,d,c,a⟩ := pond_estimate
  obtain ⟨B,b,h⟩ := cape_cube_cap c.le
  refine ⟨(10*(D:ℝ)+4)^3 * 4 + 24^3*B,by positivity,fun n X l => ?_⟩
  have v : 0 < X+4 := by linarith only [l]
  rcases le_total X (10*(D:ℝ)) with e|e
  · have i : X+4 ≤ 10*(D:ℝ)+4 := by linarith only [e]
    exact (mul_le_mul (pow_le_pow_left₀ v.le i 3) (cape_size n X)
      (cape_nn n X) (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  let k := ⌊X/10⌋₊
  have f : D ≤ k := Nat.le_floor (by linarith only [e])
  have t : 0 < k := by omega
  have q : (1:ℝ) ≤ k := by exact_mod_cast t
  have z : 10*(k:ℝ) ≤ X := by
    have r : 0 ≤ X := le_trans (by positivity) e
    have i : (k:ℝ) ≤ X/10 := Nat.floor_le (by positivity)
    linarith only [i]
  have i : X+4 ≤ 24*(k:ℝ) := by
    have j : X/10 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [j,q]
  have g := mul_le_mul (pow_le_pow_left₀ v.le i 3)
    (cape_late c a t f z n) (cape_nn n X) (by positivity)
  rw [mul_pow,mul_assoc] at g
  exact g.trans ((mul_le_mul_of_nonneg_left (h k) (by norm_num : (0:ℝ) ≤ 24^3)).trans
    (le_add_of_nonneg_left (by positivity)))

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeBudget (X : ℝ) : ℝ := 1 / max 1 (X+5)

lemma cape_antitone : Antitone capeBudget := by
  intro X Y v
  have t : 0 < max (1:ℝ) (X+5) := by positivity
  exact one_div_le_one_div_of_le t (max_le_max le_rfl (by linarith only [v]))

lemma cape_width : 1 ≤ shoreWidth := shore_const.2.2.2.2.1

lemma cape_budget (c : 0 < C) (h : ∀ (n : ℕ) (X : ℝ), -3 < X →
    (X+4)^3*capeTotal n X ≤ C) (n : ℕ) (X : ℝ) :
    (1+|X|)*capeTotal n X ≤ (8*C)*(capeBudget (X-shoreWidth)-capeBudget X) := by
  rcases le_or_gt X (-3) with z|z
  · rw [cape_low n z,mul_zero]
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (cape_antitone (by linarith only [cape_width])))
  have a : 0 < X+4 := by linarith only [z]
  have b : 0 < X+5 := by linarith only [z]
  have t : 1+|X| ≤ 4*(X+4) := by
    rcases le_total X 0 with l|l
    · rw [abs_of_nonpos l];linarith only [z]
    · rw [abs_of_nonneg l];linarith only [l]
  have v : (1+|X|)*(X+4)*(X+5) ≤ 8*(X+4)^3 := by
    calc
      _ ≤ 4*(X+4)*(X+4)*(2*(X+4)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right t a.le) (by linarith only [z]) b.le (by positivity)
      _ = _ := by ring
  have w := mul_le_mul_of_nonneg_right v (cape_nn n X)
  have p := cape_antitone (show X-shoreWidth ≤ X-1 by linarith only [cape_width])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub p (le_refl (capeBudget X)))
    (show 0 ≤ 8*C by positivity))
  rw [capeBudget,capeBudget,max_eq_right (by linarith only [z] : 1 ≤ X-1+5),
    max_eq_right (by linarith only [z] : 1 ≤ X+5),show X-1+5=X+4 by ring]
  field_simp
  linarith only [w,h n X z]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeLoad (i : ℕ) (X : ℝ) :=
  (1 + |X|)*|capeSource i X|

lemma cape_load_nn (i : ℕ) (X : ℝ) : 0 ≤ capeLoad i X := by
  unfold capeLoad
  positivity

lemma cape_load_sum (n : ℕ) (X : ℝ) :
    ∑ i ∈ range n, capeLoad i X = (1+|X|)*capeTotal n X := by
  rw [capeTotal,mul_sum]
  rfl

/-- Uniform in the location of the grid and in both lengths.
Different signs are allowed in every tile and at every date. -/
theorem cape_grid : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M N : ℕ),
    ∑ j ∈ range M, ∑ i ∈ range N, capeLoad i (X-j*shoreWidth) ≤ C := by
  obtain ⟨C,c,h⟩ := cape_decay
  refine ⟨8*C,by positivity,fun X M N => ?_⟩
  let f (j : ℕ) := capeBudget (X-j*shoreWidth)
  have e (j : ℕ) :
      ∑ i ∈ range N, capeLoad i (X-j*shoreWidth) ≤ 8*C*(f (j+1)-f j) := by
    rw [cape_load_sum]
    unfold f
    rw [Nat.cast_add,Nat.cast_one,show X-((j:ℝ)+1)*shoreWidth = X-j*shoreWidth-shoreWidth by ring]
    exact cape_budget c h N _
  refine (sum_le_sum (s:=range M) (fun j _ => e j)).trans ?_
  rw [← mul_sum,sum_range_sub]
  have p : 0 ≤ f 0 := by unfold f capeBudget;positivity
  have q : f M ≤ 1 := by
    unfold f capeBudget
    exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact le_max_left ..)
  exact mul_le_of_le_one_right (by positivity) (by linarith only [p,q])

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeHeight (t : ℕ) := ((t:ℝ)+2)*harborLeft

noncomputable def capePoint (θ : ℝ) (t j : ℕ) :=
  θ + capeHeight t - j*shoreWidth

noncomputable def capeIndex (p : ℕ) := ⌊(p:ℝ)*harborLeft/shoreWidth⌋₊

noncomputable def capePhase (p : ℕ) := (p:ℝ)*harborLeft - capeIndex p*shoreWidth

lemma cape_index (p : ℕ) : capeIndex p ≤ p := by
  obtain ⟨_,u,_,_,w,_⟩ := shore_const
  refine Nat.floor_le_of_le ?_
  refine (div_le_iff₀ (by linarith only [w] : 0 < shoreWidth)).mpr ?_
  exact mul_le_mul_of_nonneg_left (u.trans w) (Nat.cast_nonneg _)

lemma cape_phase (p : ℕ) : 0 ≤ capePhase p ∧ capePhase p < shoreWidth := by
  obtain ⟨s,_,_,_,w,_⟩ := shore_const
  have b : 0 < shoreWidth := by linarith only [w]
  have h : (0:ℝ) ≤ p*harborLeft := mul_nonneg (Nat.cast_nonneg p) s.le
  have t : (capeIndex p:ℝ) ≤ p*harborLeft/shoreWidth := Nat.floor_le (div_nonneg h b.le)
  have e : (p:ℝ)*harborLeft/shoreWidth < (capeIndex p:ℝ)+1 := Nat.lt_floor_add_one _
  unfold capePhase
  rw [le_div_iff₀ b] at t
  rw [div_lt_iff₀ b] at e
  constructor <;> linarith only [t,e]

lemma cape_add (p t j : ℕ) : capePoint (capePhase p) t j =
    capeHeight (t+p) - ↑(capeIndex p+j)*shoreWidth := by
  unfold capePoint capePhase capeHeight
  push_cast
  ring

lemma cape_shift (f : ℕ → ℝ) (v : ∀ i, 0 ≤ f i) (h : p+n ≤ M) :
    ∑ i ∈ range n, f (p+i) ≤ ∑ i ∈ range M, f i := by
  have z : 0 ≤ ∑ i ∈ range p, f i := sum_nonneg fun _ _ => v _
  have g : ∑ i ∈ range (p+n), f i ≤ ∑ i ∈ range M, f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => v _
  rw [sum_range_add] at g
  exact (le_add_of_nonneg_left z).trans g

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeRead (M t q : ℕ) :=
  ∑ j ∈ range M, capeLoad t (capeHeight q - j*shoreWidth)

noncomputable def capeRow (M : ℕ) (θ : ℝ) (t : ℕ) :=
  ∑ j ∈ range M, capeLoad t (capePoint θ t j)

noncomputable def capeScore (N M : ℕ) (θ : ℝ) :=
  ∑ t ∈ range N, capeRow M θ t

lemma cape_read_nn (M t q : ℕ) : 0 ≤ capeRead M t q :=
  sum_nonneg fun _ _ => cape_load_nn ..

lemma cape_row (M t : ℕ) (h : p ≤ N) :
    capeRow M (capePhase p) t ≤ capeRead (N+M) t (t+p) := by
  unfold capeRow
  simp_rw [cape_add]
  exact cape_shift (fun j => capeLoad t (capeHeight (t+p) - j*shoreWidth))
    (fun _ => cape_load_nn ..) (Nat.add_le_add_right ((cape_index p).trans h) M)

lemma cape_average (a : ∀ (X : ℝ) (M N : ℕ),
    ∑ j ∈ range M, ∑ i ∈ range N, capeLoad i (X-j*shoreWidth) ≤ C)
    (N M : ℕ) :
    ∑ p ∈ range (N+1), capeScore N M (capePhase p) ≤ ↑(2*(N+1):ℕ)*C := by
  unfold capeScore
  rw [sum_comm]
  have z (t : ℕ) (u : t ∈ range N) :
      ∑ p ∈ range (N+1), capeRow M (capePhase p) t ≤
      ∑ q ∈ range (2*(N+1)), capeRead (N+M) t q := by
    refine (sum_le_sum (fun p h => cape_row M t (N:=N) (Nat.le_of_lt_succ (mem_range.mp h)))).trans ?_
    have l := mem_range.mp u
    exact cape_shift _ (cape_read_nn _ _) (by omega)
  refine (sum_le_sum z).trans ?_
  rw [sum_comm]
  have w (q : ℕ) : ∑ t ∈ range N, capeRead (N+M) t q ≤ C := by
    unfold capeRead
    rw [sum_comm]
    exact a ..
  exact (sum_le_sum (s:=range (2*(N+1))) (fun q _ => w q)).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul])

/-- An elementary finite average. No distribution result about
multiples of log(2)/log(3) is used. -/
theorem cape_select : ∃ C : ℝ, 0 < C ∧ ∀ (N M : ℕ), ∃ θ : ℝ, 0 ≤ θ ∧ θ < shoreWidth ∧
    capeScore N M θ ≤ C := by
  obtain ⟨C,c,a⟩ := cape_grid
  refine ⟨2*C,by positivity,fun N M => ?_⟩
  by_contra! h
  have t := sum_lt_sum_of_nonempty (s:=range (N+1)) (nonempty_range_iff.mpr (by omega))
    (fun p _ => h (capePhase p) (cape_phase p).1 (cape_phase p).2)
  rw [sum_const,card_range,nsmul_eq_mul] at t
  have g := t.trans_le (cape_average a N M)
  push_cast at g
  linarith only [g]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_height (n : ℕ) : Real.exp (capeHeight n) = (2:ℝ)^n*4 := by
  rw [capeHeight,harborLeft,add_mul,Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2),two_mul,Real.exp_add,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

lemma cape_above (z : capeHeight n < X) : capeBand n X = 0 := by
  rw [cape_band]
  refine sum_eq_zero fun x h => ?_
  have b : (2:ℝ)^n*4 < x := by
    rw [← cape_height]
    exact (Real.exp_lt_exp.mpr z).trans_le ((strand_ceil X).1.trans
      (by exact_mod_cast (mem_Ico.mp h).1))
  have g : ¬ InLevel n x := fun v => b.not_ge (by exact_mod_cast lake_small v)
  rw [flag_no g,zero_div]

lemma cape_add_left (n : ℕ) : capeHeight (n+1) = capeHeight n + harborLeft := by
  unfold capeHeight
  push_cast
  ring

lemma cape_source_above (z : capeHeight n < X) : capeSource n X = 0 := by
  cases n with
  | zero => exact cape_above z
  | succ n =>
    have y := z
    rw [cape_add_left] at y
    rw [capeSource,capeFault,cape_above z,
      cape_above (by linarith only [y] : capeHeight n < X-harborLeft),
      cape_above (by linarith only [y,harbor_slopes.1,harbor_slopes.2.1] :
        capeHeight n < X+harborRight)]
    norm_num

lemma cape_left (θ : ℝ) (t j : ℕ) :
    capePoint θ (t+1) j - harborLeft = capePoint θ t j := by
  rw [capePoint,capePoint,cape_add_left]
  ring

lemma cape_right (θ : ℝ) (t j : ℕ) :
    capePoint θ (t+1) (j+1) + harborRight = capePoint θ t j := by
  rw [capePoint,capePoint,cape_add_left,Nat.cast_succ,← shore_const.2.2.2.2.2.2.1]
  ring

lemma cape_top (u : 0 ≤ θ) (t : ℕ) :
    capeBand t (capePoint θ (t+1) 0 + harborRight) = 0 := by
  refine cape_above ?_
  rw [capePoint,cape_add_left,Nat.cast_zero,zero_mul]
  linarith only [harbor_slopes.1,harbor_slopes.2.1,u]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_first (u : 0 ≤ θ) (t : ℕ) :
    2*(2^t*2+1) ≤ strandCut (capePoint θ t 0 + shoreWidth) := by
  have g : capeHeight t + shoreWidth ≤ capePoint θ t 0 + shoreWidth := by
    rw [capePoint,Nat.cast_zero,zero_mul];linarith only [u]
  have z := (Real.exp_le_exp.mpr g).trans (strand_ceil _).1
  rw [Real.exp_add,cape_height,shoreWidth,Real.exp_log (by norm_num : (0:ℝ) < 3)] at z
  have h : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  exact_mod_cast (show 2*((2:ℝ)^t*2+1) ≤
    strandCut (capePoint θ t 0+shoreWidth) by
      unfold shoreWidth
      linarith only [h,z])

lemma cape_last (v : θ ≤ shoreWidth) (h : t+4 ≤ M) :
    strandCut (capePoint θ t M + shoreWidth) = 1 := by
  have i : (t:ℝ)+4 ≤ M := by exact_mod_cast h
  have a : ((t:ℝ)+2)*harborLeft ≤ ((t:ℝ)+2)*shoreWidth :=
    mul_le_mul_of_nonneg_left (shore_const.2.1.trans cape_width) (by positivity)
  have p := mul_le_mul_of_nonneg_right i (show 0 ≤ shoreWidth by linarith only [cape_width])
  refine le_antisymm ?_ (strand_cut_pos _)
  rw [strandCut,Nat.ceil_le,Nat.cast_one,Real.exp_le_one_iff,capePoint,capeHeight]
  linarith only [a,v,p]

lemma cape_tile (u : 0 ≤ θ) (v : θ ≤ shoreWidth) (h : t+4 ≤ M) :
    ∑ j ∈ range M, capeBand t (capePoint θ t j) = lakeLevel t := by
  let f (j : ℕ) := ∑ x ∈ range (strandCut (capePoint θ t j+shoreWidth)),
    flag (InLevel t x)/(x:ℝ)
  have p (j : ℕ) : capeBand t (capePoint θ t j) = f j - f (j+1) := by
    unfold f
    rw [cape_band,sum_Ico_eq_sub _ (shoal_le (by linarith only [cape_width])),
      show capePoint θ t (j+1)+shoreWidth=capePoint θ t j by
        unfold capePoint;push_cast;ring]
  have e : f M = 0 := by unfold f;rw [cape_last v h];simp
  have b : f 0 = lakeLevel t := lake_extend_div (cape_first u t)
  simp_rw [p]
  rw [sum_range_sub',e,b,sub_zero]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeJump : ℕ → ℝ
  | 0 => lakeLevel 0
  | t+1 => lakeLevel (t+1) - lakeLevel t

lemma cape_jump_sum (n : ℕ) : ∑ t ∈ range (n+1), capeJump t = lakeLevel n := by
  rw [sum_range_succ']
  simp_rw [capeJump]
  rw [sum_range_sub,sub_add_cancel]

lemma cape_jump_abs : Summable capeJump := by
  rw [← summable_nat_add_iff 1]
  exact lake_variation

/-- All signed sources at a fixed date add up to the exact change
in reciprocal mass, including the base date at the root. -/
theorem cape_balance (u : 0 ≤ θ) (v : θ ≤ shoreWidth) (h : t+4 ≤ M) :
    ∑ j ∈ range M, capeSource t (capePoint θ t j) = capeJump t := by
  cases t with
  | zero => exact cape_tile u v h
  | succ t =>
    obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    have r : ∑ j ∈ range (M+1), capeBand t (capePoint θ (t+1) j+harborRight) = lakeLevel t := by
      rw [sum_range_succ',cape_top u,add_zero]
      simp_rw [cape_right]
      exact cape_tile u v (by omega)
    simp only [capeSource,capeFault,cape_left,sum_sub_distrib,← sum_div,sum_add_distrib]
    rw [cape_tile u v h,cape_tile u v (show t+4 ≤ M+1 by omega),r,capeJump]
    ring

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

/-- Duhamel expansion of the arrival masses. -/
lemma cape_expand (r : ℕ) (X : ℝ) :
    capeBand r X = ∑ t ∈ range (r+1), shoreWalk (r-t) (capeSource t) X := by
  induction r generalizing X with
  | zero => simp [capeSource,shoreWalk]
  | succ r ih =>
    rw [sum_range_succ,Nat.sub_self,shoreWalk]
    have h : ∑ t ∈ range (r+1), shoreWalk (r+1-t) (capeSource t) X =
        (capeBand r (X-harborLeft) + capeBand r (X+harborRight))/2 := by
      rw [ih,ih,← sum_add_distrib,sum_div]
      refine sum_congr rfl fun t g => ?_
      have v := mem_range.mp g
      rw [show r+1-t=r-t+1 by omega,shoreWalk]
    rw [h,capeSource,capeFault]
    ring

noncomputable def capeProb (n m i : ℕ) :=
  if i ≤ m then shoreProb n (m-i) else 0

lemma cape_clock (q : n+t+2 = 2*m) (θ : ℝ) (j : ℕ) :
    shoreSite n j (scale*↑(2*m:ℕ)+θ) =
    θ+capeHeight t + ((j:ℝ)-m)*shoreWidth := by
  obtain ⟨_,_,_,_,_,_,h,s⟩ := shore_const
  have v : (n:ℝ)+t+2 = 2*m := by exact_mod_cast q
  rw [shoreSite,capeHeight,← h,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -harborLeft*v - m*s

lemma cape_center (q : n+t+2 = 2*m) (θ : ℝ) (e : j ≤ m) :
    shoreSite n (m-j) (scale*↑(2*m:ℕ)+θ) = capePoint θ t j := by
  rw [cape_clock q,capePoint,Nat.cast_sub e]
  ring

lemma cape_side (q : n+t+2 = 2*m) (u : 0 ≤ θ) (e : m < j) :
    capeSource t (shoreSite n j (scale*↑(2*m:ℕ)+θ)) = 0 := by
  rw [cape_clock q]
  have z : (m:ℝ) < j := by exact_mod_cast e
  have b := mul_pos (sub_pos.mpr z) (show 0 < shoreWidth by linarith only [cape_width])
  exact cape_source_above (by linarith only [u,b])

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_frame (q : n+t+2 = 2*m) (u : 0 ≤ θ) (l : m+1 ≤ M) :
    shoreWalk n (capeSource t) (scale*↑(2*m:ℕ)+θ) =
    ∑ i ∈ range M, capeProb n m i*capeSource t (capePoint θ t i) := by
  let f (j : ℕ) := shoreProb n j * capeSource t (shoreSite n j (scale*↑(2*m:ℕ)+θ))
  have g : ∀ j ≥ n+1, f j = 0 := by
    intro j h
    unfold f
    rw [shoreProb,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_div,zero_mul]
  have h : ∀ j ≥ m+1, f j = 0 := by
    intro j e
    unfold f
    rw [cape_side q u e,mul_zero]
  have e : ∑ j ∈ range (n+1), f j = ∑ j ∈ range (m+1), f j :=
    (finite_defect g (show n+1 ≤ n+m+1 by omega)).symm.trans (finite_defect h (by omega))
  rw [shore_row]
  change (∑ j ∈ range (n+1), f j) = _
  rw [e,← sum_range_reflect f (m+1)]
  have w : ∀ i ≥ m+1, capeProb n m i*capeSource t (capePoint θ t i) = 0 := by
    intro i p
    rw [capeProb,ite_eq_right (by omega),zero_mul]
  rw [finite_defect w l]
  refine sum_congr rfl fun i a => ?_
  have b : i ≤ m := Nat.le_of_lt_succ (mem_range.mp a)
  unfold f
  rw [Nat.add_sub_cancel,capeProb,ite_eq_left b,cape_center q θ b]

theorem cape_identity (v : 0 < m) (u : 0 ≤ θ) (l : m+1 ≤ M) :
    capeBand (2*m-2) (scale*↑(2*m:ℕ)+θ) =
    ∑ t ∈ range (2*m-2+1), ∑ j ∈ range M,
      capeProb (2*m-2-t) m j * capeSource t (capePoint θ t j) := by
  rw [cape_expand]
  refine sum_congr rfl fun t a => ?_
  have b := mem_range.mp a
  exact cape_frame (by omega) u l

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_once : ShoalOnce (· = 4) := by
  apply shoal_single
  intro n h
  have t := ((fir_entry (n+1) 4).mpr h).2
  have e := ((fir_entry 0 4).mpr rfl).2
  omega

lemma cape_band_four (m : ℕ) :
    capeBand (2*m-2) (scale*↑(2*m:ℕ)) = coastFour m := by
  obtain ⟨i,j⟩ := strand_dates m
  rw [cape_band,i,j,coastFour]
  refine sum_congr rfl fun x _ => ?_
  unfold flag InLevel
  split <;> simp

lemma cape_move :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop, ∀ θ : ℝ, 0 ≤ θ → θ ≤ shoreWidth →
    (m:ℝ)*|capeBand (2*m-2) (scale*↑(2*m:ℕ)+θ)-coastFour m| ≤ B := by
  obtain ⟨D,C,d,c,a⟩ := shoal_step
  obtain ⟨E,B,_,b,o⟩ := shoal_variation
  refine ⟨128*(2*(B+2)+2*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (64*(D+E))] with m h
  intro θ u v
  let k := m/64
  have z : 0 < k := by unfold k;omega
  have e : (m:ℝ) ≤ 128*(k:ℝ) := by exact_mod_cast (show m ≤ 128*k by unfold k;omega)
  have f : 64*(k:ℝ) ≤ m := by exact_mod_cast (show 64*k ≤ m by unfold k;omega)
  have t : 8*(k:ℝ) ≤ scale*↑(2*m:ℕ) := by
    push_cast
    linarith only [f,Nat.cast_nonneg (α:=ℝ) m,
      mul_le_mul_of_nonneg_right creek_scale (Nat.cast_nonneg (α:=ℝ) m)]
  have g : DuneGap (· = 4) ⌈√(k:ℝ)⌉₊ := fun x p i _ => cape_once x p i
  have r := coast_smooth a c.le o b.le u v (show D ≤ k by unfold k;omega)
    (show E ≤ k by unfold k;omega) (show 3*k ≤ 2*m-2 by unfold k;omega) t z g (Nat.le_ceil _)
  rw [← cape_band_four]
  exact (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left r (by norm_num))

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

/-- A purely binomial test on candidate weights, independent of the
Collatz dynamics. -/
def CapeMatch (m : ℕ) (B : ℝ) (w : ℕ → ℝ) :=
  ∀ (t j : ℕ), t+2 ≤ 2*m → ∀ θ : ℝ, 0 ≤ θ → θ < shoreWidth →
    (m:ℝ)*|capeProb (2*m-2-t) m j-w t| ≤ B*(1+|capePoint θ t j|)

noncomputable def capeReadout (m : ℕ) (w : ℕ → ℝ) :=
  ∑ t ∈ range (2*m-2+1), w t*capeJump t

lemma cape_readout (a : CapeMatch m B w) (h : 0 < m)
    (u : 0 ≤ θ) (v : θ < shoreWidth) (l : 2*m+4 ≤ M) :
    (m:ℝ)*|capeBand (2*m-2) (scale*↑(2*m:ℕ)+θ) - capeReadout m w| ≤
      B*capeScore (2*m-2+1) M θ := by
  rw [cape_identity h u (by omega : m+1 ≤ M),capeReadout,← sum_sub_distrib,
    capeScore,mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg (α:=ℝ) m)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t b => ?_
  have f := mem_range.mp b
  rw [← cape_balance u v.le (by omega : t+4 ≤ M),mul_sum,← sum_sub_distrib,capeRow,mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg (α:=ℝ) m)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sub_mul,abs_mul,capeLoad,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a t j (by omega) θ u v) (abs_nonneg _)

/-- Test *any* candidate weight family using only the binomial
estimate above. The final bound has no unknown convergence rate. -/
theorem cape_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ B : ℝ, 0 ≤ B →
      ∀ w : ℕ → ℝ, CapeMatch m B w →
        (m:ℝ)*|coastFour m - capeReadout m w| ≤ C*(1+B) := by
  obtain ⟨A,c,d⟩ := cape_select
  obtain ⟨U,p,g⟩ := cape_move
  refine ⟨A+U,by positivity,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with m e h
  intro B b w a
  obtain ⟨θ,u,v,z⟩ := d (2*m-2+1) (2*m+4)
  have f := (cape_readout a h u v le_rfl).trans (mul_le_mul_of_nonneg_left z b)
  have t := e θ u v.le
  rw [abs_sub_comm] at t
  have i := mul_le_mul_of_nonneg_left (abs_sub_le (coastFour m)
    (capeBand (2*m-2) (scale*↑(2*m:ℕ)+θ)) (capeReadout m w)) (Nat.cast_nonneg (α:=ℝ) m)
  rw [mul_add] at i
  exact i.trans ((add_le_add t f).trans (by linarith only [c,mul_nonneg p.le b]))

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_rise (a : j ≤ i) (b : i ≤ n/2) : shoreProb n j ≤ shoreProb n i := by
  rw [shoreProb,shoreProb]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have f : n.choose j ≤ n.choose i := by
    induction i, a using Nat.le_induction with
    | base => exact le_rfl
    | succ i e ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact_mod_cast f

lemma cape_reflect (h : j ≤ n) : shoreProb n (n-j) = shoreProb n j := by
  rw [shoreProb,shoreProb,Nat.choose_symm h]

lemma cape_unimodal (a : j ≤ i) (b : i ≤ n-j) (h : j ≤ n) :
    shoreProb n j ≤ shoreProb n i := by
  by_cases g : i ≤ n/2
  · exact cape_rise a g
  rw [← cape_reflect (show i ≤ n by omega)]
  exact cape_rise (by omega) (by omega)

lemma cape_half (a : j ≤ n/2) : ((n:ℝ)-2*j)*shoreProb n j ≤ 1 := by
  have v : j ≤ n := by omega
  have h : ∑ i ∈ Ico j (n-j), shoreProb n j ≤ ∑ i ∈ range (n+1), shoreProb n i := by
    refine (sum_le_sum (g:=fun i => shoreProb n i) ?_).trans ?_
    · intro i d
      have e := mem_Ico.mp d
      exact cape_unimodal e.1 e.2.le v
    exact sum_le_sum_of_subset_of_nonneg (fun i d => mem_range.mpr
      (by have := mem_Ico.mp d;omega)) fun _ _ _ => shore_nn ..
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,shore_one,
    Nat.cast_sub (by omega : j ≤ n-j),Nat.cast_sub v] at h
  linarith only [h]

lemma cape_peak (n j : ℕ) : |shoreZ n j| * shoreProb n j ≤ 1 := by
  by_cases z : n < j
  · simp [shoreProb,Nat.choose_eq_zero_of_lt z]
  have u : j ≤ n := by omega
  by_cases l : j ≤ n/2
  · have e : 2*(j:ℝ) ≤ n := by exact_mod_cast (show 2*j ≤ n by omega)
    rw [shoreZ,abs_of_nonpos (sub_nonpos.mpr e)]
    linarith only [cape_half l]
  have e : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
  have p := cape_half (show n-j ≤ n/2 by omega)
  rw [cape_reflect u,Nat.cast_sub u] at p
  rw [shoreZ,abs_of_nonneg (sub_nonneg.mpr e)]
  linarith only [p]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

noncomputable def capeZ (n m j : ℕ) := 2*((m:ℝ)-j)-n

lemma cape_atom (n m j : ℕ) :
    shoreMean n (fun i => flag (i+j=m)) = capeProb n m j := by
  by_cases a : j ≤ m
  · rw [capeProb,ite_eq_left a,shoreMean]
    by_cases b : m-j ≤ n
    · rw [sum_eq_single_of_mem (m-j) (mem_range.mpr (by omega))]
      · simp [flag,Nat.sub_add_cancel a]
      intro i _ z
      rw [flag_no (by omega : i+j ≠ m),mul_zero]
    rw [shoreProb,Nat.choose_eq_zero_of_lt (by omega : n < m-j),Nat.cast_zero,zero_div]
    refine sum_eq_zero fun i u => ?_
    have l := mem_range.mp u
    rw [flag_no (by omega : i+j ≠ m),mul_zero]
  rw [capeProb,ite_eq_right a,shoreMean]
  refine sum_eq_zero fun i _ => ?_
  rw [flag_no (by omega : i+j ≠ m),mul_zero]

lemma cape_atom_z (n m j : ℕ) :
    shoreMean n (fun i => shoreZ n i*flag (i+j=m)) = capeZ n m j*capeProb n m j := by
  have e : (fun i => shoreZ n i*flag (i+j=m)) = fun i => capeZ n m j*flag (i+j=m) := by
    funext i
    by_cases h : i+j=m
    · subst m
      rw [shoreZ,capeZ,Nat.cast_add,add_sub_cancel_right]
    rw [flag_no h,mul_zero,mul_zero]
  rw [e,shore_mean_mul,cape_atom]

lemma cape_prob_nn (n m j : ℕ) : 0 ≤ capeProb n m j := by
  unfold capeProb
  split
  · exact shore_nn ..
  exact le_rfl

lemma cape_prob_at_most (n m j : ℕ) : capeProb n m j ≤ 1 := by
  rw [← cape_atom,← shore_mean_const n 1]
  exact shore_mean_le _ fun _ _ => (flag_bounds _).2

lemma cape_line (n m j : ℕ) : |capeZ n m j| * capeProb n m j ≤ 1 := by
  by_cases a : j ≤ m
  · have e := cape_peak n (m-j)
    rw [shoreZ,Nat.cast_sub a] at e
    rw [capeProb,ite_eq_left a]
    exact e
  rw [capeProb,ite_eq_right a,mul_zero]
  norm_num

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_adjacent (n m j : ℕ) :
    ((n:ℝ)+1)*|capeProb n m (j+1)-capeProb n m j| ≤ 2 := by
  have g : (fun i : ℕ => flag (i+1+j=m)) = fun i => flag (i+(j+1)=m) := by
    funext i
    rw [show i+1+j=i+(j+1) by omega]
  have z := shore_diff n (fun i => flag (i+j=m))
  rw [cape_atom_z,shore_mean_sub,g,cape_atom,cape_atom] at z
  have h := cape_line (n+1) m j
  rw [← abs_of_nonneg (cape_prob_nn (n+1) m j),← abs_mul,z,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)/2)] at h
  linarith only [h]

lemma cape_le_slope (n m : ℕ) (g : i ≤ j) :
    ((n:ℝ)+1)*|capeProb n m j-capeProb n m i| ≤ 2*((j:ℝ)-i) := by
  induction j, g using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h := mul_le_mul_of_nonneg_left (abs_sub_le (capeProb n m (j+1))
      (capeProb n m j) (capeProb n m i)) (by positivity : 0 ≤ (n:ℝ)+1)
    rw [Nat.cast_succ]
    linarith only [cape_adjacent n m j,h,ih]

lemma cape_slope (n m i j : ℕ) :
    ((n:ℝ)+1)*|capeProb n m j-capeProb n m i| ≤ 2*|(j:ℝ)-i| := by
  rcases le_total i j with p|p
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast p : (i:ℝ) ≤ j))]
    exact cape_le_slope n m p
  rw [abs_sub_comm,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast p : (j:ℝ) ≤ i))]
  have e := cape_le_slope n m p
  linarith only [e]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

lemma cape_point_phase (t : ℕ) :
    capePoint 0 t (capeIndex (t+2)) = capePhase (t+2) := by
  unfold capePoint capePhase capeHeight
  push_cast
  ring

lemma cape_point_shift (u : 0 ≤ θ) (v : θ < shoreWidth) (t j : ℕ) :
    |(j:ℝ)-capeIndex (t+2)| ≤ 4+|capePoint θ t j| := by
  have a : ((j:ℝ)-capeIndex (t+2))*shoreWidth =
      θ+capePhase (t+2)-capePoint θ t j := by
    rw [← cape_point_phase]
    unfold capePoint
    ring
  obtain ⟨i,p⟩ := cape_phase (t+2)
  have f := shore_const.2.2.2.2.2.1
  refine (le_mul_of_one_le_right (abs_nonneg _) cape_width).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ shoreWidth by linarith only [cape_width]),← abs_mul,a]
  refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
  rw [abs_of_nonneg (add_nonneg u i)]
  linarith only [v,p,f]

lemma cape_point_clock (h : n+t+2 = 2*m) (θ : ℝ) (j : ℕ) :
    2*capePoint θ t j = 2*θ + 2*scale*((t:ℝ)+2) + capeZ n m j * shoreWidth := by
  obtain ⟨_,_,_,_,_,_,e,a⟩ := shore_const
  have f : (n:ℝ)+t+2=2*m := by exact_mod_cast h
  rw [capePoint,capeHeight,capeZ,← e]
  linear_combination ((t:ℝ)+2)*a + (harborLeft+harborRight)*f

lemma cape_lag (h : n+t+2 = 2*m) (q : n ≤ m) (u : 0 ≤ θ) (j : ℕ) :
    (m:ℝ)*capeProb n m j ≤ 8*(1+|capePoint θ t j|) := by
  have a : (m:ℝ) ≤ t+2 := by exact_mod_cast (show m ≤ t+2 by omega)
  have e := mul_le_mul_of_nonneg_right creek_scale (by positivity : 0 ≤ (t:ℝ)+2)
  have b : -(capeZ n m j * shoreWidth) ≤ 2*|capeZ n m j| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_of_nonneg (by linarith only [cape_width] : 0 ≤ shoreWidth),mul_comm]
    exact mul_le_mul_of_nonneg_right shore_const.2.2.2.2.2.1 (abs_nonneg _)
  have d : (m:ℝ) ≤ 8*(|capePoint θ t j|+|capeZ n m j|) := by
    linarith only [a,e,b,u,cape_point_clock h θ j,le_abs_self (capePoint θ t j)]
  have g := mul_le_mul_of_nonneg_right d (cape_prob_nn n m j)
  have v := mul_le_of_le_one_right (abs_nonneg (capePoint θ t j)) (cape_prob_at_most n m j)
  linarith only [g,v,cape_line n m j]

end CollatzConjecture.Ceiling.InverseLevelKernel

namespace CollatzConjecture.Ceiling.InverseLevelKernel
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation HarmonicCentral FiniteReturnAgreement CentralFirstArrival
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

variable {F₁ : ℝ → ℝ} {a₀ b₀ : ℕ → ℝ} {Q : ℝ → ℕ → ℝ}

/-- Raw probability weight. In the late part of the sum the selected
column can be outside the row. Its weight is then zero. -/
noncomputable def capeKernel (m t : ℕ) :=
  capeProb (2*m-2-t) m (capeIndex (t+2))

lemma cape_match (m : ℕ) : CapeMatch m 32 (capeKernel m) := by
  intro t j d θ u v
  let n := 2*m-2-t
  let i := capeIndex (t+2)
  change (m:ℝ)*|capeProb n m j-capeProb n m i| ≤ _
  rcases le_total m n with l|l
  · have a : (m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show m ≤ n+1 by omega)
    have h := (mul_le_mul_of_nonneg_right a
      (abs_nonneg (capeProb n m j-capeProb n m i))).trans (cape_slope n m i j)
    have e : |(j:ℝ)-i| ≤ 4+|capePoint θ t j| := cape_point_shift u v t j
    linarith only [h,e,abs_nonneg (capePoint θ t j)]
  have h : n+t+2 = 2*m := by unfold n;omega
  have a := cape_lag h l u j
  have b := cape_lag h l (le_refl 0) i
  have c : capePoint 0 t i = capePhase (t+2) := cape_point_phase t
  rw [c,abs_of_nonneg (cape_phase (t+2)).1] at b
  have w := mul_le_mul_of_nonneg_left (abs_sub (capeProb n m j) (capeProb n m i))
    (Nat.cast_nonneg (α:=ℝ) m)
  rw [abs_of_nonneg (cape_prob_nn n m j),abs_of_nonneg (cape_prob_nn n m i)] at w
  linarith only [a,b,w,(cape_phase (t+2)).2,shore_const.2.2.2.2.2.1,
    abs_nonneg (capePoint θ t j)]

noncomputable def capeModel (m : ℕ) := capeReadout m (capeKernel m)

/-- The absolute error of the raw model is O(1/m). All arguments
are finite and require no convergence rate for the inverse levels. -/
theorem cape_rate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    (m:ℝ)*|coastFour m - capeModel m| ≤ C := by
  obtain ⟨C,c,h⟩ := cape_transfer
  refine ⟨C*(1+32),by positivity,?_⟩
  filter_upwards [h] with m u
  exact u 32 (by norm_num) _ (cape_match m)

end CollatzConjecture.Ceiling.InverseLevelKernel
