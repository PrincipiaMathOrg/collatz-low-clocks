import Collatz.Community.Ledger.RelativeOctaveMean
import Collatz.Community.Ledger.SimultaneousPassageClock
import Collatz.Community.Ledger.PositiveStopTail
import Collatz.Community.Ledger.OrdinarySurvivalLimit
import Collatz.Community.Ledger.UniformSurvivalClock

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
# Relative comparison in either size order after subtracting the clock centres

For Eric Hou's question on renewal estimates and changing entry sets.
Based on RelativeOctaveMean, SimultaneousPassageClock, PositiveStopTail
and the project density and first-passage results. Thanks to Sven Ullrich,
Ryan Sandford, Eric Hou, jtsonis and Lech Mazur for key inputs.

Let V(L,n) be the fraction of [16,2^L] staying above 15 through
shortcut date n. Write r(L,n)=lambda*n-L*log 2, lambda=log(4/3)/2.
For an integer a>=0 put W(L)=gustWidth (2*a) L, of order
sqrt((L+1)*log(L+1)), with constant independent of epsilon.

* gust_law. Extend the relative comparison to positive samples.
* gust_sharp. For every fixed 0<epsilon<=1, uniformly in n and s
  for large L, writing P(s) for the normalized remaining mass of
  the positive stop law, with errors bounded by C/L^a,
     r(L,n) <= lambda*s-W(L) implies V(L,n) >= (1-epsilon)*P(s)-error,
     r(L,n) >= lambda*s+W(L) implies V(L,n) <= (1+epsilon)*P(s)+error.
  Also V(L,n) >= 1-error if r(L,n) <= -W(L).
* gust_compare. For all epsilon>0, all large L,M in EITHER order
  and all t,n with r(M,n) >= r(L,t)+W(L)+W(M)+1,
     V(M,n) <= (1+epsilon)*V(L,t) + C/L^a + C/M^a.

This sharpens the factor and timing in ReciprocalSurvivalRate.
There is no assertion of a summable survival tail or of uniform
constants as epsilon decreases.
-/

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_sum (g : ∀ i, 0 ≤ f i) (h : ∀ i, |f i| ≤ 1) (p : 0 ≤ ρ) (r : ρ ≤ 1)
    (b : 0 ≤ B)
    (q : ∀ j ≥ k, |(∑ x ∈ Ico (2^j) (2*2^j), f x) / ((2:ℝ)^j) - ρ| ≤ B) :
    ∀ j ≥ k, |(∑ x ∈ range (2^j), f x) - ρ * (2:ℝ)^j| ≤ 2^k + B*2^j := by
  intro j u
  induction j,u using Nat.le_induction with
  | base =>
    have t : 0 ≤ ∑ x ∈ range (2^k), f x := sum_nonneg fun _ _ => g _
    have w : (∑ x ∈ range (2^k), f x) ≤ (2:ℝ)^k := by
      refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun x _ => (le_abs_self _).trans (h x))).trans_eq ?_
      simp
    rw [abs_le]
    have a := mul_le_of_le_one_left (by positivity : 0 ≤ (2:ℝ)^k) r
    have d : 0 ≤ ρ * (2:ℝ)^k := by positivity
    have c : 0 ≤ B * (2:ℝ)^k := by positivity
    constructor <;> linarith only [t,w,a,d,c]
  | succ j u ih =>
    have v := q j u
    rw [sum_Ico_eq_sub _ (show (2:ℕ)^j ≤ 2*2^j by omega),div_sub' (by positivity : (2:ℝ)^j ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j),div_le_iff₀ (by positivity)] at v
    rw [pow_succ',pow_succ',abs_le]
    have z := abs_le.mp ih
    rw [abs_le] at v
    constructor <;> linarith only [z.1,z.2,v.1,v.2]

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_difference (P : ℕ → Prop) (n : ℕ) :
    |positiveStartsFraction P n - Av (fun x => flag (P x)) n| ≤ 1/(n:ℝ) := by
  let f := fun x => flag (P x)
  have e : positiveStartsFraction P n = (∑ x ∈ range n, f (x+1))/n := by
    simp only [positiveStartsFraction,f,flag,sum_boole]
  have w : (∑ x ∈ range n, f (x+1)) - ∑ x ∈ range n, f x = f n - f 0 := by
    have l := sum_range_succ f n
    rw [sum_range_succ'] at l
    linarith
  change |positiveStartsFraction P n - Av f n| ≤ _
  rw [e,Av,← sub_div,w,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have i : 0 ≤ f n ∧ f n ≤ 1 := flag_bounds _
  have j : 0 ≤ f 0 ∧ f 0 ≤ 1 := flag_bounds _
  rw [abs_le]
  constructor <;> linarith only [i,j]

lemma gust_total (p : 0 ≤ ρ) (r : ρ ≤ 1) (b : 0 ≤ B)
    (q : ∀ j ≥ k, |(∑ x ∈ Ico (2^j) (2*2^j), flag (P x)) / ((2:ℝ)^j) - ρ| ≤ B)
    (d : k+t ≤ L) :
    |positiveStartsFraction P (2^L) - ρ| ≤ B + 2/(2:ℝ)^t := by
  let f := fun x => flag (P x)
  have g : ∀ x, 0 ≤ f x := fun _ => (flag_bounds _).1
  have u := gust_sum g (delta_flag P) p r b q L (by omega)
  have h := gust_difference P (2^L)
  refine (abs_sub_le _ (Av f (2^L)) _).trans ((add_le_add h (le_refl _)).trans ?_)
  rw [Av]
  change 1/(↑((2:ℕ)^L):ℝ) + |(∑ x ∈ range (2^L), f x)/↑((2:ℕ)^L)-ρ| ≤ _
  push_cast
  have l : (2:ℝ)^k * 2^t ≤ 2^L := by
    rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) d
  have z : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  rw [div_sub' (by positivity : (2:ℝ)^L ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^L),
    ← add_div,div_le_iff₀ (by positivity),add_mul,div_mul_eq_mul_div]
  have x : (2:ℝ)*2^k ≤ 2*2^L/2^t := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left l (by norm_num))
  rw [mul_comm ((2:ℝ)^L) ρ]
  linarith only [x,u,z]

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
/-- A relative estimate on the positive sample for every stable event. -/
theorem gust_law (a : ℕ) (e : 0 < ε) :
    ∃ (D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
    ∀ t L H, D ≤ t → 6*t ≤ L → H ≤ 2^(3*t) →
      ∀ P : ℕ → Prop, facetStable H P → ∀ ρ, facetMean P ρ →
        |positiveStartsFraction P (2^L) - ρ| ≤ ε*ρ + C/(t:ℝ)^a := by
  obtain ⟨D,l,h⟩ := wind_octave a e
  obtain ⟨A,p,g⟩ := gulf_exp a 1 (by decide)
  refine ⟨D,ε+2*A,l,by positivity,?_⟩
  intro t L H d u v P s ρ b
  have z : ρ ≤ 1 := le_of_tendsto' (show Tendsto (positiveStartsFraction P) atTop (𝓝 ρ) from b)
    (fun n => prob_le n P)
  have f : ∀ i ≥ 5*t,
      |(∑ x ∈ Ico (2^i) (2*2^i), flag (P x)) / ((2:ℝ)^i) - ρ| ≤ ε*(ρ+1/(t:ℝ)^a) := by
    intro i r
    have q : 2^(2*t)*H ≤ 2^i := by
      refine (Nat.mul_le_mul_left _ v).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h _ _ _ d r q _ (fun x => (flag_bounds _).1) (delta_flag P) (skerry_stable s)
      _ b.nn (skerry_mean b)
  have y := gust_total (P:=P) (L:=L) (t:=t) b.nn z
    (mul_nonneg e.le (add_nonneg b.nn (by positivity))) f (by omega)
  have t₀ : 0 < t := by omega
  have o := (gulf_one t₀ t).trans (g t t t₀ (by omega))
  rw [add_div,mul_div_assoc]
  rw [mul_add,mul_one_div] at y
  rw [show (2:ℝ)/2^t = 2 * (1/2^t) by ring] at y
  linarith only [o,y]

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
/-- Clock widths in logarithmic units. -/
noncomputable def gustUnit (L : ℕ) := driftUnit (L+1)
noncomputable def gustBand (a L : ℕ) := (240*((a:ℝ)+1) + 3)*gustUnit L
noncomputable def gustWidth (a L : ℕ) := (240*((a:ℝ)+1) + 303)*gustUnit L

lemma gust_root (l : 3 ≤ L) (g : k^2 ≤ L) : (k:ℝ) ≤ gustUnit L := by
  have v : (3:ℝ) ≤ (↑(L+1:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ L+1 by omega)
  have f : 1 ≤ Real.log (↑(L+1:ℕ):ℝ) :=
    le_trans (by linarith only [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) v)
  apply le_of_sq_le_sq _ (drift_unit_nn _)
  rw [drift_sq (by omega)]
  exact (show (k:ℝ)^2 ≤ (↑(L+1:ℕ):ℝ) by exact_mod_cast (show k^2 ≤ L+1 by omega)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) f)

lemma gust_drift (a : ℕ) (u : L ≤ j+k) (q : j ≤ L) (l : 3 ≤ L) (g : k^2 ≤ L)
    (e : |scale*t-(((j:ℝ)+1)-k)*Real.log 2| ≤ driftBudget a (j+1)) :
    |scale*t-(L:ℝ)*Real.log 2| ≤ gustBand a L := by
  have v : (L:ℝ) ≤ (j:ℝ)+k := by exact_mod_cast u
  have w : (j:ℝ) ≤ L := by exact_mod_cast q
  have f : driftUnit (j+1) ≤ gustUnit L := by
    have r : (↑(j+1:ℕ):ℝ) ≤ (↑(L+1:ℕ):ℝ) := by exact_mod_cast (by omega : j+1 ≤ L+1)
    exact Real.sqrt_le_sqrt (mul_le_mul r (Real.log_le_log (by positivity) r)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j+1))) (Nat.cast_nonneg _))
  have a₀ := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (240:ℝ)*(a+1))
  have h := gust_root l g
  have m : 1 ≤ gustUnit L := drift_unit_large (by omega)
  have z := Real.log_pos (by norm_num : (1:ℝ)<2)
  have t₀ : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have r := mul_le_mul_of_nonneg_right
    (by linarith only [v] : (L:ℝ)-((j:ℝ)+1-k) ≤ 2*k+1) z.le
  have s := mul_le_mul_of_nonneg_right
    (by linarith only [w,Nat.cast_nonneg (α:=ℝ) k] :
      (j:ℝ)+1-k-L ≤ 2*k+1) z.le
  have d := mul_le_of_le_one_right (by positivity : 0 ≤ 2*(k:ℝ)+1) t₀
  rw [driftBudget,abs_le] at e
  rw [gustBand,abs_le]
  constructor <;> linarith only [e.1,e.2,h,m,r,s,d,a₀]

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
def GustLoss (a k L x : ℕ) := x < 2^(L-k) ∨ DriftOutside a k x

def gustFloor (k : ℕ) := 2^k - 1

lemma gust_floor (d : 2 ≤ k) :
    2 ≤ gustFloor k ∧ 2^k = gustFloor k + 1 ∧ kk (gustFloor k) ≤ k := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) d
  have f : gustFloor k < 2^k := by unfold gustFloor;omega
  have g : gustFloor k < 3^k := f.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h : 0 < gustFloor k := by unfold gustFloor;omega
  exact ⟨by unfold gustFloor;omega,by unfold gustFloor;omega,
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow h.ne' g)⟩

open MovingLanding (entry entry_at)

theorem gust_window (l : 3 ≤ L) (g : k^2 ≤ L) (d : 2 ≤ k) (p : x ≤ 2^L)
    (u : ¬ GustLoss a k L x) :
    ∃ t, entry (gustFloor k) x = T^[t] x ∧
      |scale*t-(L:ℝ)*Real.log 2| ≤ gustBand a L ∧ ∀ j < t, 2^k ≤ T^[j] x := by
  obtain ⟨r,s⟩ := not_or.mp u
  have t : 0 < x := lt_of_lt_of_le (by positivity) (le_of_not_gt r)
  let j := Nat.log 2 x
  have w : 2^j ≤ x := Nat.pow_log_le_self _ t.ne'
  have b : x < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have f : L-k ≤ j := Nat.le_log_of_pow_le (by decide) (le_of_not_gt r)
  have z : j ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (w.trans p)
  have h : 2*k ≤ L := by nlinarith
  have e : DriftWindow a k j x := by
    by_contra v
    exact s ⟨k,le_rfl,j,by omega,w,b,v⟩
  obtain ⟨i,y,⟨q,m,o⟩,v⟩ := e
  have j₀ := (gust_floor d).2.1
  refine ⟨i,entry_at (by omega) ?_,gust_drift a (by omega) z l g v,o⟩
  intro r t
  specialize o r t
  omega

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_scale : scale ≤ 1 := by
  rw [drift_scale]
  linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]

lemma gust_slack (l : 3 ≤ L) (g : k^2 ≤ L) (a : ℕ) :
    scale*32 + gustBand a L ≤ gustWidth a L ∧
    scale*(300*(k:ℝ)) + gustBand a L ≤ gustWidth a L := by
  have m : 1 ≤ gustUnit L := drift_unit_large (by omega)
  have f := mul_le_of_le_one_left (by positivity : 0 ≤ 300*(k:ℝ)) gust_scale
  rw [gustBand,gustWidth]
  constructor <;> linarith only [gust_scale, m,f,gust_root l g]

lemma gust_before (l : 3 ≤ L) (v : |scale*t-(L:ℝ)*Real.log 2| ≤ gustBand a L)
    (q : scale*n+gustWidth a L ≤ (L:ℝ)*Real.log 2+scale*s) :
    32+n ≤ s+t := by
  have e := (gust_slack (k:=0) l (by simp) a).1
  have w : (32:ℝ)+n ≤ (s:ℝ)+t :=
    (mul_le_mul_iff_right₀ scale_pos).mp (by linarith only [e,(abs_le.mp v).1,q])
  exact_mod_cast w

lemma gust_after (l : 3 ≤ L) (g : k^2 ≤ L) (d : 2 ≤ k)
    (v : |scale*t-(L:ℝ)*Real.log 2| ≤ gustBand a L)
    (q : (L:ℝ)*Real.log 2+scale*s+gustWidth a L ≤ scale*n) :
    s+300*kk (gustFloor k)+t ≤ n := by
  have w : (s:ℝ)+300*k+t ≤ (n:ℝ) :=
    (mul_le_mul_iff_right₀ scale_pos).mp
      (by linarith only [(gust_slack l g a).2,(abs_le.mp v).2,q])
  have u : s+300*k+t ≤ n := by exact_mod_cast w
  have f := (gust_floor d).2.2
  omega

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
open MovingLanding (entry entry_at)

lemma gust_start (l : 3 ≤ L) (g : k^2 ≤ L) (d : 4 ≤ k)
    (q : scale*n+gustWidth a L ≤ (L:ℝ)*Real.log 2)
    (p : x ≤ 2^L) (u : ¬ GustLoss a k L x) :
    BankSafe n x := by
  obtain ⟨t,_,v,w⟩ := gust_window l g (by omega) p u
  have f : 32+n ≤ 0+t := gust_before (s:=0) l v (by simpa using q)
  intro j r
  exact lt_of_lt_of_le ((by decide : 15 < 2^4).trans_le
    (Nat.pow_le_pow_right (by decide) d)) (w _ (by omega))

lemma gust_early (l : 3 ≤ L) (g : k^2 ≤ L) (d : 2 ≤ k)
    (q : scale*n+gustWidth a L ≤ (L:ℝ)*Real.log 2+scale*s)
    (r : 0 < x) (p : x ≤ 2^L) (u : ¬ GustLoss a k L x)
    (w : EstuaryLate (gustFloor k) s x) : BankSafe n x := by
  obtain ⟨t,e,v,_⟩ := gust_window l g d p u
  have f := gust_before l v q
  intro j z
  by_contra y
  have h : Settled 32 (T^[j] x) := pilot_bottom (shortcutIterate_pos r j) (by omega)
  have c : Settled (32+j) x := by simpa only [Settled,Function.iterate_add_apply] using h
  apply w
  rw [Settled,e,← Function.iterate_add_apply]
  exact estuary_future c (by omega)

lemma gust_late (l : 3 ≤ L) (g : k^2 ≤ L) (d : 2 ≤ k)
    (q : (L:ℝ)*Real.log 2+scale*s+gustWidth a L ≤ scale*n)
    (p : x ≤ 2^L) (u : ¬ GustLoss a k L x) (w : BankSafe n x) :
    EstuaryLate (gustFloor k) (s+300*kk (gustFloor k)) x := by
  obtain ⟨t,e,v,_⟩ := gust_window l g d p u
  have f := gust_after l g d v q
  intro y
  rw [Settled,e,← Function.iterate_add_apply] at y
  have z := w _ f
  omega

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_error {Q : ℕ → Prop}
    (v : ∀ x, 0 < x → x ≤ 2^L → ¬GustLoss a k L x → P x → Q x) :
    positiveStartsFraction P (2^L) ≤ positiveStartsFraction Q (2^L) +
      positiveStartsFraction (GustLoss a k L) (2^L) := by
  have f : population P (2^L) ⊆
      population Q (2^L) ∪ population (GustLoss a k L) (2^L) := by
    intro x h
    obtain ⟨e,z⟩ := mem_filter.mp h
    by_cases w : GustLoss a k L x
    · exact mem_union_right _ (mem_filter.mpr ⟨e,w⟩)
    obtain ⟨r,s⟩ := mem_Icc.mp e
    exact mem_union_left _ (mem_filter.mpr ⟨e,v x r s w z⟩)
  rw [← population_rate,← population_rate,← population_rate,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card f).trans (card_union_le ..))
    (by positivity)

lemma gust_small (z : k ≤ L) :
    positiveStartsFraction (GustLoss a k L) (2^L) ≤
      positiveStartsFraction (DriftOutside a k) (2^L) + (1:ℝ)/2^k := by
  have f : population (GustLoss a k L) (2^L) ⊆
      population (DriftOutside a k) (2^L) ∪ Icc 1 (2^(L-k)) := by
    intro x h
    obtain ⟨e,v⟩ := mem_filter.mp h
    rcases v with v|v
    · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp e).1,v.le⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨e,v⟩)
  have w : (1:ℝ)/2^k = ((Icc 1 (2^(L-k))).card:ℝ)/(↑(2^L:ℕ):ℝ) := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,Nat.sub_add_cancel z,one_mul]
  rw [← population_rate,← population_rate,w,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card f).trans (card_union_le ..))
    (by positivity)

lemma gust_cost (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L ≥ k,
      positiveStartsFraction (GustLoss a k L) (2^L) ≤ B/(k:ℝ)^a := by
  obtain ⟨B,p,w⟩ := drift_simultaneous a
  obtain ⟨A,r,v⟩ := gulf_exp a 1 (by decide)
  refine ⟨B+A,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,w] with k t s L h
  rw [add_div]
  refine (gust_small h).trans (add_le_add ?_ ((gulf_one t k).trans (v _ _ t (by omega))))
  rw [← population_rate,div_le_div_iff₀ (by positivity) (by positivity)]
  exact s _

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
/-- The probability left unsettled by the fixed stop law. -/
noncomputable def gustDelay (s : ℕ) := deltaDelay delta_gate s / scale

lemma gust_gate (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k ≥ 2000, ∀ s ρ,
    facetMean (EstuaryLate (gustFloor k) s) ρ →
      gustDelay s ≤ ρ + B/(k:ℝ)^a := by
  obtain ⟨A,p,w⟩ := gulf_exp a 4000 (by decide)
  obtain ⟨B,h,v⟩ := bluff_delay
  have t := scale_pos
  refine ⟨B*A/scale,by positivity,?_⟩
  intro k d s ρ z
  have b : 0 < k := by omega
  have f : 2^(2000*(k/2000)) ≤ gustFloor k + 1 := by
    rw [← (gust_floor (k:=k) (by omega)).2.1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y := v _ _ _ (by omega) f _ z
  have u := (gulf_one b (23*(k/2000))).trans (w _ _ b (by omega))
  have g := mul_le_mul_of_nonneg_left u h.le
  rw [← mul_div_assoc,mul_one,← mul_div_assoc] at g
  rw [gustDelay,div_le_iff₀ t,add_mul,div_right_comm (B*A),div_mul_cancel₀ _ t.ne']
  linarith only [g,y]

lemma gust_reduce (d : 2 ≤ k)
    (q : facetMean (EstuaryLate (gustFloor k) (s+300*kk (gustFloor k))) ρ) :
    ρ ≤ gustDelay s := by
  rw [gustDelay,le_div_iff₀ scale_pos,mul_comm]
  exact estuary_reduce (gust_floor d).1 le_rfl q

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_entry (a : ℕ) (e : 0 < ε) (u : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L ≥ 6*k, ∀ s,
      (1-ε)*gustDelay s ≤
        positiveStartsFraction (EstuaryLate (gustFloor k) s) (2^L) + B/(k:ℝ)^a ∧
      positiveStartsFraction (EstuaryLate (gustFloor k) (s+300*kk (gustFloor k))) (2^L) ≤
        (1+ε)*gustDelay s + B/(k:ℝ)^a := by
  obtain ⟨D,C,_,p,h⟩ := gust_law a e
  obtain ⟨A,r,v⟩ := gust_gate a
  refine ⟨A+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D+2000)] with k b L l s
  have d : 2000 ≤ k := by omega
  have g : gustFloor k + 1 ≤ 2^(3*k) := by
    rw [← (gust_floor (k:=k) (by omega)).2.1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f (i : ℕ) : ∃ ρ, facetMean (EstuaryLate (gustFloor k) i) ρ ∧
      |positiveStartsFraction (EstuaryLate (gustFloor k) i) (2^L)-ρ| ≤ ε*ρ+C/(k:ℝ)^a := by
    have j : facetStable (gustFloor k+1) (EstuaryLate (gustFloor k) i) :=
      fun _ w => estuary_above w _
    obtain ⟨ρ,q⟩ := facet_mean j
    exact ⟨ρ,q,h _ _ _ (by omega) l g _ j _ q⟩
  have x : 0 ≤ A/(k:ℝ)^a := by positivity
  rw [add_div]
  constructor
  · obtain ⟨ρ,q,m⟩ := f s
    have t := mul_le_mul_of_nonneg_left (v k d _ _ q) (sub_nonneg.mpr u)
    linarith only [t,mul_nonneg e.le x,(abs_le.mp m).1]
  · obtain ⟨ρ,q,m⟩ := f (s+300*kk (gustFloor k))
    have t := mul_le_mul_of_nonneg_left (gust_reduce (by omega) q) (by positivity : 0 ≤ 1+ε)
    linarith only [t,x,(abs_le.mp m).2]

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_counts (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L ≥ k, ∀ n : ℕ,
    |bankRaw (2^L) n - positiveStartsFraction (BankSafe n) (2^L)| +
      positiveStartsFraction (GustLoss a k L) (2^L) ≤ B/(k:ℝ)^a := by
  obtain ⟨A,r,v⟩ := gulf_exp a 1 (by decide)
  obtain ⟨B,h,w⟩ := gust_cost a
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 15,w] with k p b L z n
  have t : 15 < 2^L :=
    lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n:=L))
  rw [add_div]
  refine add_le_add ((gauge_raw t n).trans ?_) (b _ z)
  push_cast
  exact (div_le_div_of_nonneg_right (by exact_mod_cast p) (by positivity)).trans
    (v _ _ (by omega) (by omega))

def GustTest (ε C : ℝ) (a L : ℕ) :=
  ∀ n : ℕ, (scale*n+gustWidth a L ≤ (L:ℝ)*Real.log 2 → 1 ≤ bankRaw (2^L) n+C) ∧
  ∀ s : ℕ, (scale*n+gustWidth a L ≤ (L:ℝ)*Real.log 2+scale*s →
      (1-ε)*gustDelay s ≤ bankRaw (2^L) n+C) ∧
    ((L:ℝ)*Real.log 2+scale*s+gustWidth a L ≤ scale*n →
      bankRaw (2^L) n ≤ (1+ε)*gustDelay s+C)

lemma GustTest.mono (h : GustTest ε X a L) (u : X ≤ Y) : GustTest ε Y a L := by
  intro n
  exact ⟨fun q => ((h n).1 q).trans (by gcongr),
    fun s => ⟨fun q => ((h n).2 s |>.1 <| q).trans (by gcongr),
      fun q => ((h n).2 s |>.2 <| q).trans (by gcongr)⟩⟩

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_transfer (a : ℕ) (e : 0 < ε) (u : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ L ≥ k^2, GustTest ε (B/(k:ℝ)^a) a L := by
  obtain ⟨A,r,v⟩ := gust_entry a e u
  obtain ⟨B,h,w⟩ := gust_counts a
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 6,v,w] with k p b c L g n
  have t : 6*k ≤ L := by nlinarith
  have l : 3 ≤ L := by omega
  have d : 2 ≤ k := by omega
  have f := c L (by omega) n
  have j := le_abs_self (bankRaw (2^L) n - positiveStartsFraction (BankSafe n) (2^L))
  have i := neg_le_abs (bankRaw (2^L) n - positiveStartsFraction (BankSafe n) (2^L))
  rw [add_div]
  constructor
  · intro q
    have m := gust_error (P:=fun _ => True) (Q:=BankSafe n) (a:=a) (k:=k) (L:=L)
      (fun _ _ z y _ => gust_start l g (by omega) q z y)
    have z : positiveStartsFraction (fun _ => True) (2^L) = 1 := by
      simp [positiveStartsFraction]
    have o : 0 ≤ A/(k:ℝ)^a := by positivity
    linarith only [m,z,f,i,o]
  intro s
  constructor
  · intro q
    have m := gust_error (P:=EstuaryLate (gustFloor k) s) (Q:=BankSafe n)
      (a:=a) (k:=k) (L:=L) (fun _ x p y => gust_early l g d q x p y)
    linarith only [m,f,i,(b L t s).1]
  · intro q
    have m := gust_error (P:=BankSafe n) (Q:=EstuaryLate (gustFloor k) (s+300*kk (gustFloor k)))
      (a:=a) (k:=k) (L:=L) (fun _ _ p y => gust_late l g d q p y)
    linarith only [m,f,j,(b L t s).2]

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_square (a : ℕ) (g : 0 < L) (z : 0 ≤ C) :
    C/(L.sqrt:ℝ)^(2*a) ≤ (4^a*C)/(L:ℝ)^a := by
  have p := Nat.lt_succ_sqrt' L
  have d : 1 ≤ L.sqrt := Nat.le_sqrt.mpr (by omega)
  have f : (L:ℝ) ≤ 4*(L.sqrt:ℝ)^2 :=
    by exact_mod_cast (show L ≤ 4*L.sqrt^2 by nlinarith)
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _) f a
  rw [mul_pow,← pow_mul] at u
  have h : 0 < L.sqrt := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left u z).trans_eq (by ring)

/-- Two moving comparisons with the fixed stop law, valid through all
shortcut dates and with every fixed inverse-power error. -/
theorem gust_sharp (a : ℕ) (e : 0 < ε) (u : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℕ in atTop, GustTest ε (B/(L:ℝ)^a) (2*a) L := by
  obtain ⟨B,h,v⟩ := gust_transfer (2*a) e u
  obtain ⟨D,s⟩ := eventually_atTop.mp v
  refine ⟨4^a*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D*D+1)] with L l
  exact (s L.sqrt (Nat.le_sqrt.mpr (by omega)) L
    (by simpa only [sq] using Nat.sqrt_le L)).mono (gust_square a (by omega) h.le)

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_align (a : ℕ)
    (b : (L:ℝ)*Real.log 2 ≤ scale*t+gustWidth a L)
    (g : scale*t + (M:ℝ)*Real.log 2 + gustWidth a L + gustWidth a M + 1 ≤
           scale*n + (L:ℝ)*Real.log 2) :
    ∃ s : ℕ, scale*t+gustWidth a L ≤ (L:ℝ)*Real.log 2+scale*s ∧
      (M:ℝ)*Real.log 2+scale*s+gustWidth a M ≤ scale*n := by
  let z := scale*t+gustWidth a L-(L:ℝ)*Real.log 2
  have p := scale_pos
  have h : 0 ≤ z := sub_nonneg.mpr b
  have r : z ≤ scale*↑⌈z/scale⌉₊ := (div_le_iff₀' p).mp (Nat.le_ceil _)
  have f := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg h p.le)) p
  rw [mul_add,mul_div_cancel₀ _ p.ne'] at f
  refine ⟨⌈z/scale⌉₊,?_,?_⟩
  · exact sub_le_iff_le_add'.mp r
  · unfold z at *
    linarith only [f,g,gust_scale]

lemma gust_prob (b : 4 ≤ L) (n : ℕ) :
    0 ≤ bankRaw (2^L) n ∧ bankRaw (2^L) n ≤ 1 := by
  have v : 15 < 2^L := (show 15 < 2^4 by decide).trans_le (Nat.pow_le_pow_right (by decide) b)
  have p : 0 < (↑(2^L : ℕ):ℝ)-15 := sub_pos.mpr (by exact_mod_cast v)
  rw [bankRaw]
  refine ⟨by positivity,(div_le_one p).mpr (le_sub_iff_add_le.mpr ?_)⟩
  have q := card_filter_le (Icc 16 (2^L:ℕ)) (BankSafe n)
  rw [Nat.card_Icc] at q
  exact_mod_cast (show ((Icc 16 (2^L:ℕ)).filter (BankSafe n)).card + 15 ≤ 2^L by omega)

end CollatzConjecture.Ceiling.SharpSurvivalComparison

namespace CollatzConjecture.Ceiling.SharpSurvivalComparison
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast SelectedLandingRates PositiveStopLaw PrefixLandingLaw UnweightedSurvivalTransfer OrdinarySurvivalLimit PositiveStopTail FirstExitPredecessors ParitySurvivors RelativeOctaveMean SimultaneousPassageClock
open CertifiedTargetMargin (prob_le)
open PrefixScoreComparison (pilot_bottom)
open UniformSurvivalClock (gauge_raw)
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
lemma gust_pair (p : 0 < ε) (x : 0 ≤ X) (y : 0 ≤ Y) (l : 4 ≤ L) (m : 4 ≤ M)
    (u : GustTest (ε/(2+ε)) X a L) (v : GustTest (ε/(2+ε)) Y a M)
    (g : scale*t + (M:ℝ)*Real.log 2 + gustWidth a L + gustWidth a M + 1 ≤
           scale*n + (L:ℝ)*Real.log 2) :
    bankRaw (2^M) n ≤ (1+ε)*bankRaw (2^L) t + (1+ε)*(X+Y) := by
  have b : 0 ≤ 1+ε := by positivity
  have h := mul_nonneg p.le y
  by_cases z : (L:ℝ)*Real.log 2 ≤ scale*t+gustWidth a L
  · obtain ⟨s,w,q⟩ := gust_align a z g
    have d := mul_le_mul_of_nonneg_left (((u t).2 s).1 w) b
    rw [← mul_assoc,show (1+ε)*(1-ε/(2+ε)) = 1+ε/(2+ε) by
      have : 0 < 2+ε := by positivity
      field_simp
      ring] at d
    linarith only [d,h,((v n).2 s).2 q]
  have f := (u t).1 (le_of_not_ge z)
  linarith only [f,(gust_prob m n).2,mul_nonneg p.le (gust_prob l t).1,h,y,mul_nonneg p.le x]

/-- Comparison in either size order. A unit relative constant replaces
the constant-factor comparison, after aligning the logarithmic centres. -/
theorem gust_compare (a : ℕ) (p : 0 < ε) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ L M t n : ℕ, D ≤ L → D ≤ M →
    scale*t + (M:ℝ)*Real.log 2 + gustWidth (2*a) L + gustWidth (2*a) M + 1 ≤
      scale*n + (L:ℝ)*Real.log 2 →
    bankRaw (2^M) n ≤ (1+ε)*bankRaw (2^L) t + C/(L:ℝ)^a + C/(M:ℝ)^a := by
  have e : 0 < ε/(2+ε) := by positivity
  obtain ⟨B,h,v⟩ := gust_sharp a e ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨D,s⟩ := eventually_atTop.mp v
  refine ⟨D+4,(1+ε)*B,by positivity,?_⟩
  intro L M t n l m q
  rw [mul_div_assoc,mul_div_assoc,add_assoc,← mul_add]
  exact gust_pair p (by positivity) (by positivity) (by omega) (by omega)
    (s L (by omega)) (s M (by omega)) q

end CollatzConjecture.Ceiling.SharpSurvivalComparison
