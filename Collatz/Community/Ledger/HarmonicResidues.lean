import Collatz.Community.Ledger.HarmonicLevels
import Collatz.Community.Ledger.ProgressionErasure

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
# Summable trit discrepancy across all first arrivals

Use the first-hit reciprocal sum of HarmonicLevels. Restrict its
odd starts to r mod 3^p. No assumption on S except finite and odd.

* harmonic_class_absolute. The sum over all arrival dates n of
  |B_n(r mod 3^p) - B_n/3^p| is finite for every fixed p and r.
* harmonic_class_limit, harmonic_class_bv. Every such sequence
  tends to scale times the visiting density divided by 3^p,
  with absolutely summable changes.
* harmonic_units_limit, harmonic_units_home. For the odd units
  prime to 3 the exact nth first-arrival level tends to
  (log(4/3)/3) times the density. Compare Alexander Kolpakov
  n-a942161e81 on the cumulative inverse tree at 1.
* harmonic_units_exact. Full limiting value at 1 is equivalent
  to both Collatz steps. The required estimate remains open.

The uniform form elm_joint sums the absolute errors over both n
and r, restricting starts to x >= 2L. At every power a > 1
there are D,C as in elm_estimate. For t > 0, Dp <= t, S below 2^t,
and L >= 16^t, the sum is at most
  26 sum_{j>=t} (C/j^a + 15/2^j).

ProgressionErasure keeps both the actual endpoint and the number
of odd departures in a shortcut prefix. For starts too large for
that prefix to hit S these data give the exact arrival date or miss.
Take any bounded test of that date and use summation by parts
on consecutive intervals of ratio 16. Remove even starts by halving
and take signs on the dates. No convergence rate in the arrival
index is inferred from this bound in the physical height.
-/

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

/-!
## Recover the first arrival time from the two observed quantities

No timing hypothesis is made on the future of the endpoint. At
large starts, the first t shortcut steps cannot hit the finite set.
-/

noncomputable def elmTake (S : Finset ℕ) (f : ℕ → ℝ) (j x : ℕ) :=
  if AshReach S x then f (j+ashDepth S x) else 0

lemma elm_bounded (S : Finset ℕ) (h : ∀ i, |f i| ≤ 1) (j x : ℕ) :
    |elmTake S f j x| ≤ 1 := by
  rw [elmTake]
  split
  · exact h _
  simp

lemma elm_date (s : AshSet S) (e : x ∉ S) (u : AshReach S (T x)) :
    ashDepth S x = x%2 + ashDepth S (T x) := by
  have z : AshHit S (ashDepth S (T x)) (T x) := (ash_date s ..).mpr ⟨u,rfl⟩
  suffices q : AshHit S (x%2 + ashDepth S (T x)) x from ((ash_date s _ x).mp q).2
  rcases Nat.even_or_odd x with ⟨y,h⟩|o
  · rw [← two_mul] at h
    subst x
    rw [T_even] at z
    rw [Nat.mul_mod_right,zero_add,ash_even,T_even]
    exact z
  rw [Nat.odd_iff.mp o,add_comm]
  exact (ash_step o _).mpr ⟨e,z⟩

lemma elm_step (s : AshSet S) (e : x ∉ S) (f : ℕ → ℝ) (j : ℕ) :
    elmTake S f j x = elmTake S f (j+x%2) (T x) := by
  by_cases u : AshReach S (T x)
  · rw [elmTake,elmTake,ite_eq_left u,ite_eq_left ((ash_reach_step e).mp u),
      elm_date s e u,add_assoc]
  simp [elmTake,u,← ash_reach_step e]

lemma elm_clock (s : AshSet S) (v : S ⊆ range R) (u : 2^t*R ≤ x) (f : ℕ → ℝ) :
    elmTake S f 0 x =
      elmTake S f (shortcutOddCount t x) (shortcutStep^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : 2^t*R ≤ x :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_succ t))) u
    have e : T^[t] x ∉ S := fun p => (lt_irrefl x)
      ((lower_clock x t).trans_lt ((Nat.mul_lt_mul_of_pos_left
        (mem_range.mp (v p)) (by positivity)).trans_le h))
    rw [ih h,shortcutOddCount_succ_last,Function.iterate_succ_apply']
    exact elm_step s e f _

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

noncomputable def elmMask (q r x : ℕ) : ℝ :=
  (if x%q = r then 1 else 0) - 1/q

lemma elm_mask_bound (l : 0 < q) (r x : ℕ) : |elmMask q r x| ≤ 1 := by
  have g : (1:ℝ) / q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast l)
  have e : (0:ℝ) ≤ 1 / q := by positivity
  rw [elmMask]
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma elm_group (v : r < q) (U : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (q*U), elmMask q r x * f x =
      (∑ i ∈ range U, f (q*i+r)) - (∑ x ∈ range (q*U), f x)/q := by
  simp only [elmMask,sub_mul,sum_sub_distrib,one_div,inv_mul_eq_div,← sum_div]
  congr 1
  have e := track_range 0 U q (fun x => (if x%q = r then 1 else 0) * f x)
  simp only [mul_zero,zero_add,Nat.Ico_zero_eq_range] at e
  rw [e,sum_eq_single_of_mem r (mem_range.mpr v)]
  · exact sum_congr rfl fun i _ => by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v,ite_eq_left rfl,one_mul,Nat.add_comm]
  intro y m b
  exact sum_eq_zero fun i _ => by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp m),ite_eq_right b,zero_mul]

noncomputable def elmRead (t : ℕ) (g : ℕ → ℕ → ℝ) (x : ℕ) :=
  g (shortcutOddCount t x) (shortcutStep^[t] x)

theorem elm_track (v : r < 3^p) (t U : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t g x =
      trackSum t p r 0 U g - trackFull t p 0 U g / (3:ℝ)^p := by
  rw [elm_group v]
  simp only [trackSum,trackFull,zero_add,mul_zero,Nat.Ico_zero_eq_range,
    Nat.cast_pow,Nat.cast_ofNat,elmRead]

/-- Passing between a prefix and an aligned prefix costs their distance. -/
lemma elm_round (l : 0 < q) (r : ℕ) (h : ∀ x, |f x| ≤ 1) (u : M ≤ N) :
    |(∑ x ∈ range N, elmMask q r x * f x) -
      ∑ x ∈ range M, elmMask q r x * f x| ≤ (↑(N-M) : ℝ) := by
  rw [← sum_Ico_eq_sub _ u]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun x _ => ?_)).trans ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (elm_mask_bound l r x)).trans (h x)
  simp

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

noncomputable def elmPrefix (S : Finset ℕ) (p r : ℕ) (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, elmMask (3^p) r x * elmTake S f 0 x

lemma elm_initial (s : AshSet S) (v : S ⊆ range (2^t)) (p r N : ℕ)
    (h : ∀ i, |f i| ≤ 1) :
    |elmPrefix S p r f N -
      ∑ x ∈ range N, elmMask (3^p) r x * elmRead t (elmTake S f) x| ≤ 2*(4:ℝ)^t := by
  let G (x : ℕ) := elmMask (3^p) r x * elmTake S f 0 x -
    elmMask (3^p) r x * elmRead t (elmTake S f) x
  have g : ∀ x ≥ 4^t, G x = 0 := by
    intro x u
    have q : 2^t*2^t ≤ x := by rw [← mul_pow];exact u
    unfold G elmRead
    rw [elm_clock s v q,sub_self]
  rw [elmPrefix,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have z : (∑ x ∈ range N, |G x|) ≤ ∑ x ∈ range (4^t), |G x| := by
    rcases le_total N (4^t) with a|a
    · exact sum_le_sum_of_subset_of_nonneg (range_mono a) fun _ _ _ => abs_nonneg _
    rw [finite_defect (g:=fun x => |G x|) (fun x l => by rw [g x l,abs_zero]) a]
  refine z.trans ((sum_le_sum (g:=fun _ => (2:ℝ)) (fun x _ => ?_)).trans ?_)
  · unfold G
    refine (abs_sub _ _).trans ?_
    have e (i y : ℕ) : |elmMask (3^p) r x * elmTake S f i y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (elm_mask_bound (by positivity) r x)).trans
        (elm_bounded S h i y)
    exact (add_le_add (e _ _) (e _ _)).trans (by norm_num)
  simp [mul_comm]

lemma elm_align (s : AshSet S) (v : S ⊆ range (2^t)) (b : r < 3^p)
    (h : ∀ i, |f i| ≤ 1) (u : 3^p*(2^t*U) ≤ N) :
    |elmPrefix S p r f N| ≤
      |trackSum t p r 0 U (elmTake S f) - trackFull t p 0 U (elmTake S f) / (3:ℝ)^p|
      + 2*(4:ℝ)^t + ↑(N-3^p*(2^t*U)) := by
  rw [← elm_track b]
  have z := elm_initial s v p r (3^p*(2^t*U)) h
  have e : |elmPrefix S p r f N - elmPrefix S p r f (3^p*(2^t*U))| ≤ ↑(N-3^p*(2^t*U)) :=
    elm_round (by positivity) r (elm_bounded S h 0) u
  rw [abs_le] at e z ⊢
  constructor <;> linarith only [e.1,e.2,z.1,z.2,le_abs_self
    (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t (elmTake S f) x),
    neg_le_abs (∑ x ∈ range (3^p*(2^t*U)), elmMask (3^p) r x * elmRead t (elmTake S f) x)]

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

/-- The factor 3^p lets one sum the discrepancy over all residues. -/
noncomputable def elmRate (a : ℕ) (C : ℝ) (t : ℕ) := C/(t:ℝ)^a + 15*(1/2:ℝ)^t

lemma elm_mid (v : 2*p ≤ t) : (3:ℕ)^p ≤ 2^t :=
  (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) p).trans
    ((pow_mul 2 2 p).symm.le.trans (Nat.pow_le_pow_right (by decide) v))

lemma elm_budget {E₁ v₁ : ℝ} (a : ℕ) (hc : 0 ≤ C)
    (h : 16^t ≤ N) (u : 3^p*(2^t*U) ≤ N) (z : 2*p ≤ t)
    (d₁ : v₁ ≤ (C/(t:ℝ)^a * U + 4*((1:ℝ)+2))*2^t)
    (d₂ : E₁ ≤ v₁ + 2*(4:ℝ)^t + (4:ℝ)^t) :
    (3:ℝ)^p * E₁ ≤ elmRate a C t * N := by
  have v : (3:ℝ)^p ≤ 2^t := by exact_mod_cast elm_mid z
  have q : (2:ℝ)^t ≤ 4^t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have f : E₁ ≤ C/(t:ℝ)^a * (2^t*U) + 15*(4:ℝ)^t := by
    linarith only [d₁,d₂,q]
  refine (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (3:ℝ)^p)).trans ?_
  rw [elmRate,mul_add,add_mul,mul_left_comm]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by positivity)
  have k : (16:ℝ)^t ≤ N := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 15*(4:ℝ)^t)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 15*(1/2:ℝ)^t))
  rw [mul_left_comm,mul_assoc,← mul_pow,← mul_pow]
  norm_num

def ElmEstimate (a D : ℕ) (C : ℝ) :=
  ∀ (t p r N : ℕ), 0 < t → D*p ≤ t → r < 3^p → 16^t ≤ N →
  ∀ (S : Finset ℕ), AshSet S → S ⊆ range (2^t) →
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
    (3:ℝ)^p * |elmPrefix S p r f N| ≤ elmRate a C t * N

theorem elm_estimate (a : ℕ) : ∃ D C, 2 ≤ D ∧ 0 < C ∧ ElmEstimate a D C := by
  obtain ⟨B,C,_,hc,h⟩ := track_erase a
  refine ⟨max 2 B,C,le_max_left ..,hc,?_⟩
  intro t p r N v b g z S s e f hf
  let Q := 3^p * 2^t
  let U := N/Q
  have w : 2*p ≤ t := (Nat.mul_le_mul_right _ (le_max_left ..)).trans b
  have x : Q ≤ 4^t :=
    (Nat.mul_le_mul_right (2^t) (elm_mid w)).trans_eq (by rw [← mul_pow];norm_num)
  have j : Q ≤ N := x.trans ((Nat.pow_le_pow_left (by decide) t).trans z)
  have k : 0 < Q := by unfold Q;positivity
  have l : 0 < U := Nat.div_pos j k
  have u : 3^p*(2^t*U) ≤ N := by rw [← mul_assoc];exact Nat.mul_div_le N Q
  have m : N-3^p*(2^t*U) ≤ 4^t := by
    rw [← mul_assoc,← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt N k).le.trans x
  have h₁ := h t p r 0 U 1 v ((Nat.mul_le_mul_right _ (le_max_right ..)).trans b)
    l le_rfl (by simpa using g.le) _ (elm_bounded S hf)
  apply elm_budget a hc.le z u w h₁
  exact (elm_align s e g hf u).trans (add_le_add le_rfl (by exact_mod_cast m))

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

/-!
## A bounded prefix argument on one interval of ratio at most 16

The test function is kept fixed across the interval. The bound is
uniform over the choice of test.
-/

lemma elm_abel (f : ℕ → ℝ) (h : 0 < L) (u : L ≤ N) :
    (∑ j ∈ Ico L N, (f (j+1)-f j)/(j:ℝ)) =
      (f N/N - f L/L) + ∑ j ∈ Ico L N, f (j+1)/(↑(j+1):ℝ)/j := by
  have e (j : ℕ) (g : j ∈ Ico L N) :
      (f (j+1)-f j)/j = (f (j+1)/(↑(j+1):ℝ) - f j/j) + f (j+1)/(↑(j+1):ℝ)/j := by
    have := h.trans_le (mem_Ico.mp g).1
    push_cast
    field_simp
    ring
  rw [sum_congr rfl e,sum_add_distrib,sum_Ico_sub (fun j => f j/j) u]

lemma elm_abel_bound (c : 0 ≤ C) (h : 0 < L) (u : L ≤ N) (v : N ≤ 16*L)
    (w : ∀ i ≥ L, |f i| ≤ C*i) :
    |∑ j ∈ Ico L N, (f (j+1)-f j)/(j:ℝ)| ≤ 17*C := by
  have b (j : ℕ) (q : L ≤ j) : |f j/j| ≤ C := by
    have := h.trans_le q
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),div_le_iff₀ (by positivity)]
    exact w _ q
  rw [elm_abel f h u]
  refine (abs_add_le ..).trans ?_
  have e : |f N/N - f L/L| ≤ 2*C :=
    (abs_sub _ _).trans ((add_le_add (b N u) (b L le_rfl)).trans_eq (two_mul _).symm)
  refine (add_le_add e (abs_sum_le_sum_abs ..)).trans ?_
  have a : ∑ j ∈ Ico L N, |f (j+1)/(↑(j+1):ℝ)/j| ≤ 15*C := by
    refine (sum_le_sum (g:=fun _ => C/(L:ℝ)) (fun j m => ?_)).trans ?_
    · have l := (mem_Ico.mp m).1
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      exact div_le_div₀ c (b (j+1) (by omega)) (by positivity) (by exact_mod_cast l)
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have r : (↑(N-L):ℝ) ≤ 15*L := by exact_mod_cast (show N-L ≤ 15*L by omega)
    exact (mul_le_mul_of_nonneg_right r c).trans_eq (by ring)
  linarith

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

lemma elm_nn (a : ℕ) (hc : 0 ≤ C) (t : ℕ) : 0 ≤ elmRate a C t := by
  unfold elmRate
  positivity

lemma elm_rate_sum (u : 1 < a) (C : ℝ) : Summable (elmRate a C) := by
  unfold elmRate
  simp only [← mul_one_div C]
  exact ((Real.summable_one_div_nat_pow.mpr u).mul_left C).add
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 15)

noncomputable def elmWindow (S : Finset ℕ) (p r : ℕ) (f : ℕ → ℝ) (L N : ℕ) :=
  ∑ x ∈ Ico L N, elmMask (3^p) r x * elmTake S f 0 x / (x:ℝ)

lemma elm_window (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : ∀ i, |f i| ≤ 1) :
    (3:ℝ)^p * |elmWindow S p r f L (16*L)| ≤ 17 * elmRate a C t := by
  have P : 0 < L := lt_of_lt_of_le (by positivity) d₀
  have w (i : ℕ) (e : i ≥ L) :
      |elmPrefix S p r f i| ≤ elmRate a C t / (3:ℝ)^p * i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact h _ _ _ _ u b z (d₀.trans e) S s v f hf
  have m := elm_abel_bound (div_nonneg (elm_nn a hc.le t) (by positivity)) P
    (by omega : L ≤ 16*L) le_rfl w
  have g (i : ℕ) : elmPrefix S p r f (i+1) - elmPrefix S p r f i =
      elmMask (3^p) r i * elmTake S f 0 i := by
    rw [elmPrefix,elmPrefix,sum_range_succ,add_sub_cancel_left]
  simp_rw [g,← mul_div_assoc] at m
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact m

lemma elm_pieces (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : ∀ i, |f i| ≤ 1) (n : ℕ) :
    (3:ℝ)^p * |elmWindow S p r f L (16^n*L)| ≤
      17 * ∑ j ∈ range n, elmRate a C (t+j) := by
  induction n with
  | zero => simp [elmWindow]
  | succ n ih =>
    have e : S ⊆ range (2^(t+n)) := v.trans
      (range_mono (Nat.pow_le_pow_right (by decide) (by omega)))
    have q : 16^(t+n) ≤ 16^n*L := by
      rw [Nat.add_comm,pow_add]
      exact Nat.mul_le_mul_left _ d₀
    have d := elm_window hc h s e (by omega) (by omega : D*p ≤ t+n) z q hf
    have r₀ : L ≤ 16^n*L := Nat.le_mul_of_pos_left L (by positivity)
    have g : elmWindow S p r f L (16*(16^n*L)) =
        elmWindow S p r f L (16^n*L) + elmWindow S p r f (16^n*L) (16*(16^n*L)) := by
      unfold elmWindow
      rw [sum_Ico_consecutive _ r₀ (by omega)]
    rw [pow_succ',mul_assoc,g,sum_range_succ,mul_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity : 0 ≤ (3:ℝ)^p)).trans ?_
    rw [mul_add]
    exact add_le_add ih d

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

lemma elm_inverse (h : r < 3^p) :
    ∃ b < 3^p, ∀ x, elmMask (3^p) r (2*x) = elmMask (3^p) b x := by
  have v : Odd ((3:ℕ)^p) := (show Odd (3:ℕ) by decide).pow
  obtain ⟨b,e,g⟩ : ∃ b < 3^p, 2*b % 3^p = r := by
    rcases Nat.even_or_odd r with ⟨i,u⟩|o
    · exact ⟨i,by omega,by rw [two_mul,← u,Nat.mod_eq_of_lt h]⟩
    obtain ⟨i,u⟩ := o.add_odd v
    exact ⟨i,by omega,by rw [two_mul,← u,Nat.add_mod_right,Nat.mod_eq_of_lt h]⟩
  have c := (show Nat.Coprime 2 3 by decide).pow_right p
  refine ⟨b,e,fun x => ?_⟩
  have w : 2*x % 3^p = r ↔ x%3^p = b := by
    rw [← g]
    constructor
    · intro z
      have l : x ≡ b [MOD 3^p] := Nat.ModEq.cancel_left_of_coprime c.symm (show 2*x ≡ 2*b [MOD 3^p] from z)
      exact Eq.trans l (Nat.mod_eq_of_lt e)
    intro z
    have l : x ≡ b [MOD 3^p] := z.trans (Nat.mod_eq_of_lt e).symm
    exact l.mul_left _
  simp only [elmMask,w]

lemma elm_double (s : AshSet S) (f : ℕ → ℝ) (x : ℕ) :
    elmTake S f 0 (2*x) = elmTake S f 0 x := by
  have q : 2*x ∉ S := fun p =>
    Nat.not_odd_iff_even.mpr (show Even (2*x) from ⟨x,two_mul _⟩) (s _ p)
  rw [elm_step s q f,T_even,Nat.mul_mod_right,zero_add]

noncomputable def elmOdd (f : ℕ → ℝ) (x : ℕ) := if Odd x then f x else 0

lemma elm_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ range (2*n), elmOdd f x =
      (∑ x ∈ range (2*n), f x) - ∑ x ∈ range n, f (2*x) := by
  rw [sum_two_mul,sum_two_mul,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have e : ¬ Odd (2*x) := Nat.not_odd_iff_even.mpr ⟨x,two_mul _⟩
  rw [elmOdd,elmOdd,ite_eq_right e,ite_eq_left (odd_two_mul_add_one x),zero_add,
    add_sub_cancel_left]

lemma elm_odd (f : ℕ → ℝ) (h : L ≤ N) :
    ∑ x ∈ Ico (2*L) (2*N), elmOdd f x =
      (∑ x ∈ Ico (2*L) (2*N), f x) - ∑ x ∈ Ico L N, f (2*x) := by
  rw [sum_Ico_eq_sub _ (by omega : 2*L ≤ 2*N),sum_Ico_eq_sub _ (by omega : 2*L ≤ 2*N),
    sum_Ico_eq_sub _ h,elm_range,elm_range]
  ring

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

noncomputable def elmAt (S : Finset ℕ) (p r : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  elmOdd (fun y => elmMask (3^p) r y * elmTake S f 0 y / (y:ℝ)) x

lemma elm_half (s : AshSet S) (h : L ≤ N) (f : ℕ → ℝ)
    (w : ∀ x, elmMask (3^p) r (2*x) = elmMask (3^p) b x) :
    ∑ x ∈ Ico (2*L) (2*N), elmAt S p r f x =
      elmWindow S p r f (2*L) (2*N) - elmWindow S p b f L N / 2 := by
  unfold elmAt elmWindow
  rw [elm_odd _ h,sum_div]
  refine congrArg (_ - ·) (sum_congr rfl fun x _ => ?_)
  rw [elm_double s,w]
  push_cast
  ring

lemma elm_odd_bound (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : ∀ i, |f i| ≤ 1) (n : ℕ) :
    (3:ℝ)^p * |∑ x ∈ Ico (2*L) (2*(16^n*L)), elmAt S p r f x| ≤
      26 * ∑ j ∈ range n, elmRate a C (t+j) := by
  obtain ⟨i,r₀,w⟩ := elm_inverse z
  rw [elm_half s (Nat.le_mul_of_pos_left L (by positivity)) f w]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ (3:ℝ)^p)).trans ?_
  have e := elm_pieces hc h s v u b z (by omega : 16^t ≤ 2*L) hf n
  have g := elm_pieces hc h s v u b r₀ d₀ hf n
  have m : 0 ≤ ∑ j ∈ range n, elmRate a C (t+j) := sum_nonneg fun _ _ => elm_nn _ hc.le _
  rw [mul_add,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_div_assoc,
    show 2*(16^n*L) = 16^n*(2*L) by ring]
  linarith only [e,g,m]

noncomputable def elmTail (a : ℕ) (C : ℝ) (t : ℕ) :=
  26 * ∑' j, elmRate a C (t+j)

lemma elm_tail (u : 1 < a) (hc : 0 < C) (t n : ℕ) :
    26 * ∑ j ∈ range n, elmRate a C (t+j) ≤ elmTail a C t := by
  have g : Summable (fun j => elmRate a C (t+j)) := by
    simp_rw [Nat.add_comm t]
    exact (summable_nat_add_iff t).mpr (elm_rate_sum u C)
  exact mul_le_mul_of_nonneg_left (g.sum_le_tsum _ (fun _ _ => elm_nn _ hc.le _)) (by norm_num)

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

noncomputable def elmCut (f : ℕ → ℝ) (N i : ℕ) := if i < N then f i else 0

lemma elm_cut (h : ∀ i, |f i| ≤ 1) (N i : ℕ) : |elmCut f N i| ≤ 1 := by
  rw [elmCut]
  split
  · exact h _
  simp

lemma elm_test (s : AshSet S) (f : ℕ → ℝ) (N x : ℕ) :
    elmTake S (elmCut f N) 0 x =
      ∑ n ∈ range N, if AshHit S n x then f n else 0 := by
  simp_rw [ash_date s,elmTake,zero_add]
  by_cases v : AshReach S x
  · simp [v,elmCut]
  simp [v]

noncomputable def elmPiece (S : Finset ℕ) (p r L n x : ℕ) :=
  if L ≤ x then elmMask (3^p) r x * ashWeight S n x else 0

noncomputable def elmError (S : Finset ℕ) (p r L n : ℕ) :=
  ∑' x, elmPiece S p r L n x

lemma elm_piece_sum (S : Finset ℕ) (p r L n : ℕ) : Summable (elmPiece S p r L n) := by
  refine Summable.of_norm_bounded (harmonic_summable S n).norm fun x => ?_
  rw [elmPiece]
  split
  · rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (elm_mask_bound (by positivity) r x)
  rw [norm_zero]
  exact norm_nonneg _

lemma elm_test_weight (s : AshSet S) (f : ℕ → ℝ) (N p r L x : ℕ) :
    (∑ n ∈ range N, f n * elmPiece S p r L n x) =
      if L ≤ x ∧ Odd x then
        elmMask (3^p) r x * elmTake S (elmCut f N) 0 x / (x:ℝ)
      else 0 := by
  by_cases e : L ≤ x
  · by_cases o : Odd x
    · rw [ite_eq_left ⟨e,o⟩,elm_test s,mul_sum,sum_div]
      refine sum_congr rfl fun n _ => ?_
      rw [elmPiece,ite_eq_left e,ashWeight]
      by_cases v : AshHit S n x
      · rw [ite_eq_left ⟨o,v⟩,ite_eq_left v]
        ring
      rw [ite_eq_right (fun p => v p.2),ite_eq_right v]
      ring
    simp [elmPiece,ashWeight,o]
  simp [elmPiece,e]

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

lemma elm_read_sum (s : AshSet S) (f : ℕ → ℝ) (N p r L M : ℕ) :
    (∑ x ∈ Ico L M, elmAt S p r (elmCut f N) x) =
      ∑ n ∈ range N, f n * ∑ x ∈ range M, elmPiece S p r L n x := by
  simp_rw [mul_sum]
  rw [sum_comm (s:=range N)]
  have g : (range M).filter (fun x => L ≤ x) = Ico L M := by
    ext x
    simp [and_comm]
  rw [← g,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [elm_test_weight s,elmAt,elmOdd]
  by_cases v : L ≤ x <;> simp [v]

lemma elm_read_limit (s : AshSet S) (f : ℕ → ℝ) (N p r L : ℕ) (u : 0 < L) :
    Tendsto (fun n => ∑ x ∈ Ico (2*L) (2*(16^n*L)), elmAt S p r (elmCut f N) x)
      atTop (𝓝 (∑ i ∈ range N, f i * elmError S p r (2*L) i)) := by
  have t : Tendsto (fun n : ℕ => 2*(16^n*L)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => 16^n) (fun n => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    exact (Nat.le_mul_of_pos_right _ u).trans (by omega)
  simp_rw [elm_read_sum s]
  exact tendsto_finsetSum _ fun i _ =>
    ((elm_piece_sum S p r (2*L) i).hasSum.tendsto_sum_nat.comp t).const_mul _

lemma elm_finite_test (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (hf : ∀ i, |f i| ≤ 1) (N : ℕ) :
    (3:ℝ)^p * |∑ i ∈ range N, f i * elmError S p r (2*L) i| ≤ elmTail a C t := by
  have w := elm_read_limit s f N p r L (lt_of_lt_of_le (by positivity) d₀)
  exact le_of_tendsto' (w.abs.const_mul _) fun n =>
    (elm_odd_bound hc h s v u b z d₀ (elm_cut hf N) n).trans (elm_tail e hc t n)

lemma elm_finite_l1 (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) (N : ℕ) :
    (3:ℝ)^p * (∑ i ∈ range N, |elmError S p r (2*L) i|) ≤ elmTail a C t := by
  let f (i : ℕ) : ℝ := if 0 ≤ elmError S p r (2*L) i then 1 else -1
  have hf (i : ℕ) : |f i| ≤ 1 := by unfold f;split <;> norm_num
  have g (i : ℕ) : f i * elmError S p r (2*L) i = |elmError S p r (2*L) i| := by
    unfold f
    split
    next w => rw [one_mul,abs_of_nonneg w]
    next w => rw [neg_one_mul,abs_of_neg (lt_of_not_ge w)]
  have x := elm_finite_test e hc h s v u b z d₀ hf N
  simp_rw [g] at x
  rw [abs_of_nonneg (show 0 ≤ ∑ i ∈ range N, |elmError S p r (2*L) i| from
    sum_nonneg fun _ _ => abs_nonneg _)] at x
  exact x

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

lemma elm_tail_zero (a : ℕ) (C : ℝ) : Tendsto (elmTail a C) atTop (𝓝 0) := by
  have g := (tendsto_sum_nat_add (elmRate a C)).const_mul 26
  rw [mul_zero] at g
  exact g.congr fun t => by unfold elmTail;congr 1;exact tsum_congr fun j => by rw [Nat.add_comm]

/-- Every odd starting residue, for every first-hit date, at one physical cutoff. -/
theorem elm_coordinate (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (z : r < 3^p)
    (d₀ : 16^t ≤ L) :
    Summable (fun n => |elmError S p r (2*L) n|) ∧
    (∑' n, |elmError S p r (2*L) n|) ≤ elmTail a C t / (3:ℝ)^p := by
  have m (N : ℕ) : ∑ i ∈ range N, |elmError S p r (2*L) i| ≤
      elmTail a C t / (3:ℝ)^p := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact elm_finite_l1 e hc h s v u b z d₀ N
  have g := summable_of_sum_range_le (f:=fun i => |elmError S p r (2*L) i|)
    (fun _ => abs_nonneg _) m
  exact ⟨g,le_of_tendsto' g.hasSum.tendsto_sum_nat m⟩

theorem elm_joint (e : 1 < a) (hc : 0 < C) (h : ElmEstimate a D C) (s : AshSet S)
    (v : S ⊆ range (2^t)) (u : 0 < t) (b : D*p ≤ t) (d₀ : 16^t ≤ L) :
    ∑ r ∈ range (3^p), ∑' n, |elmError S p r (2*L) n| ≤ elmTail a C t := by
  refine (sum_le_sum (fun r m => (elm_coordinate e hc h s v u b (mem_range.mp m) d₀).2)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity : (3:ℝ)^p ≠ 0)]

lemma elm_restore (s : AshSet S) (p r L : ℕ) :
    ∀ᶠ n in atTop, elmError S p r L n = elmError S p r 0 n := by
  filter_upwards [eventually_gt_atTop ((range L).sup (ashDepth S))] with n h
  refine tsum_congr fun x => ?_
  by_cases v : L ≤ x
  · rw [elmPiece,elmPiece,ite_eq_left v,ite_eq_left (Nat.zero_le _)]
  have g : ¬AshHit S n x := fun u => h.not_ge (((ash_date s n x).mp u).2 ▸
    (le_sup (s:=range L) (f:=ashDepth S) (mem_range.mpr (lt_of_not_ge v))))
  simp [elmPiece,v,ashWeight,g]

theorem elm_absolute (s : AshSet S) (z : r < 3^p) :
    Summable (fun n => |elmError S p r 0 n|) := by
  obtain ⟨D,C,_,hc,h⟩ := elm_estimate 2
  obtain ⟨R,j⟩ := exists_nat_subset_range S
  let t := D*p+R+1
  have v : S ⊆ range (2^t) := j.trans (range_mono (by
    have := Nat.lt_two_pow_self (n:=t)
    unfold t at *
    omega))
  have g := (elm_coordinate (by decide) hc h s v (by unfold t;omega) (by unfold t;omega)
    z le_rfl).1
  exact g.congr_atTop ((elm_restore s p r _).mono fun _ e => congrArg abs e)

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

/-- Reciprocal mass of a single starting congruence class at first hit. -/
noncomputable def harmonicClass (S : Finset ℕ) (p r n : ℕ) :=
  ∑' x, if x%3^p = r then ashWeight S n x else 0

lemma elm_class_sum (S : Finset ℕ) (p r n : ℕ) :
    Summable (fun x => if x%3^p = r then ashWeight S n x else 0) := by
  refine Summable.of_norm_bounded (harmonic_summable S n).norm fun x => ?_
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

lemma elm_class (S : Finset ℕ) (p r n : ℕ) :
    elmError S p r 0 n = harmonicClass S p r n - harmonicLevel S n / (3:ℝ)^p := by
  rw [elmError,harmonicClass,harmonicLevel,← tsum_div_const,
    ← (elm_class_sum S p r n).tsum_sub ((harmonic_summable S n).div_const _)]
  refine tsum_congr fun x => ?_
  rw [elmPiece,ite_eq_left (Nat.zero_le _),elmMask]
  push_cast
  split <;> ring

theorem harmonic_class_absolute (s : AshSet S) (z : r < 3^p) :
    Summable (fun n => |harmonicClass S p r n - harmonicLevel S n / (3:ℝ)^p|) := by
  simp_rw [← elm_class]
  exact elm_absolute s z

lemma elm_real {w : ℕ → ℝ} (h : Summable (fun i => |w i|)) : Summable w := by
  apply Summable.of_norm
  simp_rw [Real.norm_eq_abs]
  exact h

theorem harmonic_class_limit (s : AshSet S) (z : r < 3^p) {ρ : ℝ}
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (harmonicClass S p r) atTop (𝓝 (scale * ρ / (3:ℝ)^p)) := by
  have g := ((elm_real (harmonic_class_absolute s z)).tendsto_atTop_zero).add
    ((harmonic_limit s v).div_const ((3:ℝ)^p))
  rw [zero_add] at g
  exact g.congr fun _ => sub_add_cancel _ _

theorem harmonic_class_bv (s : AshSet S) (z : r < 3^p) :
    Summable (fun n => |harmonicClass S p r (n+1) - harmonicClass S p r n|) := by
  have g := elm_real (harmonic_class_absolute s z)
  have f := (elm_real (harmonic_bv s)).div_const ((3:ℝ)^p)
  have u := (((summable_nat_add_iff 1).mpr g).sub g).add f
  exact u.norm.congr fun i => by rw [Real.norm_eq_abs];congr 1;ring

end CollatzConjecture.Ceiling.HarmonicResidues

namespace CollatzConjecture.Ceiling.HarmonicResidues
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport HarmonicLevels ProgressionErasure
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

/-- Use only the two odd unit classes modulo 6. -/
noncomputable def harmonicUnits (S : Finset ℕ) (n : ℕ) :=
  ∑' x, if 3 ∣ x then 0 else ashWeight S n x

lemma harmonic_units_eq (S : Finset ℕ) (n : ℕ) :
    harmonicUnits S n = harmonicLevel S n - harmonicClass S 1 0 n := by
  rw [harmonicUnits,harmonicLevel,harmonicClass,
    ← (harmonic_summable S n).tsum_sub (elm_class_sum S 1 0 n)]
  refine tsum_congr fun x => ?_
  by_cases q : 3 ∣ x <;> simp [← Nat.dvd_iff_mod_eq_zero,q]

theorem harmonic_units_absolute (s : AshSet S) :
    Summable (fun n => |harmonicUnits S n - (2/3:ℝ) * harmonicLevel S n|) := by
  refine (harmonic_class_absolute s (by decide : 0 < 3^1)).congr fun n => ?_
  rw [harmonic_units_eq,← abs_neg (harmonicClass _ _ _ _ - _)]
  congr 1
  ring

theorem harmonic_units_bv (s : AshSet S) :
    Summable (fun n => |harmonicUnits S (n+1) - harmonicUnits S n|) := by
  have g := (elm_real (harmonic_bv s)).sub
    (elm_real (harmonic_class_bv s (by decide : 0 < 3^1)))
  refine g.norm.congr fun i => ?_
  rw [Real.norm_eq_abs,harmonic_units_eq,harmonic_units_eq]
  congr 1
  ring

theorem harmonic_units_limit (s : AshSet S) {ρ : ℝ}
    (v : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (harmonicUnits S) atTop (𝓝 (Real.log (4/3) / 3 * ρ)) := by
  have g := (harmonic_limit s v).sub (harmonic_class_limit s (by decide : 0 < 3^1) v)
  rw [show scale*ρ-scale*ρ/(3:ℝ)^1 = Real.log (4/3)/3*ρ by unfold scale;ring] at g
  exact g.congr fun i => (harmonic_units_eq _ i).symm

theorem harmonic_units_home {ρ : ℝ} (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto (harmonicUnits {1}) atTop (𝓝 (Real.log (4/3) / 3 * ρ)) := by
  refine harmonic_units_limit ash_one ?_
  rw [ash_home]
  exact p

theorem harmonic_units_exact :
    Tendsto (harmonicUnits {1}) atTop (𝓝 (Real.log (4/3) / 3)) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  rw [← harmonic_exact]
  have z := (elm_real (harmonic_units_absolute ash_one)).tendsto_atTop_zero
  constructor
  · intro h
    have e := (h.sub z).const_mul (3/2:ℝ)
    rw [show (3/2:ℝ)*(Real.log (4/3)/3-0)=scale by unfold scale;ring] at e
    refine e.congr fun n => ?_
    ring
  intro h
  have e := z.add (h.const_mul (2/3:ℝ))
  rw [show (0:ℝ)+2/3*scale=Real.log (4/3)/3 by unfold scale;ring] at e
  exact e.congr fun n => sub_add_cancel _ _

end CollatzConjecture.Ceiling.HarmonicResidues
