import Collatz.Community.Ledger.TritRowTransport
import Collatz.Community.Ledger.TritBandScreen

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
# Exact odd generations on inverse trees, without averaging

Following Anton Shakov n-1ec045a3e0, Matthew Hart n-8da0157b93,
and Alexander Kolpakov n-a942161e81. Use all odd starts here,
including multiples of three. Let S be any fixed finite set of
positive odd integers. Follow U(x) = odd part of 3x+1, counting
the start as time zero. Put
  B(n,S) = sum 1/x over odd x whose FIRST visit to S is at step n.

* harmonic_summable. This infinite sum is finite for every n.
* harmonic_bv. The sum of |B(n+1,S)-B(n,S)| over n is finite.
* harmonic_law, harmonic_limit. B(n,S) tends to log(4/3)/2 times
  the natural density of all starts visiting S. No assumption
  about periodic targets or about escaping starts.
* harmonic_compare. For S={1}, the difference from fourthLevel n
  tends to zero, despite the different clocks and weights.
* harmonic_test. Arbitrarily late levels at 1 arbitrarily close
  to log(4/3)/2 from below or higher are equivalent to Collatz.
  No such lower bound is claimed.

The weighted recurrence ash_push is proved on every light union
of doubling classes. ash_expand undoes the weights at first entry
and corrects the root at first return. ash_joint bounds all jumps
of the cost table, summed over both depth and row. Inside the
common period this uses the two sign budgets of TritRowTransport.
The limiting value follows from IntegerEntryTrace.finite_visit_trace
and the project's Tao density law. No effective convergence rate.
-/

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

/-!
## A reciprocal level on the inverse odd tree

P is constant under doubling. Restrict the old odd sources according
to P after one shortcut step. The new odd target has a different
finite cutoff. Work at finite cutoffs before passing to the series.
-/

def AshEven (P : ℕ → Prop) := ∀ y, P (2*y) ↔ P y

noncomputable def ashRow (k : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  flag (P x) * hRow k x

noncomputable def ashOdd (k : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  flag (P x) * rowOdd k x

noncomputable def ashFee (k : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  flag (P x) * tableCost k x

noncomputable def ashPaid (k : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  factor x * ashOdd k P x

lemma ash_diff (k : ℕ) (P : ℕ → Prop) (x : ℕ) :
    ashPaid k P x = ashOdd k P x - ashFee k P x := by
  rw [ashPaid,ashOdd,ashFee,table_pay,rowOdd]
  by_cases o : Odd x
  · rw [ite_eq_left o,hRow]
    ring
  rw [ite_eq_right o,factor,ite_eq_right o]
  ring

lemma ash_pair (k : ℕ) (P : ℕ → Prop) (j : ℕ) :
    flag (P (3*j)) * rowNet (k+1) (3*j) + flag (P (3*j+1)) * rowNet (k+1) (3*j+1)
        + flag (P (3*j+2)) * rowNet (k+1) (3*j+2) =
      ashPaid k (P ∘ T) (2*j) + ashPaid k (P ∘ T) (2*j+1) := by
  have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
  have e : inputAt (3*j+2) = 2*j+1 := by unfold inputAt;omega
  have t : T (2*j+1) = 3*j+2 := by have := T_odd (odd_two_mul_add_one j);omega
  rw [finite_recursion,finite_recursion,finite_recursion,ite_eq_right (by omega : ¬3*j%3=2),
    ite_eq_right (by omega : ¬(3*j+1)%3=2),ite_eq_left (by omega : (3*j+2)%3=2),e,
    ashPaid,ashPaid,ashOdd,ashOdd,rowOdd,rowOdd,ite_eq_right b,
    ite_eq_left (odd_two_mul_add_one j),Function.comp_apply,Function.comp_apply,t]
  ring

lemma ash_finite (k : ℕ) (P : ℕ → Prop) (M : ℕ) :
    ∑ y ∈ range (3*M), flag (P y)*rowNet (k+1) y =
      ∑ x ∈ range (2*M), ashPaid k (P ∘ T) x := by
  rw [sum_three_mul,sum_two_mul]
  exact sum_congr rfl fun j _ => ash_pair k P j

lemma ash_split (k : ℕ) (P : ℕ → Prop) (M : ℕ) :
    (∑ y ∈ range (2*M), ashOdd k P y) + ∑ y ∈ range M, ashRow k P (2*y) =
      ∑ y ∈ range (2*M), ashRow k P y := by
  rw [sum_two_mul,sum_two_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have b : ¬Odd (2*j) := Nat.not_odd_iff_even.mpr ⟨j,by omega⟩
  rw [ashOdd,ashOdd,rowOdd,rowOdd,ite_eq_right b,ite_eq_left (odd_two_mul_add_one j),
    mul_zero,zero_add,add_comm]
  rfl

lemma ash_net (p : AshEven P) (k y : ℕ) :
    flag (P y) * rowNet k y = ashRow k P y - ashRow k P (2*y) := by
  rw [ashRow,ashRow,p y,rowNet,mul_sub]

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

def AshLight (P : ℕ → Prop) := Summable (ashOdd 0 P)

lemma ash_row_nn (k : ℕ) (P : ℕ → Prop) (x : ℕ) : 0 ≤ ashRow k P x :=
  mul_nonneg (flag_bounds _).1 (h_row_nn k x)

lemma ash_odd_range (k : ℕ) (P : ℕ → Prop) (x : ℕ) :
    ashOdd k P x ∈ Set.Icc (0:ℝ) (ashRow k P x) := by
  by_cases o : Odd x
  · rw [ashOdd,rowOdd,ite_eq_left o]
    exact ⟨ash_row_nn ..,le_rfl⟩
  rw [ashOdd,rowOdd,ite_eq_right o,mul_zero]
  exact ⟨le_rfl,ash_row_nn ..⟩

lemma ash_half (p : AshEven P) (y : ℕ) :
    ashRow 0 P (2*y) = ashRow 0 P y / 2 := by
  rw [ashRow,ashRow,p,hRow,hRow,trit_zeroth,trit_zeroth]
  push_cast
  ring

lemma ash_all (p : AshEven P) (a : AshLight P) : Summable (ashRow 0 P) := by
  unfold AshLight at a
  refine summable_of_sum_range_le (ash_row_nn 0 P) (c:=2 * ∑' x, ashOdd 0 P x) fun M => ?_
  have f := ash_split 0 P M
  simp_rw [ash_half p,← sum_div] at f
  have g : (∑ y ∈ range M, ashRow 0 P y) ≤ ∑ y ∈ range (2*M), ashRow 0 P y :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => ash_row_nn ..)
  linarith only [f,g,a.sum_le_tsum (range (2*M)) fun y _ => (ash_odd_range ..).1]

lemma ash_peak (k : ℕ) (P : ℕ → Prop) (x : ℕ) :
    ashRow k P x ≤ (2:ℝ)^k * ashRow 0 P x := by
  rw [ashRow,ashRow,hRow,hRow,trit_zeroth,mul_left_comm,← mul_div_assoc ((2:ℝ)^k),mul_one]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (RayAccounting.peak k x)
    (Nat.cast_nonneg _)) (flag_bounds _).1

lemma ash_rows (p : AshEven P) (a : AshLight P) (k : ℕ) :
    Summable (ashRow k P) :=
  Summable.of_nonneg_of_le (ash_row_nn k P) (ash_peak k P) ((ash_all p a).mul_left _)

lemma ash_odds (p : AshEven P) (a : AshLight P) (k : ℕ) :
    Summable (ashOdd k P) :=
  Summable.of_nonneg_of_le (fun _ => (ash_odd_range ..).1) (fun _ => (ash_odd_range ..).2)
    (ash_rows p a k)

lemma ash_sub {P Q : ℕ → Prop} (a : AshLight P) (q : ∀ x, Odd x → Q x → P x) :
    AshLight Q := by
  refine Summable.of_nonneg_of_le (fun _ => (ash_odd_range ..).1) ?_ a
  intro x
  by_cases o : Odd x
  · by_cases g : Q x
    · rw [ashOdd,ashOdd,flag_yes g,flag_yes (q x o g)]
    rw [ashOdd,flag_no g,zero_mul]
    exact (ash_odd_range ..).1
  simp [ashOdd,rowOdd,o]

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

lemma ash_floor (x : ℕ) : 3/4 ≤ factor x := by
  rw [factor]
  split
  · rename_i h
    have g : (1:ℝ) ≤ x := by exact_mod_cast h.pos
    field_simp
    linarith
  norm_num

lemma ash_paid_nn (k : ℕ) (Q : ℕ → Prop) (x : ℕ) : 0 ≤ ashPaid k Q x :=
  mul_nonneg (factor_pos _).le (ash_odd_range ..).1

lemma ash_payable (p : AshEven P) (a : AshLight P) (k : ℕ) :
    Summable (ashPaid k (P ∘ T)) := by
  refine summable_of_sum_range_le (ash_paid_nn _ _) (c:=∑' x, ashRow (k+1) P x) fun M => ?_
  refine le_trans (b:=∑ x ∈ range (2*M), ashPaid k (P ∘ T) x)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => ash_paid_nn ..) ?_
  rw [← ash_finite]
  refine le_trans ?_ ((ash_rows p a (k+1)).sum_le_tsum (range (3*M)) fun _ _ => ash_row_nn ..)
  exact sum_le_sum fun y _ => by rw [ash_net p];exact sub_le_self _ (ash_row_nn ..)

lemma ash_pull (p : AshEven P) (a : AshLight P) : AshLight (P ∘ T) := by
  refine Summable.of_nonneg_of_le (fun _ => (ash_odd_range ..).1) ?_
    ((ash_payable p a 0).mul_left (4/3))
  intro x
  rw [ashPaid,← mul_assoc]
  exact le_mul_of_one_le_left (ash_odd_range ..).1 (by linarith [ash_floor x])

lemma ash_even_limit (p : AshEven P) (a : AshLight P) (k : ℕ) :
    (∑' y, ashOdd k P y) + ∑' y, ashRow k P (2*y) = ∑' y, ashRow k P y := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 2*n by omega) tendsto_id
  have e : Summable (fun y => ashRow k P (2*y)) :=
    (ash_rows p a k).comp_injective (fun i j r => by omega)
  have f := (((ash_odds p a k).hasSum.tendsto_sum_nat.comp t).add e.hasSum.tendsto_sum_nat)
  apply tendsto_nhds_unique _ ((ash_rows p a k).hasSum.tendsto_sum_nat.comp t)
  exact f.congr (ash_split k P)

theorem ash_push (p : AshEven P) (a : AshLight P) (k : ℕ) :
    (∑' x, ashPaid k (P ∘ T) x) = ∑' y, ashOdd (k+1) P y := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 2*n by omega) tendsto_id
  have u : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => show n ≤ 3*n by omega) tendsto_id
  have e : Summable (fun y => ashRow (k+1) P (2*y)) :=
    (ash_rows p a (k+1)).comp_injective (fun i j r => by omega)
  have f := (((ash_rows p a (k+1)).hasSum.tendsto_sum_nat.sub e.hasSum.tendsto_sum_nat).comp u)
  rw [← ash_even_limit p a,add_sub_cancel_right] at f
  apply tendsto_nhds_unique ((ash_payable p a k).hasSum.tendsto_sum_nat.comp t)
  refine f.congr fun n => ?_
  simp only [Function.comp_apply,← ash_finite,ash_net p,sum_sub_distrib]

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-!
## Joint absolute variation of the undiscounting terms

Inside the common period the lost positive and negative masses pay
for the differences. No rate of convergence to the limiting trit
law is needed.
-/

lemma ash_leak (σ : ℝ) (k : ℕ) :
    (∑ x ∈ range (3^k), (1-factor x)*galeMass σ k x) ≤
      galeBudget σ k - galeBudget σ (k+1) := by
  let G := galeMask σ (k+1) ∅
  have v := gale_mask_range σ (k+1) ∅
  have h := gale_shell σ k v
  rw [gale_mask,show galeHit σ (k+1) ∅ = 0 by simp [galeHit],sub_zero] at h
  have q : galeTest σ k (nextReading G) ≤ ∑ x ∈ range (3^k), factor x * galeMass σ k x := by
    rw [gale_rows]
    refine sum_le_sum fun x _ => ?_
    rw [nextReading,mul_assoc]
    exact mul_le_mul_of_nonneg_left (gale_mul (v _) _) (factor_pos _).le
  have e : (∑ x ∈ range (3^k), (1-factor x)*galeMass σ k x) =
      galeTotal σ k - ∑ x ∈ range (3^k), factor x*galeMass σ k x := by
    simp only [sub_mul,one_mul,sum_sub_distrib,galeTotal]
  rw [e,galeBudget,galeBudget]
  unfold G at q
  linarith only [h,q]

lemma ash_jump_eq (v : x < 3^k) :
    |tableCost (k+1) x - tableCost k x| =
    (1-factor x)*galeMass 1 k x + (1-factor x)*galeMass (-1) k x := by
  rw [table_pay,table_pay,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (factor_le _)),
    ← mul_add,galeMass,galeMass,one_mul,neg_one_mul,gale_raw]
  by_cases o : Odd x
  · rw [ite_eq_left ⟨v,o⟩,sub_div]
    generalize h (k+1) x / (x:ℝ) - h k x / (x:ℝ) = z
    rcases le_total 0 z with p|p
    · rw [abs_of_nonneg p,max_eq_left p,max_eq_right (neg_nonpos.mpr p),add_zero]
    rw [abs_of_nonpos p,max_eq_right p,max_eq_left (neg_nonneg.mpr p),zero_add]
  rw [factor,ite_eq_right o,sub_self,zero_mul,zero_mul]

noncomputable def ashStore (k : ℕ) := galeBudget 1 k + galeBudget (-1) k

lemma ash_inside (k : ℕ) :
    (∑ x ∈ range (3^k), |tableCost (k+1) x - tableCost k x|) ≤
      ashStore k - ashStore (k+1) := by
  rw [sum_congr rfl fun x u => ash_jump_eq (mem_range.mp u),sum_add_distrib,ashStore,ashStore]
  linarith only [ash_leak 1 k,ash_leak (-1) k]

lemma ash_debits : Summable (fun k => ashStore k - ashStore (k+1)) := by
  refine summable_of_sum_range_le (c:=ashStore 0) (fun k =>
    (sum_nonneg (fun _ _ => abs_nonneg _)).trans (ash_inside k)) fun n => ?_
  rw [sum_range_sub' ashStore]
  exact sub_le_self _ (add_nonneg (gale_budget_pos ..) (gale_budget_pos ..))

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma ash_small (k x : ℕ) : tableCost k x ≤ (2:ℝ)^k * (1/(x:ℝ)^2) := by
  rw [tableCost]
  split
  next o =>
    have v := o.pos
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (by positivity) (RayAccounting.peak k x) (by positivity) (by nlinarith)
  positivity

lemma ash_table_sum (k : ℕ) : Summable (tableCost k) :=
  Summable.of_nonneg_of_le (table_nonneg k) (ash_small k)
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _)

lemma ash_kick (k : ℕ) (u : 0 < x) :
    |tableCost (k+1) x - tableCost k x| ≤
      (2:ℝ)^(k+1) * (1/(x:ℝ) - 1/((x+1:ℕ):ℝ)) := by
  have g (i : ℕ) (e : i ≤ k+1) :
      tableCost i x ≤ (2:ℝ)^(k+1) * (1/(x:ℝ) - 1/((x+1:ℕ):ℝ)) := by
    have d : 1/(x:ℝ) - 1/((x+1:ℕ):ℝ) = 1 / ((x:ℝ)*(x+1)) := by
      push_cast
      field_simp
      ring
    rw [d,← mul_div_assoc,mul_one,tableCost]
    split
    · exact div_le_div₀ (by positivity) ((RayAccounting.peak i x).trans (pow_le_pow_right₀ (by norm_num) e))
        (by positivity) (by nlinarith)
    positivity
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (table_nonneg ..)).trans (g _ le_rfl),
    (sub_le_self _ (table_nonneg ..)).trans (g _ (Nat.le_succ k))⟩

lemma ash_outside (k : ℕ) (v : 3^k ≤ N) :
    (∑ x ∈ Ico (3^k) N, |tableCost (k+1) x - tableCost k x|) ≤ 2 * ((2:ℝ)/3)^k := by
  have e : 0 < 3^k := by positivity
  refine le_trans (sum_le_sum (s:=Ico (3^k) N) fun x p =>
    ash_kick k (e.trans_le (mem_Ico.mp p).1)) ?_
  rw [← mul_sum,sum_sub_distrib,← neg_sub,← sum_sub_distrib,
    sum_Ico_sub (fun x : ℕ => 1/(x:ℝ)) v,neg_sub]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)) ?_
  push_cast
  rw [div_pow,pow_succ]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def ashJump (k x : ℕ) := |tableCost (k+1) x - tableCost k x|

lemma ash_joint_row (k : ℕ) : Summable (ashJump k) := by
  unfold ashJump
  simpa only [Real.norm_eq_abs] using ((ash_table_sum (k+1)).sub (ash_table_sum k)).norm

lemma ash_joint_bound (k : ℕ) :
    (∑' x, ashJump k x) ≤ ashStore k - ashStore (k+1) + 2 * ((2:ℝ)/3)^k := by
  apply le_of_tendsto (ash_joint_row k).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (3^k)] with N h
  rw [← sum_range_add_sum_Ico _ h]
  exact add_le_add (ash_inside k) (ash_outside k h)

/-- Total absolute change, summed over all depths and all target rows. -/
theorem ash_joint : Summable (Function.uncurry ashJump) := by
  apply (summable_prod_of_nonneg (f:=Function.uncurry ashJump) (fun _ => abs_nonneg _)).mpr
  exact ⟨ash_joint_row,Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    ash_joint_bound (ash_debits.add ((summable_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_left 2))⟩

noncomputable def ashCap (x : ℕ) := tableCost 0 x + ∑' k, ashJump k x

lemma ash_cap_sum : Summable ashCap :=
  (ash_table_sum 0).add ash_joint.prod_symm.prod

lemma ash_cap_nn (x : ℕ) : 0 ≤ ashCap x :=
  add_nonneg (table_nonneg ..) (tsum_nonneg fun _ => abs_nonneg _)

lemma ash_jumps (x n : ℕ) :
    ∑ k ∈ range n, ashJump k x ≤ ∑' k, ashJump k x :=
  (ash_joint.prod_symm.prod_factor x).sum_le_tsum _ (fun _ _ => abs_nonneg _)

lemma ash_cap (k x : ℕ) : tableCost k x ≤ ashCap x := by
  have e : tableCost k x - tableCost 0 x ≤ ∑ i ∈ range k, ashJump i x := by
    rw [← sum_range_sub (fun n => tableCost n x)]
    exact sum_le_sum fun _ _ => le_abs_self _
  rw [ashCap]
  linarith only [e,ash_jumps x k]

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {δ : ℕ → ℕ} {g : ℕ → ℝ}

/-!
## Each coordinate can wait for its own date

The variation bound pays for switching on a coordinate once, then
for each change in its trit table at most once.
-/

noncomputable def ashDelay (P : ℕ → Prop) (δ : ℕ → ℕ) (g : ℕ → ℝ) (r n x : ℕ) :=
  if P x ∧ δ x ≤ n then g x * tableCost (r+(n-δ x)) x else 0

def AshBound (g : ℕ → ℝ) := Summable (fun x => |g x| * ashCap x)

lemma ash_delay_bound (P : ℕ → Prop) (δ : ℕ → ℕ) (g : ℕ → ℝ) (r n x : ℕ) :
    ‖ashDelay P δ g r n x‖ ≤ |g x| * ashCap x := by
  rw [ashDelay]
  split
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (table_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (ash_cap ..) (abs_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (abs_nonneg _) (ash_cap_nn x)

lemma ash_delay_sum (a : AshBound g) (P : ℕ → Prop) (δ : ℕ → ℕ) (r n : ℕ) :
    Summable (ashDelay P δ g r n) :=
  Summable.of_norm_bounded a (ash_delay_bound P δ g r n)

lemma ash_delay_late (P : ℕ → Prop) (δ : ℕ → ℕ) (g : ℕ → ℝ) (x : ℕ) :
    Tendsto (fun n => ashDelay P δ g 0 n x) atTop (𝓝 (flag (P x) * g x * traceCost x)) := by
  by_cases e : P x
  · rw [flag_yes e,one_mul]
    apply (tendsto_add_atTop_iff_nat (δ x)).mp
    simpa [ashDelay,e] using (table_limit x).const_mul (g x)
  rw [flag_no e]
  simp [ashDelay,e]

lemma ash_delay_limit (a : AshBound g) (P : ℕ → Prop) (δ : ℕ → ℕ) :
    Tendsto (fun n => ∑' x, ashDelay P δ g 0 n x) atTop
      (𝓝 (∑' x, flag (P x) * g x * traceCost x)) :=
  tendsto_tsum_of_dominated_convergence a (ash_delay_late P δ g)
    (Eventually.of_forall fun _ _ => ash_delay_bound ..)

noncomputable def ashDebit (P : ℕ → Prop) (δ : ℕ → ℕ) (g : ℕ → ℝ) (x n : ℕ) :=
  |ashDelay P δ g 0 (n+1) x - ashDelay P δ g 0 n x|

lemma ash_daily (P : ℕ → Prop) (δ : ℕ → ℕ) (g : ℕ → ℝ) (x n : ℕ) :
    (∑ i ∈ range n, ashDebit P δ g x i) ≤
      if P x ∧ δ x ≤ n then |g x| * (tableCost 0 x + ∑ j ∈ range (n-δ x), ashJump j x)
      else 0 := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    split
    · exact mul_nonneg (abs_nonneg _) (add_nonneg (table_nonneg ..)
        (sum_nonneg fun _ _ => abs_nonneg _))
    exact le_rfl
  | succ n ih =>
    rw [sum_range_succ,ashDebit,ashDelay,ashDelay,zero_add,zero_add]
    by_cases q : P x ∧ δ x ≤ n
    · have h : P x ∧ δ x ≤ n+1 := ⟨q.1,q.2.trans (Nat.le_succ _)⟩
      rw [ite_eq_left q] at ih
      rw [ite_eq_left q,ite_eq_left h,ite_eq_left h,show n+1-δ x=n-δ x+1 by omega,
        sum_range_succ,← mul_sub,abs_mul,← add_assoc,mul_add _ (_+_) _]
      exact add_le_add ih le_rfl
    rw [ite_eq_right q] at ih
    rw [ite_eq_right q,sub_zero]
    by_cases h : P x ∧ δ x ≤ n+1
    · have z : ¬ δ x ≤ n := fun u => q ⟨h.1,u⟩
      rw [ite_eq_left h,ite_eq_left h,show n+1-δ x=0 by omega,sum_range_zero,
        add_zero,abs_mul,abs_of_nonneg (table_nonneg ..)]
      exact add_le_of_nonpos_left ih
    rw [ite_eq_right h,ite_eq_right h,abs_zero,add_zero]
    exact ih

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {δ : ℕ → ℕ} {g : ℕ → ℝ}

lemma ash_debit_bound (P : ℕ → Prop) (δ : ℕ → ℕ) (g : ℕ → ℝ) (x n : ℕ) :
    (∑ i ∈ range n, ashDebit P δ g x i) ≤ |g x| * ashCap x := by
  refine (ash_daily P δ g x n).trans ?_
  split
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (ash_jumps ..)) (abs_nonneg _)
  exact mul_nonneg (abs_nonneg _) (ash_cap_nn x)

lemma ash_debit_series (a : AshBound g) (P : ℕ → Prop) (δ : ℕ → ℕ) :
    Summable (Function.uncurry (ashDebit P δ g)) := by
  have t (x : ℕ) : Summable (ashDebit P δ g x) :=
    summable_of_sum_range_le (fun _ => abs_nonneg _) (ash_debit_bound P δ g x)
  apply (summable_prod_of_nonneg (f:=Function.uncurry (ashDebit P δ g))
    (fun _ => abs_nonneg _)).mpr
  exact ⟨t,Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (fun x => le_of_tendsto' (t x).hasSum.tendsto_sum_nat (ash_debit_bound P δ g x)) a⟩

theorem ash_delay_bv (a : AshBound g) (P : ℕ → Prop) (δ : ℕ → ℕ) :
    Summable (fun n => |(∑' x, ashDelay P δ g 0 (n+1) x) -
      ∑' x, ashDelay P δ g 0 n x|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    (ash_debit_series a P δ).prod_symm.prod
  intro n
  have h := ash_delay_sum a P δ 0 (n+1)
  have f := ash_delay_sum a P δ 0 n
  rw [← h.tsum_sub f,← Real.norm_eq_abs]
  exact norm_tsum_le_tsum_norm (h.sub f).norm

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

/-- The inverse tree is cut at the first contact with S, including time zero. -/
def AshHit (S : Finset ℕ) (n x : ℕ) :=
  oddPath x n ∈ S ∧ ∀ i < n, oddPath x i ∉ S

def AshReach (S : Finset ℕ) (x : ℕ) := ∃ i, T^[i] x ∈ S

noncomputable def ashDepth (S : Finset ℕ) (x : ℕ) :=
  if v : ∃ n, oddPath x n ∈ S then Nat.find v else 0

def AshSet (S : Finset ℕ) := ∀ y ∈ S, Odd y

lemma ash_even (S : Finset ℕ) (n : ℕ) : AshEven (AshHit S n) := by
  intro y
  have g : oddStem (2*y) = oddStem y := by
    have e := stem_even (show Even (2*y) from ⟨y,two_mul _⟩)
    rwa [T_even,eq_comm] at e
  simp only [AshHit,oddPath,g]

lemma ash_path (o : Odd x) (n : ℕ) : oddPath x (n+1) = oddPath (T x) n := by
  rw [oddPath,stem_odd o,Function.iterate_succ_apply]
  rfl

lemma ash_base (o : Odd x) : AshHit S 0 x ↔ x ∈ S := by
  simp [AshHit,oddPath,stem_odd o]

lemma ash_step (o : Odd x) (n : ℕ) :
    AshHit S (n+1) x ↔ x ∉ S ∧ AshHit S n (T x) := by
  rw [AshHit,ash_path o,AshHit]
  have e : oddPath x 0 = x := stem_odd o
  constructor
  · rintro ⟨a,g⟩
    exact ⟨e ▸ g 0 (Nat.zero_lt_succ _),a,fun i v => (ash_path o i) ▸ g (i+1) (by omega)⟩
  rintro ⟨u,h,f⟩
  refine ⟨h,?_⟩
  rintro (_|i) l
  · rwa [e]
  rw [ash_path o]
  exact f _ (by omega)

lemma ash_light (S : Finset ℕ) (n : ℕ) : AshLight (AshHit S n) := by
  induction n with
  | zero =>
    apply summable_of_ne_finset_zero (s:=S)
    intro x h
    by_cases o : Odd x
    · rw [ashOdd,flag_no (mt (ash_base o).mp h),zero_mul]
    simp [ashOdd,rowOdd,o]
  | succ n ih =>
    exact ash_sub (ash_pull (ash_even S n) ih) fun _ o h => ((ash_step o n).mp h).2

lemma ash_reach (s : AshSet S) (x : ℕ) :
    AshReach S x ↔ ∃ n, oddPath x n ∈ S := by
  constructor
  · rintro ⟨t,r⟩
    obtain ⟨i,u⟩ := odd_earlier x t
    rw [stem_odd (s _ r)] at u
    exact ⟨i,by rwa [oddPath,u]⟩
  rintro ⟨i,p⟩
  obtain ⟨t,_,e,_⟩ := chronological_odd x i
  exact ⟨t,e.symm ▸ p⟩

lemma ash_date (s : AshSet S) (n x : ℕ) :
    AshHit S n x ↔ AshReach S x ∧ ashDepth S x = n := by
  rw [ash_reach s,ashDepth]
  constructor
  · rintro ⟨h,e⟩
    have g : ∃ i, oddPath x i ∈ S := ⟨n,h⟩
    rw [dite_eq_left g]
    exact ⟨g,le_antisymm (Nat.find_min' g h)
      (Nat.le_of_not_gt fun p => e _ p (Nat.find_spec g))⟩
  rintro ⟨h,e⟩
  rw [dite_eq_left h] at e
  subst n
  exact ⟨Nat.find_spec h,fun _ l => Nat.find_min h l⟩

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

/-- Convert a cost row back to an odd row. -/
noncomputable def ashInitial (S : Finset ℕ) (x : ℕ) : ℝ :=
  if x ∈ S then 3*(x:ℝ)+1 else 0

/-- At first return the old root must be subtracted once. -/
noncomputable def ashCorrect (S : Finset ℕ) (x : ℕ) : ℝ := 1 - ashInitial S x

noncomputable def ashSlice (S : Finset ℕ) (k n x : ℕ) :=
  flag (AshHit S n (T x)) * ashCorrect S x * tableCost k x

lemma ash_convert (k x : ℕ) :
    (3*(x:ℝ)+1) * tableCost k x = rowOdd k x := by
  rw [rowOdd,tableCost]
  split
  next o =>
    have e := o.pos
    rw [hRow]
    field_simp
  rw [mul_zero]

lemma ash_start (S : Finset ℕ) (k x : ℕ) :
    ashOdd k (AshHit S 0) x = ashInitial S x * tableCost k x := by
  by_cases o : Odd x
  · rw [ashOdd,ash_base o,ashInitial]
    by_cases v : x ∈ S
    · rw [flag_yes v,one_mul,ite_eq_left v,ash_convert]
    rw [flag_no v,ite_eq_right v,zero_mul,zero_mul]
  simp [ashOdd,rowOdd,tableCost,o]

lemma ash_recur (S : Finset ℕ) (k n x : ℕ) :
    ashOdd k (AshHit S (n+1)) x =
      ashPaid k (AshHit S n ∘ T) x + ashSlice S k n x := by
  rw [ash_diff,ashOdd,ashOdd,ashFee,Function.comp_apply,ashSlice,ashCorrect,ashInitial]
  by_cases o : Odd x
  · rw [ash_step o]
    by_cases e : x ∈ S
    · rw [flag_no (fun p => p.1 e),ite_eq_left e,← ash_convert]
      ring
    rw [ite_eq_right e,and_iff_right e]
    ring
  simp [rowOdd,tableCost,o]

noncomputable def ashLevel (S : Finset ℕ) (k n : ℕ) := ∑' x, ashOdd k (AshHit S n) x

lemma ash_slice_sum (S : Finset ℕ) (k n : ℕ) : Summable (ashSlice S k n) := by
  refine ((ash_odds (ash_even S (n+1)) (ash_light S _) k).sub
    (ash_payable (ash_even S n) (ash_light S _) k)).congr fun x => ?_
  rw [ash_recur,add_sub_cancel_left]

theorem ash_level_step (S : Finset ℕ) (k n : ℕ) :
    ashLevel S k (n+1) = ashLevel S (k+1) n + ∑' x, ashSlice S k n x := by
  rw [ashLevel,ashLevel,← ash_push (ash_even S n) (ash_light S n),
    ← (ash_payable (ash_even S n) (ash_light S n) k).tsum_add (ash_slice_sum S k n)]
  exact tsum_congr fun x => ash_recur S k n x

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

lemma ash_initial_sum (S : Finset ℕ) : AshBound (ashInitial S) := by
  apply summable_of_ne_finset_zero (s:=S)
  intro x h
  simp [ashInitial,h]

lemma ash_correct_sum (S : Finset ℕ) : AshBound (ashCorrect S) := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (ash_cap_nn _)) ?_
    (ash_cap_sum.add (ash_initial_sum S))
  intro x
  rw [ashCorrect]
  have z := mul_le_mul_of_nonneg_right (abs_sub 1 (ashInitial S x)) (ash_cap_nn x)
  rwa [abs_one,add_mul,one_mul] at z

def AshNext (S : Finset ℕ) (x : ℕ) := AshReach S (T x)

noncomputable def ashWhen (S : Finset ℕ) (x : ℕ) := ashDepth S (T x) + 1

noncomputable def ashAfter (S : Finset ℕ) :=
  ashDelay (AshNext S) (ashWhen S) (ashCorrect S)

noncomputable def ashBegin (S : Finset ℕ) :=
  ashDelay (fun _ => True) (fun _ => 0) (ashInitial S)

lemma ash_after_step (s : AshSet S) (k n x : ℕ) :
    ashAfter S k (n+1) x = ashAfter S (k+1) n x + ashSlice S k n x := by
  rw [ashAfter,ashDelay,ashDelay,ashSlice,ash_date s,AshNext,ashWhen]
  by_cases e : AshReach S (T x)
  · rcases lt_trichotomy (ashDepth S (T x)) n with v|v|v
    · rw [ite_eq_left ⟨e,by omega⟩,ite_eq_left ⟨e,by omega⟩,flag_no (fun p => v.ne p.2),
        zero_mul,zero_mul,add_zero]
      congr 2
      omega
    · rw [ite_eq_left ⟨e,by omega⟩,ite_eq_right (fun p => by omega),flag_yes ⟨e,v⟩,
        v,tsub_self,add_zero,one_mul,zero_add]
    rw [ite_eq_right (fun p => by omega),ite_eq_right (fun p => by omega),
      flag_no (fun p => v.ne' p.2),zero_mul,zero_mul,zero_add]
  rw [ite_eq_right (fun p => e p.1),ite_eq_right (fun p => e p.1),
    flag_no (fun p => e p.1),zero_mul,zero_mul,zero_add]

theorem ash_expand (s : AshSet S) (k n : ℕ) :
    ashLevel S k n = (∑' x, ashBegin S k n x) + ∑' x, ashAfter S k n x := by
  induction n generalizing k with
  | zero =>
    have u (x : ℕ) : ashAfter S k 0 x = 0 := by
      rw [ashAfter,ashDelay,ashWhen,ite_eq_right (fun p => by omega)]
    simp_rw [u,tsum_zero,add_zero,ashLevel]
    exact tsum_congr fun x => by
      rw [ash_start,ashBegin,ashDelay,ite_eq_left ⟨trivial,le_rfl⟩,tsub_self,add_zero]
  | succ n ih =>
    have ha : Summable (ashAfter S (k+1) n) := ash_delay_sum (ash_correct_sum S) _ _ _ _
    rw [ash_level_step,ih,add_assoc,
      ← ha.tsum_add
        (ash_slice_sum S k n)]
    congr 1
    · exact tsum_congr fun x => by
        simp only [ashBegin,ashDelay,Nat.sub_zero,Nat.zero_le,true_and,ite_true,
          show k+1+n=k+(n+1) by omega]
    exact tsum_congr fun x => (ash_after_step s k n x).symm

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

lemma ash_reach_step (h : x ∉ S) : AshReach S (T x) ↔ AshReach S x := by
  constructor
  · rintro ⟨i,u⟩
    exact ⟨i+1,by rwa [Function.iterate_succ_apply]⟩
  rintro ⟨_|i,u⟩
  · exact (h u).elim
  exact ⟨i,by rwa [Function.iterate_succ_apply] at u⟩

lemma ash_upper (t : S ⊆ range R) (x : ℕ) (u : R < x) :
    AshReach S (T x) ↔ AshReach S x :=
  ash_reach_step (fun p => (mem_range.mp (t p)).not_ge u.le)

lemma ash_needs (t : S ⊆ range R) : NeedsVisit R (AshReach S) := by
  rintro x ⟨i,e⟩
  exact ⟨i,(mem_range.mp (t e)).le⟩

lemma ash_entry (s : AshSet S) (x : ℕ) :
    ashInitial S x * traceCost x = if x ∈ S then rootValue x else 0 := by
  rw [ashInitial]
  by_cases h : x ∈ S
  · have u := (s x h).pos
    rw [ite_eq_left h,ite_eq_left h,traceCost,ite_eq_left (s x h),traceValue]
    field_simp
  rw [ite_eq_right h,ite_eq_right h,zero_mul]

lemma ash_edge (s : AshSet S) (x : ℕ) :
    flag True * ashInitial S x * traceCost x +
        flag (AshNext S x) * ashCorrect S x * traceCost x =
      flag (AshReach S (T x))*traceCost x -
        (flag (AshReach S (T x))-flag (AshReach S x))*rootValue x := by
  rw [flag_yes trivial,one_mul,AshNext,ashCorrect,mul_sub,sub_mul,mul_one,
    mul_assoc (flag _) (ashInitial _ _) _,ash_entry s]
  by_cases u : x ∈ S
  · rw [ite_eq_left u,flag_yes (show AshReach S x from ⟨0,u⟩)]
    ring
  rw [ite_eq_right u,ash_reach_step u]
  ring

lemma ash_channel_sum (a : AshBound F) (P : ℕ → Prop) :
    Summable (fun x => flag (P x) * F x * traceCost x) := by
  refine Summable.of_norm_bounded a fun x => ?_
  exact le_of_tendsto' (ash_delay_late P (fun _ => 0) F x).norm fun _ => ash_delay_bound ..

theorem ash_limit (s : AshSet S) {ρ : ℝ}
    (p : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (ashLevel S 0) atTop (𝓝 (scale * ρ)) := by
  obtain ⟨R,t⟩ := exists_nat_subset_range S
  have f := (ash_delay_limit (ash_initial_sum S) (fun _ => True) (fun _ => 0)).add
    (ash_delay_limit (ash_correct_sum S) (AshNext S) (ashWhen S))
  rw [← (ash_channel_sum (ash_initial_sum S) (fun _ => True)).tsum_add
    (ash_channel_sum (ash_correct_sum S) (AshNext S))] at f
  simp_rw [ash_edge s] at f
  have e := finite_visit_trace (ash_needs t) (ash_upper t) p
  let G (x : ℕ) := (flag (AshReach S (T x))-flag (AshReach S x))*rootValue x
  have u : ∀ x ∉ range (2*(R+1)), G x = 0 := by
    intro x h
    have q := mt mem_range.mpr h
    unfold G
    rw [ash_upper t x (by omega),sub_self,zero_mul]
  have z : (∑' x, G x) = edgeToll R (AshReach S) rootValue := tsum_eq_sum u
  rw [(masked_sum trace_cost_sum (fun x => AshReach S (T x))).tsum_sub
    (summable_of_ne_finset_zero u),z,← portion,e] at f
  exact f.congr fun n => (ash_expand s 0 n).symm

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

/-- Reciprocal mass arriving at the specified finite set for the first
time at exactly the nth odd step. All positive odd starts count. -/
noncomputable def ashWeight (S : Finset ℕ) (n x : ℕ) : ℝ :=
  if Odd x ∧ AshHit S n x then 1/(x:ℝ) else 0

noncomputable def harmonicLevel (S : Finset ℕ) (n : ℕ) := ∑' x, ashWeight S n x

lemma ash_equal (S : Finset ℕ) (n : ℕ) : ashWeight S n = ashOdd 0 (AshHit S n) := by
  funext x
  by_cases o : Odd x
  · rw [ashWeight,ashOdd,rowOdd,ite_eq_left o,hRow,trit_zeroth]
    by_cases v : AshHit S n x
    · rw [ite_eq_left ⟨o,v⟩,flag_yes v,one_mul]
    rw [ite_eq_right (fun p => v p.2),flag_no v,zero_mul]
  simp [ashWeight,ashOdd,rowOdd,o]

theorem harmonic_summable (S : Finset ℕ) (n : ℕ) : Summable (ashWeight S n) := by
  rw [ash_equal]
  exact ash_light S n

lemma harmonic_equal (S : Finset ℕ) : harmonicLevel S = ashLevel S 0 := by
  funext n
  rw [harmonicLevel,ash_equal,ashLevel]

theorem harmonic_bv (s : AshSet S) :
    Summable (fun n => |harmonicLevel S (n+1) - harmonicLevel S n|) := by
  have g : Summable (fun n => |(∑' x, ashBegin S 0 (n+1) x) - ∑' x, ashBegin S 0 n x|) :=
    ash_delay_bv (ash_initial_sum S) _ _
  have f : Summable (fun n => |(∑' x, ashAfter S 0 (n+1) x) - ∑' x, ashAfter S 0 n x|) :=
    ash_delay_bv (ash_correct_sum S) _ _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (g.add f)
  intro n
  rw [harmonic_equal,ash_expand s,ash_expand s,add_sub_add_comm]
  exact abs_add_le .. 

theorem harmonic_limit (s : AshSet S) {ρ : ℝ}
    (p : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) :
    Tendsto (harmonicLevel S) atTop (𝓝 (scale * ρ)) := by
  rw [harmonic_equal]
  exact ash_limit s p

theorem harmonic_law (s : AshSet S) :
    ∃ ρ : ℝ, Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ) ∧
      Tendsto (harmonicLevel S) atTop (𝓝 (scale * ρ)) := by
  obtain ⟨R,t⟩ := exists_nat_subset_range S
  have e : ∀ y, AshReach S (2*y) ↔ AshReach S y := by
    intro y
    have q : 2*y ∉ S := fun p =>
      Nat.not_odd_iff_even.mpr (show Even (2*y) from ⟨y,two_mul _⟩) (s _ p)
    rw [← ash_reach_step q,T_even]
  obtain ⟨ρ,p,_⟩ := odd_limit e R (ash_upper t)
  exact ⟨ρ,p,harmonic_limit s p⟩

end CollatzConjecture.Ceiling.HarmonicLevels

namespace CollatzConjecture.Ceiling.HarmonicLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (trit_zeroth)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {Q : ℕ → Prop}

lemma ash_one : AshSet {1} := by
  intro x g
  rw [mem_singleton] at g
  rw [g]
  exact odd_one

lemma ash_home : AshReach {1} = ReachesOne := by
  funext x
  apply propext
  simp only [AshReach,mem_singleton,reachesOne_iff_shortcut]
  rfl

theorem harmonic_home {ρ : ℝ} (p : Tendsto basinOneFraction atTop (𝓝 ρ)) :
    Tendsto (harmonicLevel {1}) atTop (𝓝 (scale * ρ)) := by
  refine harmonic_limit ash_one ?_
  rw [ash_home]
  exact p

theorem harmonic_compare :
    Tendsto (fun n => harmonicLevel {1} n - fourthLevel n) atTop (𝓝 0) := by
  obtain ⟨b,p⟩ := basin_law
  have t := (harmonic_home p).sub (level_limit p)
  rwa [sub_self] at t

/-- Two different inverse clocks yield the same test for both steps. -/
theorem harmonic_exact :
    Tendsto (harmonicLevel {1}) atTop (𝓝 scale) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  rw [← fourth_exact]
  constructor
  · intro h
    have e := h.sub harmonic_compare
    rw [sub_zero] at e
    exact e.congr fun n => sub_sub_cancel _ _
  intro h
  have e := harmonic_compare.add h
  rw [zero_add] at e
  exact e.congr fun n => sub_add_cancel _ _

theorem harmonic_test :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ n ≥ A, scale - ε < harmonicLevel {1} n) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  rw [← harmonic_exact]
  constructor
  · intro h
    obtain ⟨ρ,p,t⟩ := harmonic_law ash_one
    have a : ρ ≤ 1 := le_of_tendsto' p fun n => prob_le n _
    have f : scale ≤ scale * ρ := by
      by_contra! q
      let ε := (scale - scale * ρ)/2
      have u : 0 < ε := half_pos (sub_pos.mpr q)
      have v : scale * ρ < scale - ε := by dsimp [ε];linarith
      obtain ⟨A,b⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds v))
      obtain ⟨n,l,g⟩ := h ε u A
      exact g.not_ge (b n l).le
    rwa [le_antisymm (mul_le_of_le_one_right scale_pos.le a) f] at t
  intro h ε e A
  obtain ⟨n,u,v⟩ := ((eventually_ge_atTop A).and
    (h.eventually (lt_mem_nhds (sub_lt_self _ e)))).exists
  exact ⟨n,u,v⟩

end CollatzConjecture.Ceiling.HarmonicLevels
