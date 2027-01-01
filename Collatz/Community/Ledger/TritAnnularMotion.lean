import Collatz.Community.Ledger.TritAnnularMoments
import Collatz.Community.Ledger.TritScheduledMoments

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
# Moving frequencies and shrinking intervals at once

In TritAnnularMoments use the full-period normalization and put
  A(l,K,m) = sum_{j<=K, R/2^(l+1)<y/3^j<=R/2^l}
               (h_{j+1}(y)-h_j(y))/y * chi(y/3^j)^m,
0<R<1/2. All rows, both parities.

* rill_energy. If any positive orbit escapes, some c>0 satisfies
    (1/n) sum_{1<=d<=n} |A(l,K,qd)|^2 >= c
  for all sufficiently large l and n, for ALL K>=l, and for
  every spacing q. This also holds with the full infinite sum.
  No relative growth rates are needed.
* rill_test. All orbits are bounded iff there are simultaneously
  arbitrarily large l,n with arbitrarily small such mean on
  some progression of positive multiples and some K>=l.
* rill_multiples. For any tolerance, at each sufficiently late l
  a bounded positive multiplier of any q returns the complex
  coefficient to within tolerance of netLimit.
* rill_variation. For a strictly increasing cutoff K(l), choose
  an arbitrary m=m(l) at each step. The sum over l of
    |A(l+1,K(l+1),m)-A(l,K(l),m)| / (1 + (2 pi/log 2) m)
  is bounded by 19 sum_x |newTrit(0,x)|. The same holds for
  the infinite sums. rill_finite and rill_full give the bounds.

Compare Anton Shakov n-69b0256e63. Compactness is applied to the
actual moving phase vectors. A double visit can cause a previously
included source to drop out at the next cutoff. The same decreasing
quantity that pays for the extra term also pays for this loss.
No upper estimate ruling out escape is claimed.
-/

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

/-- Variation of a single phasor with its actual weight. -/
lemma rill_note (m : ℕ) (g : High x) (t : i ≤ j) :
    ‖coveNote m x j - coveNote m x i‖ ≤
      (1+strideRate*m) * (pathWeight x i - pathWeight x j) := by
  let z := prism x / prism 3 ^ kk x
  let a := fun n => ((z / prism (pathWeight x n):Circle):ℂ)^m
  have v := path_anti x t
  have h : pathWeight x j * ‖a j - a i‖ ≤ strideRate*m*(pathWeight x i - pathWeight x j) :=
    stride_diff _ z (path_range ..).1 v
  simp only [coveNote,coveTone,cove_phase _ (high_pos g)]
  change ‖(pathWeight x j:ℂ)*a j - (pathWeight x i:ℂ)*a i‖ ≤ _
  rw [show (pathWeight x j:ℂ)*a j - (pathWeight x i:ℂ)*a i =
    (pathWeight x j:ℂ)*(a j - a i) - ((pathWeight x i - pathWeight x j:ℝ):ℂ)*a i
    by push_cast;ring]
  refine (norm_sub_le ..).trans ?_
  have e : ‖a i‖ = 1 := by rw [show a i = ((z / prism (pathWeight x i):Circle):ℂ)^m from rfl,
    norm_pow,Circle.norm_coe,one_pow]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (path_range ..).1.le,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr v),e,mul_one]
  linarith only [h]

noncomputable def rillKept (K x i : ℕ) :=
  if kk x + shortcutOddCount i x ≤ K then pathWeight x i else 0

lemma rill_kept (m K x i : ℕ) : ‖coveSelect K m x i‖ = rillKept K x i := by
  rw [coveSelect,rillKept]
  split <;> simp only [cove_note_norm,norm_zero]

lemma rill_range (K x i : ℕ) : 0 ≤ rillKept K x i ∧ rillKept K x i ≤ pathWeight x i := by
  rw [rillKept]
  split
  · exact ⟨(path_range ..).1.le,le_rfl⟩
  exact ⟨le_rfl,(path_range ..).1.le⟩

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma rill_drop (u : 0 < C) (v : C < 1/2) (g : High x)
    (e : K < N) (a : kk x + shortcutOddCount (coveDate C x l) x ≤ K)
    (b : ¬kk x + shortcutOddCount (coveDate C x (l+1)) x ≤ N) :
    pathWeight x (coveDate C x l) ≤ coveVault C x l - coveVault C x (l+1) := by
  have t := (cove_gap l u v g).1
  have f := cove_count_grows x _ _ t.le
  exact cove_spend u v g (by omega)

lemma rill_move (m : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) (e : K < N)
    (l : ℕ) :
    ‖coveSelect N m x (coveDate C x (l+1)) - coveSelect K m x (coveDate C x l)‖ ≤
      (2+strideRate*m) * (pathWeight x (coveDate C x l) - pathWeight x (coveDate C x (l+1))) +
      (rillKept N x (coveDate C x (l+1)) - rillKept K x (coveDate C x l)) +
      2 * (coveVault C x l - coveVault C x (l+1)) := by
  have t := (cove_gap l u v g).1.le
  have f := sub_nonneg.mpr (cove_vault_anti u v g (Nat.le_succ l))
  have p := stride_rate_pos
  have d := sub_nonneg.mpr (path_anti x t)
  have w := mul_nonneg (show (0:ℝ) ≤ strideRate*m by positivity) d
  simp only [coveSelect,rillKept]
  split_ifs with h j j
  · linarith only [rill_note m g t,f]
  · rw [sub_zero,cove_note_norm]
    linarith only [d,w,f]
  · rw [zero_sub,norm_neg,cove_note_norm]
    linarith only [d,w,rill_drop u v g e j h]
  rw [sub_zero,norm_zero]
  linarith only [d,w,f]

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def rillBase (K : ℕ) (R : ℝ) (x l : ℕ) :=
  3 * pathWeight x (coveDate R x l) - rillKept K x (coveDate R x l) +
    3 * coveVault R x l + coveVault R x (l+1)

lemma rill_base_range (K x l : ℕ) (u : 0 < C) :
    0 ≤ rillBase K C x l ∧ rillBase K C x l ≤ 19 := by
  have p := path_range x (coveDate C x l)
  have f := rill_range K x (coveDate C x l)
  rw [rillBase]
  constructor
  · linarith [cove_vault_nn x l u,cove_vault_nn x (l+1) u]
  linarith [cove_vault_le x l u,cove_vault_le x (l+1) u]

lemma rill_select_bound (m : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) (e : K < N)
    (l : ℕ) :
    ‖coveTake N C m x (l+1) - coveTake K C m x l‖ ≤
      rillBase K C x l - rillBase N C x (l+1) +
        (strideRate*m-1) *
          (pathWeight x (coveDate C x l) - pathWeight x (coveDate C x (l+1))) := by
  have t := dist_triangle4 (coveTake N C m x (l+1)) (coveSelect N m x (coveDate C x (l+1)))
    (coveSelect K m x (coveDate C x l)) (coveTake K C m x l)
  rw [dist_comm (coveSelect K m x (coveDate C x l)) (coveTake K C m x l)] at t
  simp only [dist_eq_norm] at t
  unfold rillBase
  linarith only [t,cove_extra K m l u v g,cove_extra N m (l+1) u v g,rill_move m u v g e l]

lemma rill_base_loss (u : 0 < C) (v : C < 1/2) (g : High x) (e : K < N) (l : ℕ) :
    pathWeight x (coveDate C x l) - pathWeight x (coveDate C x (l+1)) ≤
      rillBase K C x l - rillBase N C x (l+1) := by
  have h := rill_select_bound 0 u v g e l
  exact by simpa only [Nat.cast_zero,mul_zero,zero_sub,neg_mul,one_mul,
    ← sub_eq_add_neg,sub_nonneg] using ((norm_nonneg _).trans h)

theorem rill_step (m : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x) (e : K < N) (l : ℕ) :
    ‖coveTake N C m x (l+1) - coveTake K C m x l‖ ≤
      (1+strideRate*m) * (rillBase K C x l - rillBase N C x (l+1)) := by
  have a := sub_nonneg.mpr (path_anti x (cove_gap l u v g).1.le)
  have f := stride_rate_pos
  have s := mul_le_mul_of_nonneg_left (rill_base_loss u v g e l)
    (show (0:ℝ) ≤ strideRate*m by positivity)
  linarith only [rill_select_bound m u v g e l,s,a]

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def rillCharge (K : ℕ) (R : ℝ) (l x : ℕ) :=
  ‖newTrit 0 x‖ * rillBase K R x l

noncomputable def rillCost (K : ℕ) (R : ℝ) (l : ℕ) :=
  ∑' x, rillCharge K R l x

noncomputable def rillTotal := (∑' x, ‖newTrit 0 x‖) * 19

lemma rill_nn (K l x : ℕ) (u : 0 < C) : 0 ≤ rillCharge K C l x :=
  mul_nonneg (norm_nonneg _) (rill_base_range K x l u).1

lemma rill_le (K l x : ℕ) (u : 0 < C) : rillCharge K C l x ≤ ‖newTrit 0 x‖ * 19 :=
  mul_le_mul_of_nonneg_left (rill_base_range K x l u).2 (norm_nonneg _)

lemma rill_sum (K l : ℕ) (u : 0 < C) : Summable (rillCharge K C l) :=
  Summable.of_nonneg_of_le (fun _ => rill_nn K l _ u)
    (fun _ => rill_le K l _ u) (newTrit_first.norm.mul_right 19)

lemma rill_range_sum (K l : ℕ) (u : 0 < C) :
    0 ≤ rillCost K C l ∧ rillCost K C l ≤ rillTotal := by
  refine ⟨tsum_nonneg (fun _ => rill_nn K l _ u),?_⟩
  rw [rillTotal,← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun _ => rill_le K l _ u) (rill_sum K l u)
    (newTrit_first.norm.mul_right 19)

noncomputable def rillPiece (K : ℕ) (R : ℝ) (l m x : ℕ) :=
  (newTrit 0 x:ℂ) * coveTake K R m x l

lemma rill_piece_sum (K : ℕ) (R : ℝ) (l m : ℕ) : Summable (rillPiece K R l m) :=
  Summable.of_norm_bounded (newTrit_first.norm.mul_left 2) (fun _ => cove_dominate ..)

lemma rill_diff (m x : ℕ) (u : 0 < C) (v : C < 1/2) (e : K < N) (l : ℕ) :
    ‖rillPiece N C (l+1) m x - rillPiece K C l m x‖ ≤
      (1+strideRate*m) * (rillCharge K C l x - rillCharge N C (l+1) x) := by
  rw [rillPiece,rillPiece,← mul_sub,norm_mul,Complex.norm_real,rillCharge,rillCharge,← mul_sub,
    mul_left_comm (1+strideRate*m)]
  by_cases g : High x
  · exact mul_le_mul_of_nonneg_left (rill_step m u v g e l) (norm_nonneg _)
  simp [newTrit_off g]

theorem rill_change (m : ℕ) (u : 0 < C) (v : C < 1/2) (e : K < N) (l : ℕ) :
    ‖coveWindow N C (l+1) (coveTone m) - coveWindow K C l (coveTone m)‖ ≤
      (1+strideRate*m) * (rillCost K C l - rillCost N C (l+1)) := by
  rw [cove_eval _ _ _ u v,cove_eval _ _ _ u v]
  change ‖(∑' x, rillPiece N C (l+1) m x) - ∑' x, rillPiece K C l m x‖ ≤ _
  rw [← (rill_piece_sum ..).tsum_sub (rill_piece_sum ..),rillCost,rillCost,
    ← (rill_sum _ _ u).tsum_sub (rill_sum _ _ u),← tsum_mul_left]
  have h := (rill_piece_sum N C (l+1) m).sub (rill_piece_sum K C l m)
  exact (norm_tsum_le_tsum_norm h.norm).trans (Summable.tsum_le_tsum
    (fun x => rill_diff m x u v e l) h.norm (((rill_sum K l u).sub
      (rill_sum N (l+1) u)).mul_left _))

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def rillRead (H₁ : ℕ → ℕ) (R : ℝ) (m l : ℕ) :=
  coveWindow (H₁ l) R l (coveTone m)

noncomputable def rillDrift (Z : ℕ → ℕ → ℂ) (F : ℕ → ℕ) (l : ℕ) :=
  ‖Z (F l) (l+1) - Z (F l) l‖ / (1 + strideRate * F l)

lemma rill_drift_nn (Z : ℕ → ℕ → ℂ) (F : ℕ → ℕ) (l : ℕ) :
    0 ≤ rillDrift Z F l := by
  have := stride_rate_pos
  unfold rillDrift
  positivity

lemma rill_finite (F : ℕ → ℕ) (u : 0 < C) (v : C < 1/2)
    {H₁ : ℕ → ℕ} (h : StrictMono H₁) (n : ℕ) :
    ∑ l ∈ range n, rillDrift (rillRead H₁ C) F l ≤ rillTotal := by
  let f := fun l => rillCost (H₁ l) C l
  have g : (∑ l ∈ range n, (f l - f (l+1))) = f 0 - f n := by
    have s := sum_range_sub f n
    rw [sum_sub_distrib] at s ⊢
    linarith only [s]
  have z := stride_rate_pos
  refine le_trans (b:=∑ l ∈ range n, (f l - f (l+1))) (sum_le_sum fun l _ => ?_) ?_
  · rw [rillDrift,div_le_iff₀ (by positivity),mul_comm]
    exact rill_change _ u v (h (Nat.lt_succ_self _)) _
  rw [g]
  exact (sub_le_self _ (rill_range_sum (H₁ n) n u).1).trans (rill_range_sum _ _ u).2

lemma rill_full (F : ℕ → ℕ) (u : 0 < C) (v : C < 1/2) (n : ℕ) :
    ∑ l ∈ range n, rillDrift (coveFull C) F l ≤ rillTotal := by
  have e (l m : ℕ) :
      Tendsto (fun k => rillRead (fun i => k+i) C m l) atTop (𝓝 (coveFull C m l)) :=
    (cove_to_full m l u v).comp (tendsto_add_atTop_nat l)
  have t := tendsto_finsetSum
    (f:=fun l k => rillDrift (rillRead (fun i => k+i) C) F l)
    (a:=fun l => rillDrift (coveFull C) F l)
    (range n) (fun l _ => ((e (l+1) (F l)).sub (e l (F l))).norm.div_const _)
  exact le_of_tendsto' t fun k => rill_finite F u v
    (show StrictMono (fun i : ℕ => k+i) from fun _ _ h => Nat.add_lt_add_left h k) _

/-- An arbitrary frequency may be chosen at each pair of dates.
The same frequency is used on the two ends of that pair. -/
theorem rill_variation (F : ℕ → ℕ) (u : 0 < C) (v : C < 1/2)
    {H₁ : ℕ → ℕ} (h : StrictMono H₁) :
    Summable (rillDrift (rillRead H₁ C) F) ∧ Summable (rillDrift (coveFull C) F) :=
  ⟨summable_of_sum_range_le (rill_drift_nn _ _) (rill_finite F u v h),
    summable_of_sum_range_le (rill_drift_nn _ _) (rill_full F u v)⟩

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def rillPhase (R : ℝ) (l x : ℕ) :=
  prism (covePosition (kk x) x (coveDate R x l))

variable {H₁ : ℕ → ℕ} {Y : ℕ → ℕ} {M₁ : ℕ → ℕ} {z₁ : Circle}

lemma rill_match (x : ℕ) (u : 0 < C) (v : C < 1/2) (g : High x)
    (q : ¬Bounded x) (t : Tendsto Y atTop atTop) (h : ∀ i, Y i ≤ H₁ i) :
    ∀ᶠ i in atTop, ∀ m, coveTake (H₁ i) C m x (Y i) = coveNote m x (coveDate C x (Y i)) := by
  obtain ⟨a,y⟩ := cove_lag u v g q
  filter_upwards [t.eventually (cove_single u v g q),
    ((cove_late u v g).comp t).eventually (cove_even_many x (a+kk x))] with i s r m
  have f := y (Y i)
  have := h i
  simp only [Function.comp_apply] at r
  have e : kk x + shortcutOddCount (coveDate C x (Y i)) x ≤ H₁ i := by omega
  rw [coveTake,s,ite_eq_right (lt_irrefl _),add_zero,coveSelect,ite_eq_left e]

lemma rill_source (x : ℕ) (u : 0 < C) (v : C < 1/2)
    (t : Tendsto Y atTop atTop) (h : ∀ i, Y i ≤ H₁ i)
    (a : Tendsto (fun i => rillPhase C (Y i) x ^ M₁ i) atTop (𝓝 z₁)) :
    Tendsto (fun i => rillPiece (H₁ i) C (Y i) (M₁ i) x) atTop
      (𝓝 ((keptTrit x:ℂ) * (z₁:ℂ))) := by
  by_cases g : High x
  · have f := (path_limit x).comp ((cove_late u v g).comp t)
    by_cases q : Bounded x
    · rw [bounded_discount q (high_pos g)] at f
      have j := (f.const_mul 2).const_mul ‖newTrit 0 x‖
      rw [mul_zero,mul_zero] at j
      rw [foil_zero q,Complex.ofReal_zero,zero_mul]
      refine squeeze_zero_norm (fun i => ?_) j
      rw [rillPiece,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (cove_take_bound ..) (norm_nonneg _)
    have y := (((Complex.continuous_ofReal.tendsto _).comp f).mul
      ((prism_coe_cont.tendsto _).comp a)).const_mul (newTrit 0 x:ℂ)
    rw [keptTrit,Complex.ofReal_mul,mul_comm (kept x:ℂ),mul_assoc]
    refine y.congr' ?_
    filter_upwards [rill_match x u v g q t h] with i r
    simp only [Function.comp_def,rillPiece,r,coveNote,coveTone,rillPhase,Circle.coe_pow]
  simp [rillPiece,keptTrit,newTrit_off g]

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

variable {H₁ : ℕ → ℕ} {Y : ℕ → ℕ} {M₁ : ℕ → ℕ} {z₁ : ℕ → Circle}

theorem rill_limit (u : 0 < C) (v : C < 1/2)
    (t : Tendsto Y atTop atTop) (h : ∀ i, Y i ≤ H₁ i)
    (a : ∀ x, Tendsto (fun i => rillPhase C (Y i) x ^ M₁ i) atTop (𝓝 (z₁ x))) :
    Tendsto (fun i => coveWindow (H₁ i) C (Y i) (coveTone (M₁ i))) atTop
      (𝓝 (prismValue z₁)) := by
  simp_rw [fun i => cove_eval (H₁ i) (M₁ i) (Y i) u v]
  exact tendsto_tsum_of_dominated_convergence (newTrit_first.norm.mul_left 2)
    (fun x => rill_source x u v t h (a x)) (Eventually.of_forall fun _ _ => cove_dominate ..)

/-- At every sufficiently late octave, for every cutoff at least
the octave index and for every spacing q, some one of the first
D multiples of q recovers the total signed limit within tolerance.
There is no upper bound on the spacing. -/
theorem rill_multiples (u : 0 < C) (v : C < 1/2) (e : 0 < a₁) :
    ∃ D : ℕ, 0 < D ∧ ∀ l ≥ D, ∀ K ≥ l, ∀ q : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
      dist (coveWindow K C l (coveTone (q*d))) (netLimit:ℂ) < a₁ := by
  by_contra r
  push Not at r
  choose L b K h q s using fun i : ℕ => r (i+1) (Nat.succ_pos i)
  let F : ℕ → ℕ → Circle := fun n x => rillPhase C (L n) x ^ q n
  obtain ⟨z,f,g,p⟩ := CompactSpace.tendsto_subseq F
  obtain ⟨d,a,j⟩ := prism_one_multiple z e
  have t : Tendsto (fun i => L (f i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ (f i)).trans (b (f i))) g.tendsto_atTop
  have y (x : ℕ) : Tendsto (fun i => rillPhase C (L (f i)) x ^ (q (f i)*d))
      atTop (𝓝 (z x ^ d)) := by
    simpa only [F,pow_mul,Function.comp_apply] using (tendsto_pi_nhds.mp p x).pow d
  have w := (rill_limit u v t (fun i => h (f i)) y).dist (tendsto_const_nhds (x:=(netLimit:ℂ)))
  obtain ⟨n,k,o⟩ := ((eventually_ge_atTop d).and (w.eventually (gt_mem_nhds j))).exists
  exact (s (f n) d a ((k.trans (g.le_apply (x:=n))).trans (Nat.le_succ _))).not_gt o

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

/-- Cover a long initial interval of multipliers by scaled copies
of a shorter one. Each large entry can pay for at most D indices. -/
lemma rill_pack {D : ℕ} (a : 0 < D) (b : 2*D ≤ n) (p : 0 ≤ C)
    (f : ℕ → ℝ) (u : ∀ i, 0 ≤ f i)
    (g : ∀ i : ℕ, 0 < i → ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ C ≤ f (i*d)) :
    (n:ℝ)*(C/(2*(D:ℝ)^2)) ≤ ∑ j ∈ Ioc 0 n, f j := by
  let S := Ioc 0 (n/D)
  let A := Ioc 0 D
  have t (d : ℕ) (r : d ∈ A) :
      ∑ i ∈ S, f (i*d) ≤ ∑ j ∈ Ioc 0 n, f j := by
    obtain ⟨l,h⟩ := mem_Ioc.mp r
    refine sum_le_sum_of_injOn (fun i => i*d)
      (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right l e) ?_ (fun _ _ => le_rfl) (fun _ _ _ => u _)
    intro j e
    obtain ⟨i,s,rfl⟩ := mem_image.mp e
    obtain ⟨e,b⟩ := mem_Ioc.mp s
    exact mem_Ioc.mpr ⟨Nat.mul_pos e l,(Nat.mul_le_mul b h).trans (Nat.div_mul_le_self ..)⟩
  have z : (∑ _i ∈ S, C) ≤ ∑ _d ∈ A, ∑ j ∈ Ioc 0 n, f j := by
    refine le_trans ?_ (sum_le_sum t)
    rw [sum_comm]
    refine sum_le_sum fun i e => ?_
    obtain ⟨d,l,h,y⟩ := g i (mem_Ioc.mp e).1
    exact y.trans (single_le_sum (f:=fun d => f (i*d)) (fun _ _ => u _)
      (show d ∈ A from mem_Ioc.mpr ⟨l,h⟩))
  simp only [S,A,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at z
  have j := Nat.lt_mul_div_succ n a
  have r : 2 ≤ n/D := (Nat.le_div_iff_mul_le a).mpr b
  have e : (n:ℝ) ≤ 2*(D:ℝ)*((n/D:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*D*(n/D) by nlinarith)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right e p,mul_le_mul_of_nonneg_left z
    (show (0:ℝ) ≤ 2*D by positivity)]

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

noncomputable def rillEnergy (K : ℕ) (R : ℝ) (l q n : ℕ) :=
  (∑ j ∈ Ioc 0 n, ‖coveWindow K R l (coveTone (q*j))‖^2) / n

noncomputable def rillInfiniteEnergy (R : ℝ) (l q n : ℕ) :=
  (∑ j ∈ Ioc 0 n, ‖coveFull R (q*j) l‖^2) / n

lemma rill_energy_limit (l q n : ℕ) (u : 0 < C) (v : C < 1/2) :
    Tendsto (fun K => rillEnergy K C l q n) atTop (𝓝 (rillInfiniteEnergy C l q n)) :=
  (tendsto_finsetSum (f:=fun i K => ‖coveWindow K C l (coveTone (q*i))‖^2)
    (Ioc 0 n) (fun i _ => (cove_to_full (q*i) l u v).norm.pow 2)).div_const _

/-- A simultaneous moving-depth and moving-frequency lower bound.
Every sufficiently late octave and every sufficiently long initial
progression of frequencies, with arbitrary spacing. -/
theorem rill_energy (u : 0 < C) (v : C < 1/2) (p : ¬Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 0 < D ∧ ∀ l ≥ D, ∀ n ≥ D, ∀ q : ℕ,
      (∀ K ≥ l, c ≤ rillEnergy K C l q n) ∧ c ≤ rillInfiniteEnergy C l q n := by
  have t := net_pos p
  obtain ⟨D,e,g⟩ := rill_multiples u v (half_pos t)
  refine ⟨(netLimit/2)^2/(2*(D:ℝ)^2),by positivity,2*D,by omega,fun l a n b q => ?_⟩
  have f (K : ℕ) (r : l ≤ K) : (netLimit/2)^2/(2*(D:ℝ)^2) ≤ rillEnergy K C l q n := by
    rw [rillEnergy,le_div_iff₀ (by exact_mod_cast (show 0 < n by omega)),mul_comm]
    refine rill_pack e b (sq_nonneg _) _ (fun _ => sq_nonneg _) fun i _ => ?_
    obtain ⟨d,y,z,h⟩ := g l (by omega) K r (q*i)
    refine ⟨d,y,z,pow_le_pow_left₀ (by positivity) ?_ _⟩
    rw [← Nat.mul_assoc]
    have w := norm_sub_norm_le (netLimit:ℂ) (coveWindow K C l (coveTone (q*i*d)))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos t,← dist_eq_norm,dist_comm] at w
    linarith
  exact ⟨f,ge_of_tendsto (rill_energy_limit l q n u v)
    ((eventually_ge_atTop l).mono fun K r => f K r)⟩

end CollatzConjecture.Ceiling.TritAnnularMotion

namespace CollatzConjecture.Ceiling.TritAnnularMotion
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritAnnularMoments TritScheduledMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}


variable {l : ℕ}

lemma rill_bound (K m l : ℕ) (u : 0 < C) (v : C < 1/2) :
    ‖coveWindow K C l (coveTone m)‖ ≤ ∑' x, coveCost l x :=
  (norm_sum_le ..).trans ((sum_le_sum fun _ _ => cove_abs_layer ..).trans
    (cove_abs_bound _ _ u v))

lemma rill_small (K l n q : ℕ) (u : 0 < C) (v : C < 1/2) :
    rillEnergy K C l q n ≤ (∑' x, coveCost l x)^2 := by
  by_cases e : n = 0
  · rw [rillEnergy,e,Nat.cast_zero,div_zero]
    exact sq_nonneg _
  rw [rillEnergy,div_le_iff₀ (by positivity)]
  exact (sum_le_sum (s:=Ioc 0 n) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (rill_bound K (q*i) l u v) 2).trans_eq
      (by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm])

def rillTest (R : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℕ, ∃ l ≥ D, ∃ n ≥ D, ∃ K ≥ l, ∃ q : ℕ, 0 < q ∧
    rillEnergy K R l q n < ε

theorem rill_test (u : 0 < C) (v : C < 1/2) :
    NoDivergentOrbit ↔ rillTest C := by
  constructor
  · intro p ε e D
    have t := (cove_calm p).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at t
    obtain ⟨l,h,g⟩ := ((eventually_ge_atTop D).and (t.eventually (gt_mem_nhds e))).exists
    exact ⟨l,h,l,h,l,le_rfl,1,by decide,(rill_small l l l 1 u v).trans_lt g⟩
  intro t x _
  by_contra p
  obtain ⟨c,e,D,_,g⟩ := rill_energy u v p
  obtain ⟨l,a,n,b,K,h,q,_,f⟩ := t c e D
  exact f.not_ge ((g l a n b q).1 K h)

end CollatzConjecture.Ceiling.TritAnnularMotion
