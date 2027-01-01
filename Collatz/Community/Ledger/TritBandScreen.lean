import Collatz.Community.Ledger.RayAccounting
import Collatz.Community.Ledger.ProgressionGate
import Collatz.Community.Ledger.ShortcutSparsity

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
# First crossings on a sparse 8 mod 9 list and a ternary test for escape

Combines the upper-half section and transport of IntegerTritTrace,
the discount estimate of RayAccounting, the consecutive-odd test
in ProgressionGate and the new sparsity estimate in ShortcutSparsity.
In the notation of the project h k y is 3^k times the Syracuse
probability of the residue of y at depth k. Use its actual sign in
the increase from one table to the next.

* fixed_wave. An escaping path has a descendant z and a constant
  c > 0 such that newTrit n (turn^[n] z) tends to c.
* For j >= 0 put q=3^j, R=floor(3q/2), m=floor(log_2 R/20)+1.
  Form the list of y reached in exactly 20m shortcut steps from
  some w <= R. Keep R < y < 9q/4 with y = 8 mod 9 (bandScreen).
  The list has at most 1700 * 524272^m entries by band_size.
  Keep only suffixes that stay <= R until the last step (bandRecords).
* listed_signal, record_signal. Escape forces for EVERY sufficiently large j some
  y on this list and j < n <= 1701 * 524272^m with
       h (j+1+n+1) y - h (j+1+n) y > a*y
  for one fixed a > 0. Take the wave at the first upward crossing
  of R. The preceding upper half is below q. The approach must end
  in two odd steps. The date bound uses the number of earlier
  distinct visits. No favorable distribution on the list is assumed.
* screen_test_iff, record_test_iff. Conversely an arbitrarily small one-sided upper
  bound at arbitrarily large j is equivalent to NoDivergentOrbit.
  screen_complete connects this to the two-step project reduction.

The upper bound remains open. This test permits all other cycles.
-/

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma t_upper (x : ℕ) : 2*T x ≤ 3*x+1 := by
  rcases Nat.even_or_odd x with ⟨y,rfl⟩|o
  · rw [← two_mul,T_even]
    omega
  exact (T_odd o).le

lemma turn_upper (x : ℕ) : turn x ≤ 3*x := by
  have a := t_upper x
  have b := t_upper (T x)
  by_cases q : x < 2
  · interval_cases x
    · rw [turn_zero]
    · have r : turn 1 = 2 := by rw [turn,ite_eq_left (by decide)];rfl
      omega
  rw [turn]
  split <;> omega

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma turn_iterate_upper (x t : ℕ) : turn^[t] x ≤ 3^t*x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (turn_upper _))

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem transported_lower (x n : ℕ) :
    discount x n*onHalf 0 x ≤ onHalf n (turn^[n] x) := by
  have f := push_half 0 n (turn^[n] x)
  rw [zero_add] at f
  rw [f]
  have z : x < 4^n*(turn^[n] x+1) := by
    rw [mul_add,mul_one]
    have := turn_iterate_lower x n
    have := pow_pos (by decide : 0 < (4:ℕ)) n
    omega
  exact push_single (fun _ => (discount_pos ..).le) (on_half_nonneg _) z

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A positive source on any escaping component

One of two possible odd inputs above an admissible residue is
again prime to three. No quantitative lower bound on h is needed.
-/

lemma trit_zeroth (y : ℕ) : h 0 y = 1 := by
  have t := h_sum 0
  simp at t
  rw [← h_reduce]
  rw [pow_zero,show y%1=0 by omega]
  exact t

lemma unit_trit (u : ¬3 ∣ y) (k : ℕ) : 0 < h k y := by
  induction k generalizing y with
  | zero => rw [trit_zeroth];norm_num
  | succ k ih =>
    have v (z : ℕ) (g : z%3=2) : 0 < h (k+1) z := by
      obtain ⟨eq,_⟩ := input_relation g
      by_cases a : 3 ∣ inputAt z
      · have d : ¬3 ∣ 4*inputAt z+1 := by omega
        have b := h_step k _ (4*z) (by omega : 2*(4*z) = 3*(4*inputAt z+1)+1)
        have c : 0 < h (k+1) (4*z) := by
          linarith [ih d,h_nonneg (k+1) (2*(4*z))]
        rw [show 4*z=2*(2*z) by omega] at c
        linarith [h_two k z,h_two k (2*z)]
      linarith [ih a,h_step k _ z eq,h_nonneg (k+1) (2*z)]
    by_cases g : y%3=2
    · exact v y g
    linarith [v (2*y) (by omega),h_two k y]

lemma shortcut_unit (v : ¬3 ∣ x) : ¬3 ∣ T x := by
  rcases Nat.even_or_odd x with ⟨a,q⟩|o
  · rw [q,← two_mul,T_even]
    omega
  have := T_odd o
  omega

lemma escape_source (p : ¬Bounded a) :
    ∃ x, reachesTarget x a ∧ ¬Bounded x ∧ 0 < onHalf 0 x := by
  obtain ⟨x,l,g,r⟩ := some_unit (escaping_pos p)
  have f : ∃ y, reachesTarget y a ∧ ¬3 ∣ y ∧ High y := by
    by_cases b : High x
    · exact ⟨x,r,g,b⟩
    obtain ⟨i,u⟩ := r
    obtain ⟨j,f⟩ := clock_reach shortcut_clock x 1
    exact ⟨T x,⟨j+i,by rw [Function.iterate_add_apply,u];exact f⟩,shortcut_unit g,below_next l b⟩
  obtain ⟨y,e,w,h⟩ := f
  refine ⟨y,e,escaping_later p e,?_⟩
  rw [onHalf,ite_eq_left h,shiftedH]
  exact div_pos (unit_trit w _) (by exact_mod_cast high_pos h)

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A fixed extra precision vanishes at large arguments
-/

theorem half_fade (j : ℕ) : Tendsto (onHalf j) atTop (𝓝 0) := by
  have t : Tendsto (Nat.log 3) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (3^k)] with y h
    simpa [Nat.log_pow (by decide : 1 < 3)] using Nat.log_mono_right (b:=3) h
  have f := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).comp t).const_mul ((2:ℝ)^(1+j))
  rw [mul_zero] at f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds f (on_half_nonneg j) ?_
  intro y
  change _ ≤ (2:ℝ)^(1+j) * (2/3)^Nat.log 3 y
  rw [onHalf]
  split
  next b =>
    have q := high_pos b
    have r : (3:ℝ)^Nat.log 3 y ≤ y := by exact_mod_cast Nat.pow_log_le_self 3 q.ne'
    change h (kk y+j) y / (y:ℝ) ≤ _
    rw [div_pow,← mul_div_assoc,← pow_add,show 1+j+Nat.log 3 y = kk y+j by unfold kk;omega]
    exact div_le_div₀ (by positivity) (RayAccounting.peak _ _) (by positivity) r
  positivity

theorem turn_to_top (p : ¬Bounded x) : Tendsto (fun n => turn^[n] x) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact (clock_injective return_clock p).tendsto_cofinite

lemma kept_pos (p : ¬Bounded x) : 0 < kept x := by
  obtain ⟨_,l,g⟩ := discount_floor
  exact l.trans_le (ge_of_tendsto' (to_kept x) fun n => g x n
    (fun c => escaping_later p (clock_reach return_clock x n) c.bounded))

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Each column is a signed sum of the initial table

Index first by the original source. On an escaping target the
summand has at most one nonzero visit, regardless of the horizon.
-/

noncomputable def tritPiece (j y x : ℕ) :=
  pieceTo (turn^[j]) (fun x => discount x j) (newTrit 0) y x

noncomputable def column (n y x : ℕ) := ∑ j ∈ range n, tritPiece j y x

lemma piece_bound (n x y : ℕ) : ‖tritPiece n y x‖ ≤ ‖newTrit 0 x‖ := by
  rw [tritPiece,pieceTo]
  split
  · rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos x n)]
    exact mul_le_of_le_one_left (norm_nonneg _) (discount_le x n)
  rw [norm_zero]
  exact norm_nonneg _

lemma piece_all (n y : ℕ) : newTrit n y = ∑' x, tritPiece n y x := by
  have t := push_difference 0 n y
  rw [zero_add] at t
  rw [t,tsum_eq_sum (s:=range (4^n*(y+1))) fun x e =>
    show tritPiece n y x = 0 from ite_eq_right (fun b => e (mem_range.mpr (turn_parent b)))]
  rfl

theorem column_all (n y : ℕ) : onHalf n y - onHalf 0 y = ∑' x, column n y x := by
  have s (j : ℕ) (_ : j ∈ range n) : Summable (fun x => tritPiece j y x) :=
    Summable.of_norm_bounded newTrit_first.norm fun x => piece_bound j x y
  unfold column
  rw [Summable.tsum_finsetSum s]
  simp_rw [← piece_all,newTrit]
  exact (sum_range_sub (fun k => onHalf k y) n).symm

lemma unique_hit (p : ¬Bounded y) (a : turn^[j] x = y) (b : turn^[i] x = y) : i=j := by
  have v : ¬Bounded x := mt (ancestor_bounded (clock_reach return_clock x j)).mp (a ▸ p)
  exact clock_injective return_clock v (b.trans a.symm)

lemma column_hit (p : ¬Bounded y) (l : j < n) (e : turn^[j] x = y) :
    column n y x = discount x j * newTrit 0 x := by
  rw [column,sum_eq_single_of_mem j (mem_range.mpr l),tritPiece,pieceTo,ite_eq_left e]
  intro i _ h
  exact ite_eq_right (fun b => h (unique_hit p e b))

lemma column_miss (q : ∀ i < n, turn^[i] x ≠ y) : column n y x = 0 := by
  exact sum_eq_zero fun i m => ite_eq_right (q i (mem_range.mp m))

lemma column_bound (p : ¬Bounded y) (n x : ℕ) : ‖column n y x‖ ≤ ‖newTrit 0 x‖ := by
  by_cases q : ∀ i < n, turn^[i] x ≠ y
  · rw [column_miss q,norm_zero]
    exact norm_nonneg _
  push Not at q
  obtain ⟨j,l,e⟩ := q
  rw [column_hit p l e,norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos x j)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le x j)

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lead over one escaping reference path

If the source sits k returns ahead once the two paths coincide,
the relative timing k is unique. The column at offset d receives
a contribution precisely for k > d in the large precision limit.
-/

def Leads (a x k : ℕ) := ∃ i : ℕ, turn^[i] x = turn^[i+k] a

def InFront (a d x : ℕ) := ∃ k > d, Leads a x k

noncomputable def leadMass (a d x : ℕ) :=
  if InFront a d x then kept x * newTrit 0 x else 0

noncomputable def leadTotal (a d : ℕ) := ∑' x, leadMass a d x

variable {d k : ℕ}

lemma same_lead (e : turn^[i] x = turn^[i+k] a) (l : i ≤ j) :
    turn^[j] x = turn^[j+k] a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm i,add_assoc,Function.iterate_add_apply,Function.iterate_add_apply turn m (i+k),e]

lemma lead_unique (p : ¬Bounded a) (b : Leads a x k) (c : Leads a x d) : k=d := by
  obtain ⟨i,u⟩ := b
  obtain ⟨j,v⟩ := c
  have t := clock_injective return_clock p
    ((same_lead (j:=i+j) u (by omega)).symm.trans (same_lead v (by omega)))
  exact Nat.add_left_cancel t

lemma lead_bound (a d x : ℕ) : ‖leadMass a d x‖ ≤ ‖newTrit 0 x‖ := by
  unfold leadMass
  split
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (kept_range x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (kept_range x).2
  rw [norm_zero]
  exact norm_nonneg _

lemma to_front (p : ¬Bounded a) (d x : ℕ) :
    Tendsto (fun n => column n (turn^[n+d] a) x) atTop (𝓝 (leadMass a d x)) := by
  unfold leadMass
  split
  next b =>
    obtain ⟨k,l,j,e⟩ := b
    refine (((to_kept x).comp (tendsto_sub_atTop_nat (k-d))).mul_const (newTrit 0 x)).congr' ?_
    filter_upwards [eventually_ge_atTop (j+k)] with n r
    have q := same_lead (j:=n-(k-d)) e (by omega)
    rw [show n-(k-d)+k=n+d by omega] at q
    exact (column_hit (escaping_later p (clock_reach return_clock a (n+d))) (by omega : n-(k-d)<n) q).symm
  next b =>
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    refine (column_miss fun j l e => b ⟨n+d-j,by omega,j,?_⟩).symm
    rwa [show j+(n+d-j)=n+d by omega]

lemma lead_fade (p : ¬Bounded a) (x : ℕ) : Tendsto (fun d => leadMass a d x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases b : ∃ k, Leads a x k
  · obtain ⟨k,e⟩ := b
    filter_upwards [eventually_ge_atTop k] with d l
    refine (ite_eq_right ?_).symm
    rintro ⟨j,g,c⟩
    exact g.not_ge ((lead_unique p c e).trans_le l)
  exact Eventually.of_forall fun d => (ite_eq_right fun ⟨k,_,v⟩ => b ⟨k,v⟩).symm

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A fixed positive offset must travel with any escaping component

The same orbit and the same offset work for all sufficiently large
extra precisions. Neither the base point nor the offset can be
chosen afresh at each precision in this conclusion.
-/

theorem half_profile (p : ¬Bounded a) (d : ℕ) :
    Tendsto (fun n => onHalf n (turn^[n+d] a)) atTop (𝓝 (leadTotal a d)) := by
  have t : Tendsto (fun n => onHalf n (turn^[n+d] a) - onHalf 0 (turn^[n+d] a))
      atTop (𝓝 (leadTotal a d)) := by
    simp_rw [column_all]
    apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
    · exact to_front p d
    exact Eventually.of_forall fun n => column_bound
      (escaping_later p (clock_reach return_clock _ _)) n
  have v := (half_fade 0).comp ((turn_to_top p).comp (tendsto_add_atTop_nat d))
  simpa only [Function.comp_def,sub_add_cancel,add_zero] using t.add v

theorem profile_fade (p : ¬Bounded a) :
    Tendsto (leadTotal a) atTop (𝓝 0) := by
  rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
  unfold leadTotal
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · exact lead_fade p
  exact Eventually.of_forall (lead_bound a)

theorem profile_pos (p : ¬Bounded a) (u : 0 < onHalf 0 a) :
    0 < leadTotal a 0 :=
  lt_of_lt_of_le (mul_pos (kept_pos p) u)
    (le_of_tendsto_of_tendsto' ((to_kept a).mul_const (onHalf 0 a))
      (half_profile p 0) (transported_lower a))

lemma profile_drop (p : ¬Bounded a) (u : 0 < onHalf 0 a) :
    ∃ d : ℕ, leadTotal a (d+1) < leadTotal a d := by
  by_contra! h
  have g : Monotone (leadTotal a) := monotone_nat_of_le_succ h
  exact (profile_pos p u).not_ge (ge_of_tendsto' (profile_fade p) fun _ => g (Nat.zero_le _))

theorem difference_profile (p : ¬Bounded a) (d : ℕ) :
    Tendsto (fun n => newTrit n (turn^[n+(d+1)] a))
      atTop (𝓝 (leadTotal a d - leadTotal a (d+1))) := by
  have t := ((half_profile p d).comp (tendsto_add_atTop_nat 1)).sub (half_profile p (d+1))
  refine t.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_def,newTrit]
  rw [show n+1+d=n+(d+1) by omega]

theorem fixed_wave (p : ¬Bounded x) :
    ∃ y, reachesTarget y x ∧ ¬Bounded y ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => newTrit n (turn^[n] y)) atTop (𝓝 c) := by
  obtain ⟨a,⟨j,r⟩,b,u⟩ := escape_source p
  obtain ⟨d,l⟩ := profile_drop b u
  obtain ⟨i,s⟩ := clock_reach return_clock a (d+1)
  refine ⟨turn^[d+1] a,⟨i+j,by rw [Function.iterate_add_apply,r,s]⟩,
    escaping_later b ⟨i,s⟩,_,sub_pos.mpr l,?_⟩
  simpa only [Function.iterate_add_apply] using difference_profile b d

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A common summable majorant for all the differences

The argument permits arbitrary finite sets of tested entries.
-/

noncomputable def unspent (n x : ℕ) := discount x n * ‖newTrit 0 x‖

lemma unspent_nonneg (n x : ℕ) : 0 ≤ unspent n x :=
  mul_nonneg (discount_pos x n).le (norm_nonneg _)

lemma unspent_bound (n x : ℕ) : ‖unspent n x‖ ≤ ‖newTrit 0 x‖ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (unspent_nonneg ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le x n)

lemma unspent_sum (n : ℕ) : Summable (unspent n) :=
  Summable.of_norm_bounded newTrit_first.norm (unspent_bound n)

lemma spend (q : NoDivergentOrbit) (x : ℕ) :
    Tendsto (fun n => unspent n x) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos x with rfl|u
  · have v : ¬High 0 := fun b => (high_pos b).false
    simp [unspent,newTrit_off v]
  simpa only [unspent,zero_mul] using (discount_zero u (finite_of_stays (q x u))).mul_const ‖newTrit 0 x‖

theorem unspent_vanish (q : NoDivergentOrbit) :
    Tendsto (fun n => ∑' x, unspent n x) atTop (𝓝 0) := by
  have t : Tendsto (fun n => ∑' x, unspent n x) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) :=
    tendsto_tsum_of_dominated_convergence newTrit_first.norm (spend q)
      (Eventually.of_forall unspent_bound)
  simpa only [tsum_zero] using t

lemma one_delivery (n x : ℕ) (S : Finset ℕ) :
    ∑ y ∈ S, ‖tritPiece n y x‖ ≤ unspent n x := by
  by_cases a : turn^[n] x ∈ S
  · rw [sum_eq_single_of_mem _ a,tritPiece,pieceTo,ite_eq_left rfl,norm_mul,Real.norm_eq_abs,
      abs_of_pos (discount_pos x n)]
    · exact le_rfl
    intro y _ h
    rw [tritPiece,pieceTo,ite_eq_right h.symm,norm_zero]
  rw [sum_eq_zero]
  · exact unspent_nonneg _ _
  intro y m
  rw [tritPiece,pieceTo,ite_eq_right (show turn^[n] x ≠ y from fun b => a (b ▸ m)),norm_zero]

lemma trit_finite_bound (n : ℕ) (S : Finset ℕ) :
    ∑ y ∈ S, ‖newTrit n y‖ ≤ ∑' x, unspent n x := by
  have g (y : ℕ) : Summable (fun x => tritPiece n y x) :=
    Summable.of_norm_bounded newTrit_first.norm fun x => piece_bound n x y
  calc
    _ ≤ ∑ y ∈ S, ∑' x, ‖tritPiece n y x‖ := by
      exact sum_le_sum fun y _ => (congrArg norm (piece_all n y)).trans_le
        (norm_tsum_le_tsum_norm (g y).norm)
    _ = ∑' x, ∑ y ∈ S, ‖tritPiece n y x‖ := (Summable.tsum_finsetSum (fun y _ => (g y).norm)).symm
    _ ≤ _ := Summable.tsum_le_tsum (fun x => one_delivery n x S)
      (Summable.of_norm_bounded (unspent_sum n) fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
        exact one_delivery n x S) (unspent_sum n)

theorem one_trit_bound (n y : ℕ) : |newTrit n y| ≤ ∑' x, unspent n x := by
  simpa using trit_finite_bound n {y}

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A second reading of the same discount

The position in a ternary interval is multiplied by three at
each return, divided by two for each shortcut step and divided by
the accumulated discount. There is no rounding in this law.
-/

noncomputable def position (x : ℕ) := (x:ℝ) / 3^kk x

lemma position_lt (x : ℕ) : position x < 1 := by
  rw [position,div_lt_one (by positivity)]
  exact_mod_cast level_top x

lemma position_positive (l : 0 < x) : 0 < position x := by unfold position;positivity

lemma position_ge (v : High x) : 1/2 ≤ position x := by
  rw [position,le_div_iff₀ (by positivity)]
  have t : (3:ℝ)^(kk x) ≤ 2*x := by exact_mod_cast (show 3^kk x ≤ 2*x from v)
  linarith

lemma factor_position (x : ℕ) :
    2 * factor x * position (T x) =
      (if High (T x) then 3 else 1) * position x := by
  rcases Nat.eq_zero_or_pos x with rfl|l
  · have g : T 0=0 := rfl
    simp [g,position]
  have s (y : ℕ) (u : 0 < y) : (3:ℝ)^kk (2*y) =
      (if High y then 3 else 1) * (3:ℝ)^kk y := by
    by_cases q : High y
    · rw [ite_eq_left q,upper_step q,pow_succ']
    rw [ite_eq_right q,lower_step u q,one_mul]
  have r := s (T x) (t_pos l)
  have f : (if High (T x) then (3:ℝ) else 1) = (3:ℝ)^kk (2*T x) / 3^kk (T x) :=
    (eq_div_iff (by positivity)).mpr r.symm
  rw [f,position,position]
  rcases Nat.even_or_odd x with ⟨y,e⟩|o
  · rw [e,← two_mul,T_even,even_factor]
    push_cast
    field_simp
  have t : (2:ℝ)*T x=3*x+1 := by exact_mod_cast T_odd o
  have b : kk (2*T x) = kk x+1 := congrArg (· + 1) (input_scale (T_odd o))
  rw [b,pow_succ,factor,ite_eq_left o]
  field_simp
  nlinarith

theorem turn_position (x : ℕ) :
    (2:ℝ)^stride x * turnFactor x * position (turn x) = 3*position x := by
  rcases Nat.eq_zero_or_pos x with rfl|l
  · simp [turn_zero,position]
  have e := factor_position x
  by_cases a : High (T x)
  · simpa only [a,ite_true,turn,stride,turnFactor,pow_one] using e
  have g := factor_position (T x)
  rw [ite_eq_left (below_next (t_pos l) a)] at g
  rw [ite_eq_right a] at e
  simp only [stride,turnFactor,turn,a,ite_false]
  linear_combination 2*factor x * g + 3*e

theorem phase_identity (x n : ℕ) :
    (2:ℝ)^duration x n * discount x n * position (turn^[n] x) = 3^n*position x := by
  induction n generalizing x with
  | zero => simp [duration,discount]
  | succ n ih =>
    rw [Function.iterate_succ_apply,duration,discount,pow_add,pow_succ]
    linear_combination ((2:ℝ)^stride x * turnFactor x) * ih (turn x) + (3:ℝ)^n * turn_position x

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma late_high (l : 0 < x) (t : 0 < n) : High (turn^[n] x) := by
  cases n with
  | zero => omega
  | succ n => rw [Function.iterate_succ_apply'];exact turn_high (turn_iterate_pos l _)

theorem duration_upper (p : ¬Bounded x) (t : 0 < n) :
    (2:ℝ)^duration x n ≤ (2/kept x)*3^n := by
  have v := position_ge (late_high (escaping_pos p) t)
  have f : kept x ≤ discount x n := ciInf_le (discount_below x) n
  have k := kept_pos p
  have s := mul_le_mul f v (by norm_num) (discount_pos x n).le
  have w := mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2^duration x n by positivity)
  rw [← mul_assoc,← mul_assoc,phase_identity] at w
  rw [div_mul_eq_mul_div,le_div_iff₀ k]
  nlinarith [mul_le_mul_of_nonneg_left (position_lt x).le (show (0:ℝ) ≤ 3^n by positivity)]

lemma shortcut_speed (x n : ℕ) :
    (T^[n] x:ℝ)+1 ≤ (3/2)^n*((x:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    have v : (2:ℝ)*T (T^[n] x) ≤ 3*T^[n] x+1 := by exact_mod_cast t_upper (T^[n] x)
    linarith

theorem turn_speed (p : ¬Bounded x) (t : 0 < n) :
    ((turn^[n] x:ℝ)+1)^5 ≤ ((2/kept x)^3*((x:ℝ)+1)^5)*27^n := by
  let m := duration x n
  have v := kept_pos p
  have h : (0:ℝ) < 2/kept x := by positivity
  have f : ((3:ℝ)/2)^5 ≤ 2^3 := by norm_num
  have b : (((3:ℝ)/2)^m)^5 ≤ ((2/kept x)*3^n)^3 := by
    calc
      _ = (((3:ℝ)/2)^5)^m := by rw [← pow_mul,← pow_mul,mul_comm m]
      _ ≤ ((2:ℝ)^3)^m := pow_le_pow_left₀ (by norm_num) f _
      _ = ((2:ℝ)^m)^3 := by rw [← pow_mul,← pow_mul,mul_comm m]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (duration_upper p t) _
  have g : ((turn^[n] x:ℝ)+1) ≤ (3/2)^m*((x:ℝ)+1) := by
    rw [← steps_at_return]
    exact shortcut_speed x m
  have z := pow_le_pow_left₀ (by positivity) g 5
  rw [mul_pow] at z
  apply z.trans
  rw [mul_pow,← pow_mul (3:ℝ) n 3,mul_comm n, pow_mul,show (3:ℝ)^3=27 by norm_num] at b
  rw [mul_right_comm _ _ ((27:ℝ)^n)]
  exact mul_le_mul_of_nonneg_right b (by positivity)

theorem turn_window (p : ¬Bounded x) :
    ∀ᶠ n in atTop, turn^[n] x < 2^n := by
  let C := (2/kept x)^3*((x:ℝ)+1)^5
  have r := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 27/32) (by norm_num)).const_mul C
  rw [mul_zero] at r
  filter_upwards [r.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop 0] with n g l
  change C * ((27:ℝ)/32)^n < 1 at g
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)] at g
  have b : ((turn^[n] x:ℝ)+1)^5 < ((2:ℝ)^n)^5 := by
    rw [← pow_mul,mul_comm n,pow_mul,show (2:ℝ)^5=32 by norm_num]
    exact (turn_speed p l).trans_lt g
  by_contra! h
  have u : (2:ℝ)^n ≤ (turn^[n] x:ℝ) := by exact_mod_cast h
  exact b.not_ge (pow_le_pow_left₀ (by positivity) (by linarith) _)

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma read_entry (b : High y) (n : ℕ) :
    newTrit n y = (h (kk y+n+1) y - h (kk y+n) y) / (y:ℝ) := by
  rw [newTrit,onHalf,onHalf,ite_eq_left b,ite_eq_left b,shiftedH,
    shiftedH,← Nat.add_assoc,sub_div]

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

/-!
## A first upward crossing of a ternary interval is forced onto 8 modulo 9

Use the upper halves of the intervals, as in the trace recursion.
One step from a previous upper half cannot reach the next one.
-/

def bandCandidate (j y : ℕ) :=
  y%9 = 8 ∧ 3^(j+1) ≤ 2*y ∧ 4*y < 9*3^j

theorem bandCandidate.level (p : bandCandidate j y) : kk y = j+1 := by
  obtain ⟨_,l,h⟩ := p
  rw [pow_succ'] at l
  have v := Nat.le_log_of_pow_le (by decide : 1 < 3)
    (show 3^j ≤ y by omega)
  have f : 0 < 3^j := by positivity
  have b := Nat.log_lt_of_lt_pow (by omega : y ≠ 0)
    (show y < 3^(j+1) by rw [pow_succ'];omega)
  unfold kk
  omega

lemma earlier_band (a : High x) (q : 2*x < 3^(j+1)) : x < 3^j := by
  have v : kk x ≤ j := by
    by_contra! h
    exact q.not_ge ((Nat.pow_le_pow_right (by decide) h).trans a)
  exact (level_top x).trans_le (Nat.pow_le_pow_right (by decide) v)

lemma cross_band (a : High x) (q : 2*x < 3^(j+1))
    (v : 3^(j+1) ≤ 2*turn x) : bandCandidate j (turn x) := by
  have l := earlier_band a q
  have s := t_upper x
  have t := t_upper (T x)
  refine ⟨?_,v,?_⟩
  · rw [pow_succ',turn] at v
    unfold turn
    split <;> rename_i b
    · rw [ite_eq_left b] at v
      omega
    rw [ite_eq_right b] at v
    by_contra g
    have := gate_pair g
    omega
  unfold turn
  split <;> omega

def bandScale (j : ℕ) := Nat.log 2 (3^(j+1)/2)/20+1
def bandBudget (j : ℕ) := 1701*524272^(bandScale j)

lemma band_count (p : ¬Bounded x)
    (u : ∀ i < n, 2*turn^[i] x < 3^(j+1)) : n ≤ bandBudget j := by
  have v : 3^(j+1)/2 < 2^(20*bandScale j) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^(j+1)/2)).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold bandScale;omega))
  rw [bandBudget]
  refine le_trans ?_ (ShortcutSparsity.orbit_twentieth x (bandScale j))
  rw [← card_range n]
  refine card_le_card_of_injOn (fun i => turn^[i] x) ?_ (clock_injective return_clock p).injOn
  intro i m
  have h := u i (mem_range.mp m)
  exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only;omega),duration x i,steps_at_return x i⟩

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

/-!
## The first upward crossing exists on every escaping path

Every earlier turn is a distinct shortcut state. This gives
a sublinear upper bound for the number of extra trits.
-/

noncomputable def bandDate (x j : ℕ) :=
  if v : ∃ n : ℕ, 3^(j+1) ≤ 2*turn^[n] x then Nat.find v else 0

lemma band_exists (p : ¬Bounded x) (j : ℕ) :
    ∃ n : ℕ, 3^(j+1) ≤ 2*turn^[n] x := by
  obtain ⟨n,u⟩ := ((turn_to_top p).eventually (eventually_ge_atTop (3^(j+1)))).exists
  exact ⟨n,u.trans (by omega)⟩

lemma band_reached (p : ¬Bounded x) (j : ℕ) :
    3^(j+1) ≤ 2*turn^[bandDate x j] x := by
  rw [bandDate,dite_eq_left (band_exists p j)]
  exact Nat.find_spec (band_exists p j)

lemma band_earlier (p : ¬Bounded x) (v : i < bandDate x j) :
    2*turn^[i] x < 3^(j+1) := by
  rw [bandDate,dite_eq_left (band_exists p j)] at v
  exact not_le.mp (Nat.find_min (band_exists p j) v)

lemma band_upper (p : ¬Bounded x) (j : ℕ) : bandDate x j ≤ bandBudget j :=
  band_count p fun _ => band_earlier p

theorem band_late (p : ¬Bounded x) : Tendsto (bandDate x) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_ge_atTop (2*(3^M*x)+1)] with j h
  by_contra! e
  have t := (turn_iterate_upper x (bandDate x j)).trans
    (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) e.le))
  have g : j+1 < 3^(j+1) := (Nat.lt_two_pow_self (n:=j+1)).trans_le
    (Nat.pow_le_pow_left (by decide) _)
  have := band_reached p j
  omega

theorem band_location (p : ¬Bounded x) :
    ∀ᶠ j in atTop, j < bandDate x j ∧ bandCandidate j (turn^[bandDate x j] x) := by
  filter_upwards [(band_late p).eventually (eventually_ge_atTop 2),
    (band_late p).eventually (turn_window p)] with j e h
  have v := band_reached p j
  constructor
  · by_contra! f
    have g : 2^bandDate x j ≤ 3^j :=
      (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) f)
    rw [pow_succ'] at v
    omega
  obtain ⟨i,q⟩ := Nat.exists_eq_succ_of_ne_zero (show bandDate x j ≠ 0 by omega)
  rw [q,Function.iterate_succ_apply'] at v ⊢
  exact cross_band (late_high (escaping_pos p) (by omega : 0 < i))
    (band_earlier p (by omega : i < bandDate x j)) v

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

/-!
## A boundedness test using only table differences at 8 mod 9

For each j use q = 3^j, 3q/2 <= y < 9q/4, y = 8 mod 9.
The extra depth is at most 1701 * 524272^bandScale(j).
The ratio of this last bound to q^(19/20) tends to zero.
-/

noncomputable def bandJump (j n y : ℕ) : ℝ :=
  h (j+1+n+1) y - h (j+1+n) y

lemma band_read (a : bandCandidate j y) (n : ℕ) :
    newTrit n y = bandJump j n y/(y:ℝ) := by
  have v : High y := by unfold High; rw [a.level]; exact a.2.1
  rw [read_entry v,a.level,bandJump]

theorem band_signal (p : ¬Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∃ n y,
      j < n ∧ n ≤ bandBudget j ∧ bandCandidate j y ∧
        c*(y:ℝ) < bandJump j n y := by
  obtain ⟨z,_,v,c,l,w⟩ := fixed_wave p
  refine ⟨c/2,half_pos l,?_⟩
  filter_upwards [band_location v, (w.comp (band_late v)).eventually
    (lt_mem_nhds (half_lt_self l))] with j b h
  refine ⟨_,_,b.1,band_upper v j,b.2,?_⟩
  have d := turn_iterate_pos (escaping_pos v) (bandDate z j)
  simp only [Function.comp_apply,band_read b.2,
    lt_div_iff₀ (show (0:ℝ) < turn^[bandDate z j] z by exact_mod_cast d)] at h
  exact h

def BandTest :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∀ n y : ℕ,
    j < n → n ≤ bandBudget j → bandCandidate j y →
      bandJump j n y ≤ ε*(y:ℝ)

theorem band_test_iff : BandTest ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    obtain ⟨c,l,t⟩ := band_signal v
    obtain ⟨j,g,n,y,a,b,d,r⟩ := ((test c l).and_eventually t).exists
    exact r.not_ge (g n y a b d)
  intro q ε e
  obtain ⟨K,t⟩ := eventually_atTop.mp ((unspent_vanish q).eventually (gt_mem_nhds e))
  refine (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop K] with j u
  intro n y a _ d
  have l : 0 < y := by
    have := d.2.1
    have p : 0 < 3^(j+1) := by positivity
    omega
  have s := (le_abs_self (newTrit n y)).trans ((one_trit_bound n y).trans
    (t n (u.trans a.le)).le)
  rwa [band_read d,div_le_iff₀ (by exact_mod_cast l)] at s

theorem band_gate :
    NoNontrivialCycle ∧ BandTest ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  rw [band_test_iff]
  exact ⟨fun h => collatz_of_open_steps h.1 h.2,open_steps_of_collatz⟩

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

/-!
## A finite filter made from the last 20m shortcut steps

Use all inputs below the crossing height as possible initial states
of the suffix. This avoids computing any long trajectory or deciding
whether an input started at a least representative.
-/

def bandFloor (j : ℕ) := 3^(j+1)/2

def bandSites (j : ℕ) :=
  ((range (bandFloor j+1)).filter (fun x =>
    bandFloor j < T^[20*bandScale j] x)).image (T^[20*bandScale j])

lemma band_fits (j : ℕ) : bandFloor j < 2^(20*bandScale j) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (bandFloor j)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold bandScale bandFloor;omega))

lemma band_floor (j : ℕ) : 1 ≤ bandFloor j := by
  have v := Nat.pow_le_pow_right (n:=3) (by decide) (show 1 ≤ j+1 by omega)
  rw [pow_one] at v
  unfold bandFloor
  omega

lemma band_from (j : ℕ) : 2^(20*(bandScale j-1)) ≤ bandFloor j := by
  refine le_trans ?_ (Nat.pow_log_le_self 2 (show bandFloor j ≠ 0 by have := band_floor j;omega))
  exact Nat.pow_le_pow_right (by decide) (by unfold bandFloor bandScale;omega)

theorem band_sites_small (j : ℕ) :
    (bandSites j).card ≤ 1700*524272^(bandScale j) := by
  unfold bandSites
  refine card_image_le.trans (ShortcutSparsity.rare_twenty ?_ ?_)
  · intro x l
    exact mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp l).1)).trans_lt (band_fits j))
  intro x l
  obtain ⟨m,h⟩ := mem_filter.mp l
  have u := (Nat.le_of_lt_succ (mem_range.mp m)).trans_lt (band_fits j)
  have f : bandScale j = (bandScale j-1)+1 := by unfold bandScale;omega
  by_contra! p
  have s := band_from j
  rw [f] at u p h
  exact h.not_ge ((ShortcutSparsity.drops_twenty u p).le.trans s)

lemma band_scale_grows : Tendsto bandScale atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2*2^(20*m))] with j v
  have t : j+1 < 3^(j+1) := (Nat.lt_two_pow_self (n:=j+1)).trans_le
    (Nat.pow_le_pow_left (by decide) _)
  have w := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(20*m) ≤ 3^(j+1)/2 by omega)
  unfold bandScale
  omega

lemma suffix_length (a : (x+1)*2^20 ≤ 2^(8*bandScale j))
    (v : bandFloor j < T^[t] x) : 20*bandScale j ≤ t := by
  let m := bandScale j
  by_contra! l
  have f : ((T^[t] x:ℝ)+1) ≤ 2^(12*m)*((x:ℝ)+1) := by
    refine (shortcut_speed x t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      ((3:ℝ)/2)^t ≤ ((3:ℝ)/2)^(20*m) := pow_le_pow_right₀ (by norm_num) l.le
      _ ≤ _ := by
        rw [pow_mul,pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have g : T^[t] x+1 ≤ 2^(12*m)*(x+1) := by exact_mod_cast f
  have r : 2^(12*m)*(x+1)*2^20 ≤ bandFloor j * 2^20 := by
    rw [mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ a) ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ (band_from j))
    rw [← pow_add,← pow_add,show 12*m+8*bandScale j = 20*(bandScale j-1)+20 by
      unfold m bandScale;omega]
  have z := Nat.le_of_mul_le_mul_right r (by positivity)
  omega

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

lemma turns_below (v : ∀ i < n, turn^[i] x < 3^j) (l : t < duration x n) :
    2*T^[t] x < 3^(j+1) := by
  induction n generalizing x t with
  | zero => simp [duration] at l
  | succ n ih =>
    have u := v 0 (Nat.zero_lt_succ n)
    rw [Function.iterate_zero_apply] at u
    rw [duration] at l
    by_cases h : t < stride x
    · have a : t = 0 ∨ t = 1 := by unfold stride at h; split at h <;> omega
      rw [pow_succ']
      rcases a with rfl|rfl
      · rw [Function.iterate_zero_apply];omega
      rw [Function.iterate_one]
      have := t_upper x
      omega
    have d : T^[stride x] x = turn x := by
      unfold stride turn
      split <;> rfl
    have f (i : ℕ) (g : i < n) : turn^[i] (turn x) < 3^j := by
      rw [← Function.iterate_succ_apply]
      exact v _ (by omega)
    have w := ih f (show t - stride x < duration (turn x) n by omega)
    rwa [← d,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : stride x ≤ t)] at w

lemma band_predecessors (p : ¬Bounded x) (q : x < 3^j)
    (l : t < duration x (bandDate x j)) :
    T^[t] x ≤ bandFloor j := by
  have v (i : ℕ) (e : i < bandDate x j) : turn^[i] x < 3^j := by
    rcases Nat.eq_zero_or_pos i with rfl|b
    · exact q
    exact earlier_band (late_high (escaping_pos p) b) (band_earlier p e)
  have := turns_below v l
  unfold bandFloor
  omega

lemma suffix_start (x : ℕ) :
    ∀ᶠ j in atTop, x < 3^j ∧ (x+1)*2^20 ≤ 2^(8*bandScale j) := by
  have g : Tendsto (fun j : ℕ => 3^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [g.eventually (eventually_gt_atTop x),
    band_scale_grows.eventually (eventually_ge_atTop ((x+1)*2^20))] with j h u
  exact ⟨h, u.trans ((Nat.lt_two_pow_self (n:=bandScale j)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem band_listed (p : ¬Bounded x) :
    ∀ᶠ j in atTop, turn^[bandDate x j] x ∈ bandSites j := by
  filter_upwards [suffix_start x] with j a
  let t := duration x (bandDate x j)
  let l := 20*bandScale j
  have v : bandFloor j < T^[t] x := by
    unfold t
    rw [steps_at_return,bandFloor]
    have := band_reached p j
    have e : Odd (3^(j+1)) := Odd.pow (by decide : Odd (3:ℕ))
    rw [Nat.odd_iff] at e
    omega
  have f : l ≤ t := suffix_length a.2 v
  have b : t-l < t := by
    have g : 0 < l := by unfold l bandScale;omega
    omega
  have h : T^[l] (T^[t-l] x) = T^[t] x := by
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le f]
  refine mem_image.mpr ⟨T^[t-l] x,mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (band_predecessors p a.1 b)),show bandFloor j < T^[l] (T^[t-l] x) by rw [h];exact v⟩,?_⟩
  exact h.trans (steps_at_return x _)

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

def bandScreen (j : ℕ) :=
  (bandSites j).filter (fun y => y%9 = 8 ∧ 3^(j+1) ≤ 2*y ∧ 4*y < 9*3^j)

lemma band_member : y ∈ bandScreen j ↔ y ∈ bandSites j ∧ bandCandidate j y :=
  mem_filter

theorem band_size (j : ℕ) : (bandScreen j).card ≤ 1700*524272^(bandScale j) :=
  (card_le_card (filter_subset ..)).trans (band_sites_small j)

theorem listed_signal (p : ¬Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∃ n, j < n ∧ n ≤ bandBudget j ∧
      ∃ y ∈ bandScreen j, c*(y:ℝ) < bandJump j n y := by
  obtain ⟨z,_,v,c,l,w⟩ := fixed_wave p
  refine ⟨c/2,half_pos l,?_⟩
  filter_upwards [band_location v,band_listed v,
    (w.comp (band_late v)).eventually (lt_mem_nhds (half_lt_self l))] with j b u h
  refine ⟨_,b.1,band_upper v j,_,band_member.mpr ⟨u,b.2⟩,?_⟩
  have d := turn_iterate_pos (escaping_pos v) (bandDate z j)
  simp only [Function.comp_apply,band_read b.2,
    lt_div_iff₀ (show (0:ℝ) < turn^[bandDate z j] z by exact_mod_cast d)] at h
  exact h

def ScreenTest :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∀ n : ℕ, j < n → n ≤ bandBudget j →
    ∀ y ∈ bandScreen j, bandJump j n y ≤ ε*(y:ℝ)

theorem screen_test_iff : ScreenTest ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    obtain ⟨c,l,t⟩ := listed_signal v
    obtain ⟨j,g,n,a,b,y,d,r⟩ := ((test c l).and_eventually t).exists
    exact r.not_ge (g n a b y d)
  intro q ε e
  exact ((band_test_iff.mpr q) ε e).mono fun _ f n u l y v =>
    f n y u l (band_member.mp v).2

theorem screen_complete :
    NoNontrivialCycle ∧ ScreenTest ↔
      ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 := by
  rw [screen_test_iff,← band_test_iff,band_gate]

end CollatzConjecture.Ceiling.TritBandScreen

namespace CollatzConjecture.Ceiling.TritBandScreen
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}


/-!
## Require the first crossing on the prescribed suffix

This costs only the intermediate shortcut values of the same word.
The candidate value may still have many witnesses.
-/

def cleanSuffix (j y : ℕ) :=
  ∃ w ≤ bandFloor j, T^[20*bandScale j] w = y ∧
    ∀ i < 20*bandScale j, T^[i] w ≤ bandFloor j

noncomputable def bandRecords (j : ℕ) :=
  (bandScreen j).filter (cleanSuffix j)

lemma record_subset (j : ℕ) : bandRecords j ⊆ bandScreen j := filter_subset .. 

lemma record_size (j : ℕ) : (bandRecords j).card ≤ 1700*524272^(bandScale j) :=
  (card_le_card (record_subset j)).trans (band_size j)

lemma record_suffix (p : ¬Bounded x) :
    ∀ᶠ j in atTop, cleanSuffix j (turn^[bandDate x j] x) := by
  filter_upwards [suffix_start x] with j a
  let t := duration x (bandDate x j)
  let l := 20*bandScale j
  have v : bandFloor j < T^[t] x := by
    unfold t
    rw [steps_at_return,bandFloor]
    have := band_reached p j
    have e : Odd (3^(j+1)) := Odd.pow (by decide : Odd (3:ℕ))
    rw [Nat.odd_iff] at e
    omega
  have f : l ≤ t := suffix_length a.2 v
  have b : t-l < t := by
    have g : 0 < l := by unfold l bandScale;omega
    omega
  refine ⟨T^[t-l] x,band_predecessors p a.1 b,?_,?_⟩
  · rw [← Function.iterate_add_apply,Nat.add_sub_of_le f,steps_at_return]
  intro i g
  rw [← Function.iterate_add_apply]
  exact band_predecessors p a.1 (show i + (t-l) < t by change i < l at g; omega)

theorem record_signal (p : ¬Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, ∃ n, j < n ∧ n ≤ bandBudget j ∧
      ∃ y ∈ bandRecords j, c*(y:ℝ) < bandJump j n y := by
  obtain ⟨z,_,v,c,l,w⟩ := fixed_wave p
  refine ⟨c/2,half_pos l,?_⟩
  filter_upwards [band_location v,band_listed v,record_suffix v,
    (w.comp (band_late v)).eventually (lt_mem_nhds (half_lt_self l))] with j b u g h
  refine ⟨_,b.1,band_upper v j,_,mem_filter.mpr ⟨band_member.mpr ⟨u,b.2⟩,g⟩,?_⟩
  have d := turn_iterate_pos (escaping_pos v) (bandDate z j)
  simp only [Function.comp_apply,band_read b.2,
    lt_div_iff₀ (show (0:ℝ) < turn^[bandDate z j] z by exact_mod_cast d)] at h
  exact h

def RecordTest :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∀ n : ℕ, j < n → n ≤ bandBudget j →
    ∀ y ∈ bandRecords j, bandJump j n y ≤ ε*(y:ℝ)

theorem record_test_iff : RecordTest ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    obtain ⟨c,l,t⟩ := record_signal v
    obtain ⟨j,g,n,a,b,y,d,r⟩ := ((test c l).and_eventually t).exists
    exact r.not_ge (g n a b y d)
  intro q ε e
  exact ((screen_test_iff.mpr q) ε e).mono fun j f n u l y v =>
    f n u l y (record_subset j v)

end CollatzConjecture.Ceiling.TritBandScreen
