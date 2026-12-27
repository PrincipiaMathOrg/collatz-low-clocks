import Collatz.Community.Ledger.FirstExitClockCapture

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
# A joint square-root window for true Collatz paths and first passage

Theorem square_root_clock. Given any positive tolerance ε, there
are a fixed Y ≥ 1 and C > 0 such that, for every N, except for at
most ε N starts 1 ≤ x ≤ N, EVERY shortcut prefix up to and including
the first visit to [1,Y] satisfies

  |2 odds(t,x) - t| + |log(T^t x) - log x + λ t| ≤ C sqrt(1+floor(log₂ x)).

Here λ = log(4/3)/2. A good positive start necessarily visits [1,Y].
Theorem joint_clocks. For the same good starts and every ceiling from
Y to x simultaneously, first arrival is within the same order of the
drift date in each of the shortcut, odd and ordinary clocks. See
DateWindow for all three centers and AllDates for the quantifiers.
Theorem sharp_share. This order cannot be lowered for a guarantee
covering every such ceiling. For 4 a^2 ≤ m and 3 ≤ a, at least
1/24 of the shell [4^m,2*4^m) reaches [1,3^m] at least a shortcut
and odd steps, and 2a ordinary steps, earlier than the drift dates.

Uses the fair split in jtsonis's NeighbourSlopeWalk, his h_osc,
the before-low estimate in UniformOddTargetLimits and coarse hazards
from FirstExitClockCapture. Apply light_targets just once per starting
shell, after summing prices on a predetermined sequence of restart
shells. No independence of successive blocks, limit distribution,
or successful resolution of the finitely many low starts is assumed.
-/

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def scale : ℝ := Real.log (4/3) / 2

lemma scale_pos : 0 < scale := half_pos (Real.log_pos (by norm_num))

lemma count_add (i j x : ℕ) :
    odds (i+j) x = odds i x + odds j (T^[i] x) := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    rw [← Nat.add_assoc,odds,ih,odds]
    change odds i x + odds j (T^[i] x) + T^[i+j] x % 2 =
      odds i x + (odds j (T^[i] x) + T^[j] (T^[i] x) % 2)
    rw [← Function.iterate_add_apply,Nat.add_comm j i,Nat.add_assoc]

lemma shortcut_positive (l : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  rw [← actual_time]
  exact iterate_collatzStep_pos l _

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A pointwise ceiling for the trit density

At a maximum with positive input on the odd branch, the doubled
residue has no odd input. It thus costs a factor of 1/2 twice.
-/

lemma h_reduce (k x : ℕ) : h k (x % 3^k) = h k x := by
  apply h_congr
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_mod]

lemma exists_top (k : ℕ) : ∃ z < 3^k, ∀ x, h k x ≤ h k z := by
  have p := pow_pos (by decide : (0:ℕ) < 3) k
  obtain ⟨z,m,g⟩ := Finset.exists_max_image (range (3^k)) (h k)
    ⟨0,mem_range.mpr p⟩
  refine ⟨z,mem_range.mp m,fun x => ?_⟩
  exact (h_reduce k x).symm.trans_le (g _ (mem_range.mpr (Nat.mod_lt x p)))

lemma twice_max {k : ℕ} (p : z%3=2) (t : ∀ x, h (k+1) x ≤ h (k+1) z) :
    h (k+1) (2*z) ≤ 1/2 * h (k+1) z := by
  let a := (2*z) % 3^(k+1)
  have f : a%3=1 := by
    dsimp [a]
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : k+1 ≠ 0))]
    omega
  have q := h_exact k a (Nat.mod_lt _ (by positivity))
  rw [ite_eq_right (by omega : a%3≠2),add_zero] at q
  exact (h_reduce (k+1) (2*z)).symm.trans_le
    (q.trans_le (mul_le_mul_of_nonneg_left (t _) (by norm_num)))

theorem trit_peak (k x : ℕ) : h k x ≤ (2:ℝ)^k := by
  induction k generalizing x with
  | zero => simpa only [pow_zero] using h_le 0 x
  | succ k ih =>
    obtain ⟨z,m,g⟩ := exists_top (k+1)
    refine (g x).trans ?_
    have q := h_exact k z m
    by_cases c : z%3=2
    · rw [ite_eq_left c] at q
      rw [pow_succ]
      linarith [twice_max c g,ih ((2*z-1)/3)]
    rw [ite_eq_right c] at q
    linarith [g (2*z),show (0:ℝ) < 2^(k+1) by positivity]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def DepthBound (C : ℝ) :=
  0 < C ∧ ∀ k m : ℕ, 1 ≤ k → k ≤ m →
    ∑ y ∈ range (3^m), |h m y - h k y| ≤ (3:ℝ)^m * (C / (k:ℝ)^6)

variable {S : Finset ℕ} {C : ℝ}

lemma part_oscillation (c : DepthBound C) (q : 1 ≤ j) (v : j ≤ L)
    (u : ∀ x ∈ S, 3^L ≤ x ∧ x < 3^(L+1)) :
    ∑ x ∈ S, |h (kk x) x - h j x| ≤ (3:ℝ)^(L+1)*(C/(j:ℝ)^6) := by
  have t : S ⊆ range (3^(L+1)) := fun x m => mem_range.mpr (u x m).2
  rw [sum_congr rfl (g:=fun x => |h (L+1) x - h j x|) (fun x m => by
    rw [show kk x = Nat.log 3 x + 1 from rfl,shell_kk (u x m).1 (u x m).2])]
  exact (sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => abs_nonneg _)).trans
    (c.2 _ _ q (by omega))

theorem window_oscillation (c : DepthBound C) (q : 1 ≤ j) (v : j ≤ L)
    (u : ∀ x ∈ S, 3^L ≤ x ∧ x < 3^(L+3)) :
    ∑ x ∈ S, |h (kk x) x - h j x| ≤ (3:ℝ)^L*(39*C/(j:ℝ)^6) := by
  let A := S.filter fun x => ¬ x < 3^(L+1)
  have f : ∀ x ∈ A, 3^(L+1) ≤ x ∧ x < 3^(L+3) :=
    fun x m => ⟨not_lt.mp (mem_filter.mp m).2,(u x (mem_filter.mp m).1).2⟩
  have a := part_oscillation c q v (S:=S.filter fun x => x < 3^(L+1))
    (fun x m => ⟨(u x (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩)
  have b := part_oscillation c q (by omega : j ≤ L+1)
    (S:=A.filter fun x => x < 3^(L+2))
    (fun x m => ⟨(f x (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩)
  have d := part_oscillation c q (by omega : j ≤ L+2)
    (S:=A.filter fun x => ¬ x < 3^(L+2))
    (fun x m => ⟨not_lt.mp (mem_filter.mp m).2,(f x (mem_filter.mp m).1).2⟩)
  rw [← sum_filter_add_sum_filter_not S (fun x => x < 3^(L+1)),
    ← sum_filter_add_sum_filter_not A (fun x => x < 3^(L+2))]
  refine (add_le_add a (add_le_add b d)).trans_eq ?_
  simp only [pow_add]
  ring

theorem window_weight (c : DepthBound C) (q : 1 ≤ j) (v : j ≤ L)
    (u : ∀ x ∈ S, 3^L ≤ x ∧ x < 3^(L+3)) :
    ∑ x ∈ S, TaoDensity.H x ≤ (2:ℝ)^j*S.card/3^L + 39*C/(j:ℝ)^6 := by
  have t : ∑ x ∈ S, TaoDensity.H x ≤
      ∑ x ∈ S, ((2:ℝ)^j + |h (kk x) x - h j x|)/3^L := by
    refine sum_le_sum fun x m => ?_
    have f : (3:ℝ)^L ≤ x := by exact_mod_cast (u x m).1
    exact (div_le_div_of_nonneg_left (h_nonneg _ _) (by positivity) f).trans
      (div_le_div_of_nonneg_right (by linarith only [trit_peak j x,le_abs_self (h (kk x) x - h j x)]) (by positivity))
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  refine t.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [window_oscillation c q v u]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A maximal inequality for one full binary block

Freeze the squared deviation at the first threshold crossing,
rounding its value down to the square of the threshold. Only
two child values and their symmetry are needed. All probabilities
here are exact counts of initial residues.
-/

noncomputable def parityDrift (t x : ℕ) := 2*(odds t x:ℝ)-t

def Struck (A : ℝ) (t x : ℕ) := ∃ i ≤ t, A ≤ |parityDrift i x|

noncomputable def stopSquare (A : ℝ) (t x : ℕ) :=
  if Struck A t x then A^2 else parityDrift t x ^ 2

variable {A : ℝ}

lemma drift_translate (h : i ≤ t) (x : ℕ) :
    parityDrift i (x+2^t) = parityDrift i x := by
  have g : odds i (x+2^t) = odds i x := by
    simpa only [← pow_add,Nat.add_sub_of_le h] using (iterate_shift i x (2^(t-i))).1
  rw [parityDrift,parityDrift,g]

lemma struck_shift (A : ℝ) (t x : ℕ) : Struck A t (x+2^t) ↔ Struck A t x := by
  constructor
  · rintro ⟨i,u,v⟩
    exact ⟨i,u,by rwa [drift_translate u] at v⟩
  rintro ⟨i,u,v⟩
  exact ⟨i,u,by rwa [drift_translate u]⟩

lemma stopped_shift (A : ℝ) (t x : ℕ) :
    stopSquare A t (x+2^t) = stopSquare A t x := by
  rw [stopSquare,stopSquare,struck_shift,drift_translate le_rfl]

lemma drift_square (t x : ℕ) :
    parityDrift (t+1) x ^2 + parityDrift (t+1) (x+2^t)^2 =
      2 * (parityDrift t x ^ 2 + 1) := by
  have b := odds_child t x
  have c : odds (t+1) x = odds t x + shortcutStep^[t] x % 2 := rfl
  rcases (show shortcutStep^[t] x%2=0 ∨ shortcutStep^[t] x%2=1 by omega) with v|v
  · have e : odds (t+1) (x+2^t) = odds t x + 1 := by omega
    simp only [parityDrift,e,c,v,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring
  have e : odds (t+1) (x+2^t) = odds t x := by omega
  simp only [parityDrift,e,c,v,Nat.cast_add,Nat.cast_one]
  ring

lemma stopped_late (l : 0 ≤ A) (v : ¬ Struck A t x) :
    stopSquare A (t+1) x ≤ parityDrift (t+1) x ^ 2 := by
  rw [stopSquare]
  split
  next h =>
    obtain ⟨i,a,b⟩ := h
    have e : i = t+1 := by
      by_contra p
      exact v ⟨i,by omega,b⟩
    rw [e] at b
    exact (pow_le_pow_left₀ l b 2).trans_eq (sq_abs ..)
  exact le_rfl

lemma struck_after (p : Struck A t x) : Struck A (t+1) x := by
  obtain ⟨i,u,v⟩ := p
  exact ⟨i,by omega,v⟩

theorem stopped_pair (l : 0 ≤ A) (t x : ℕ) :
    stopSquare A (t+1) x + stopSquare A (t+1) (x+2^t) ≤ 2*(stopSquare A t x+1) := by
  by_cases a : Struck A t x
  · have b := (struck_shift A t x).mpr a
    rw [stopSquare,stopSquare,stopSquare,ite_eq_left a,ite_eq_left (struck_after a),
      ite_eq_left (struck_after b)]
    linarith
  have b := mt (struck_shift A t x).mp a
  exact (add_le_add (stopped_late l a) (stopped_late l b)).trans_eq (by
    rw [drift_square,stopSquare,ite_eq_right a])

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A maximal bound on dyadic shells

At height m we expose at most m bits. Raising the allowed
discrepancy by a factor 2^a divides the bound on the number
of exceptions by 4^a.
-/

variable {A : ℝ}

lemma stopped_nonneg (A : ℝ) (m x : ℕ) : 0 ≤ stopSquare A m x := by
  rw [stopSquare]
  split <;> exact sq_nonneg _

lemma stopped_start (l : 0 < A) : stopSquare A 0 0 = 0 := by
  have v : ¬ Struck A 0 0 := by
    rintro ⟨i,u,b⟩
    rw [Nat.eq_zero_of_le_zero u] at b
    simp [parityDrift,odds] at b
    exact l.not_ge b
  simp [stopSquare,v,parityDrift,odds]

lemma stopped_count (l : 0 < A) (m : ℕ) :
    ∑ x ∈ range (2^m), stopSquare A m x ≤ (2:ℝ)^m*m := by
  induction m with
  | zero => simp [stopped_start l]
  | succ m ih =>
    rw [pow_succ 2, mul_two, sum_range_add,← sum_add_distrib]
    simp_rw [show ∀ x, 2^m+x=x+2^m from fun x => add_comm _ _]
    refine le_trans (sum_le_sum fun x _ => stopped_pair l.le m x) ?_
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,pow_succ]
    push_cast
    linarith only [ih]

lemma stopped_shell (l : 0 < A) (m : ℕ) :
    ∑ x ∈ sh m, stopSquare A m x ≤ (2:ℝ)^m*m := by
  rw [sh,sum_Ico_eq_sum_range,pow_succ,mul_two,Nat.add_sub_cancel_left]
  refine le_trans ?_ (stopped_count l m)
  refine sum_le_sum fun x _ => ?_
  rw [add_comm,stopped_shift]

noncomputable def widthAt (a m : ℕ) := (2:ℝ)^a * Real.sqrt m

noncomputable def walkRisk (a m : ℕ) :=
  (sh m).filter (Struck (widthAt a m) m)

theorem walk_risk_bound (a : ℕ) (u : 0 < m) :
    ((walkRisk a m).card:ℝ) * ((2:ℝ)^a)^2 ≤ (2:ℝ)^m := by
  have l : 0 < widthAt a m := by unfold widthAt;positivity
  have h : ((walkRisk a m).card:ℝ)*widthAt a m ^2 ≤ (2:ℝ)^m*m := by
    rw [← nsmul_eq_mul,← sum_const]
    have b : walkRisk a m ⊆ sh m := filter_subset ..
    refine le_trans ?_ (le_trans (sum_le_sum_of_subset_of_nonneg b
      (f:=stopSquare (widthAt a m) m) (fun _ _ _ => stopped_nonneg ..)) (stopped_shell l m))
    refine sum_le_sum fun x r => ?_
    rw [stopSquare,ite_eq_left (mem_filter.mp r).2]
  rw [widthAt,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A price independent of the height of the dyadic shell

Use just a trits to weigh the exceptional set. If this exceeds
the available depth, the pointwise bound on each physical row
is already sufficient. The price is summable in a.
-/

noncomputable def walkPrice (C : ℝ) (a : ℕ) :=
  3*(1/2:ℝ)^a + 39*C*(1/(a:ℝ)^6)

variable {C : ℝ}

lemma price_pos (c : DepthBound C) (a : ℕ) : 0 ≤ walkPrice C a := by
  have := c.1
  unfold walkPrice
  positivity

lemma price_sum (C : ℝ) : Summable (walkPrice C) := by
  have g : Summable fun a : ℕ => 1/(a:ℝ)^6 := Real.summable_one_div_nat_pow.mpr (by decide)
  exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left 3).add (g.mul_left _)

lemma risk_units (w : x ∈ walkRisk a m) : 2^m ≤ x ∧ x < 2^(m+1) :=
  mem_Ico.mp (mem_filter.mp w).1

lemma risk_peak (r : Nat.log 3 (2^m) < a) (w : x ∈ walkRisk a m) :
    TaoDensity.H x ≤ 2^(a+1)/(2:ℝ)^m := by
  have u := risk_units w
  have q : x < 3^(a+1) := by
    have d := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^m)
    have h := d.trans_le (Nat.pow_le_pow_right (by decide) r)
    rw [pow_succ] at u ⊢
    omega
  have l : kk x ≤ a+1 := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow
    (by have := Nat.two_pow_pos m;omega) q)
  rw [TaoDensity.H]
  exact div_le_div₀ (by positivity) ((trit_peak ..).trans (pow_le_pow_right₀ (by norm_num) l))
    (by positivity) (by exact_mod_cast u.1)

theorem risk_cost (c : DepthBound C) (q : 1 ≤ a) (v : 0 < m) :
    ∑ x ∈ walkRisk a m, TaoDensity.H x ≤ walkPrice C a := by
  let L := Nat.log 3 (2^m)
  have f : 3^L ≤ 2^m := Nat.pow_log_le_self _ (by positivity)
  have g : 2^m < 3^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have j := walk_risk_bound a v
  have h : (2:ℝ)^m ≤ 3*3^L := by
    rw [pow_succ'] at g
    exact_mod_cast g.le
  rw [walkPrice,div_pow,one_pow,mul_one_div,mul_one_div]
  by_cases t : a ≤ L
  · have d : ∀ x ∈ walkRisk a m, 3^L ≤ x ∧ x < 3^(L+3) := by
      intro x w
      obtain ⟨i,u⟩ := risk_units w
      rw [pow_succ] at u g
      rw [pow_add]
      exact ⟨f.trans i,by omega⟩
    refine (window_weight c q t d).trans (add_le_add ?_ le_rfl)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [j,h]
  have z := c.1
  refine le_trans (sum_le_sum fun x w => risk_peak (not_le.mp t) w)
    (le_add_of_le_of_nonneg ?_ (by positivity))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,pow_succ,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [j,show (0:ℝ) ≤ 2^m by positivity]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A deterministic list of dyadic thresholds

Restart in shell floor(9m/10) after starting in shell m.
Every 32 restarts, double the permitted deviation. A single
union of exceptional states covers every restart in the list.
Its H-mass tends to zero as the initial index grows.
-/

def bandDepth (j : ℕ) := j/32+1

def nextShell (m : ℕ) := 9*m/10

noncomputable def plannedRisk : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | n+1, j, m => if m=0 then ∅ else walkRisk (bandDepth j) m ∪
      plannedRisk n (j+1) (nextShell m)

noncomputable def bandPrice (C : ℝ) (j : ℕ) := walkPrice C (bandDepth j)

noncomputable def schedulePrice (C : ℝ) (j : ℕ) := ∑' i, bandPrice C (i+j)

variable {C : ℝ}

lemma band_pos (c : DepthBound C) (i : ℕ) : 0 ≤ bandPrice C i := price_pos c _

theorem band_sum (c : DepthBound C) : Summable (bandPrice C) := by
  let f (i : ℕ) : ℕ × Fin 32 := (bandDepth i,⟨i%32,by omega⟩)
  have inj : Function.Injective f := by
    intro x y w
    have l : x/32+1 = y/32+1 := congrArg Prod.fst w
    have j : x%32 = y%32 := congrArg (fun t => t.2.val) w
    omega
  have g : Summable (fun _ : Fin 32 => (1:ℝ)) := Summable.of_finite
  have s := (price_sum C).mul_of_nonneg g (price_pos c) (fun _ => zero_le_one)
  exact (s.comp_injective inj).congr fun i => mul_one _

theorem schedule_decay (C : ℝ) : Tendsto (schedulePrice C) atTop (𝓝 0) :=
  tendsto_sum_nat_add (bandPrice C)

lemma schedule_pos (c : DepthBound C) (j : ℕ) : 0 ≤ schedulePrice C j :=
  tsum_nonneg fun _ => band_pos c _

lemma schedule_step (c : DepthBound C) (j : ℕ) :
    schedulePrice C j = walkPrice C (bandDepth j) + schedulePrice C (j+1) := by
  have z := ((summable_nat_add_iff j).mpr (band_sum c)).tsum_eq_zero_add
  simp only [zero_add,show ∀ i, i+1+j = i+(j+1) by intro;omega] at z
  exact z

theorem schedule_bound (c : DepthBound C) (n j m : ℕ) :
    ∑ y ∈ plannedRisk n j m, TaoDensity.H y ≤ schedulePrice C j := by
  induction n generalizing j m with
  | zero =>
    rw [plannedRisk,sum_empty]
    exact schedule_pos c _
  | succ n ih =>
    rw [plannedRisk]
    split
    · rw [sum_empty]
      exact schedule_pos c _
    next v =>
      rw [schedule_step c j]
      refine le_trans ?_ (add_le_add (risk_cost c (by unfold bandDepth;omega : 1 ≤ bandDepth j)
        (Nat.pos_of_ne_zero v)) (ih (j+1) (nextShell m)))
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => H_nonneg _)

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Simultaneous control of the two clocks and log height

Separate the homogeneous term 3^J x / 2^t from its intercept.
Within a binary block of length at most floor(log₂ x), the
intercept changes the logarithm by at most log 2.
-/

noncomputable def logError (t x : ℕ) :=
  Real.log (T^[t] x) - Real.log x + t*scale

noncomputable def walkError (t x : ℕ) :=
  |parityDrift t x|+|logError t x|

lemma walk_join (i j x : ℕ) :
    walkError (i+j) x ≤ walkError i x + walkError j (T^[i] x) := by
  have q : parityDrift (i+j) x = parityDrift i x + parityDrift j (T^[i] x) := by
    rw [parityDrift,parityDrift,parityDrift,count_add]
    push_cast
    ring
  have v : logError (i+j) x = logError i x + logError j (T^[i] x) := by
    rw [logError,logError,logError,← Function.iterate_add_apply,add_comm j i,Nat.cast_add]
    ring
  rw [walkError,walkError,walkError,q,v,add_add_add_comm
    |parityDrift i x| |logError i x|]
  exact add_le_add (abs_add_le ..) (abs_add_le ..)

lemma shortcut_affine_bounds (x t : ℕ) :
    3^odds t x * x ≤ 2^t*T^[t] x ∧ 2^t*T^[t] x ≤ 3^odds t x * (x+2^t) := by
  refine ⟨?_,?_⟩
  · rw [odds_count,← shortcutSlope_eq_three_pow]
    exact shortcutSlope_mul_le_shortcutIterate _ _
  induction t generalizing x with
  | zero => simp [odds]
  | succ t ih =>
    rw [Function.iterate_succ_apply,odds_succ']
    change 2^(t+1) * T^[t] (T x) ≤ 3^(x%2 + odds t (T x)) * (x+2^(t+1))
    have q : 2*(T x + 2^t) ≤ 3^(x%2) * (x+2^(t+1)) := by
      rw [pow_succ 2 t]
      rcases Nat.even_or_odd x with e|o
      · rw [Nat.even_iff.mp e,pow_zero,one_mul,T,ite_eq_left e]
        omega
      rw [Nat.odd_iff.mp o,pow_one]
      have h := T_odd o
      have v := Nat.two_pow_pos t
      linarith only [v,h]
    rw [pow_succ' (2:ℕ) t,mul_assoc,pow_add]
    exact (Nat.mul_le_mul_left 2 (ih (T x))).trans (by
      convert Nat.mul_le_mul_left (3^odds t (T x)) q using 1 <;> ring)

lemma block_log (g : 2^t ≤ x) :
    0 ≤ logError t x - Real.log 3 / 2 * parityDrift t x ∧
    logError t x - Real.log 3 / 2 * parityDrift t x ≤ Real.log 2 := by
  have l := lt_of_lt_of_le (Nat.two_pow_pos t) g
  have d := shortcut_positive l t
  obtain ⟨a,b⟩ := shortcut_affine_bounds x t
  have k : (3:ℝ)^odds t x * x ≤ 2^t*(T^[t] x:ℝ) := by exact_mod_cast a
  have r : 2^t*(T^[t] x:ℝ) ≤ 3^odds t x * ((x:ℝ)*2) := by
    exact_mod_cast b.trans (Nat.mul_le_mul_left _ (by omega : x+2^t ≤ x*2))
  have p := Real.log_le_log (by positivity) k
  have v := Real.log_le_log (by positivity) r
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at p v
  rw [Real.log_mul (by positivity) (by positivity)] at v
  unfold logError parityDrift scale
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ) = 2*2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith only [p,v]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A convergent budget for all prefixes

The local allowance grows slightly at each restart but the
square root of the local shell index contracts faster.
-/

noncomputable def blockAllowance (j m : ℕ) :=
  2 * (33/32:ℝ)^j * Real.sqrt m

lemma allowance_positive (j m : ℕ) : 0 ≤ blockAllowance j m := by
  unfold blockAllowance
  positivity

lemma allowance_covers (j m : ℕ) :
    widthAt (bandDepth j) m ≤ blockAllowance j m := by
  rw [widthAt,blockAllowance,bandDepth,pow_succ']
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by norm_num)) (Real.sqrt_nonneg _)
  have f : (2:ℝ) ≤ (33/32:ℝ)^32 := by norm_num
  refine (pow_le_pow_left₀ (by norm_num) f (j/32)).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma width_one (a : ℕ) (g : 1 ≤ m) : 1 ≤ widthAt a m := by
  have t : 1 ≤ Real.sqrt m := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by exact_mod_cast g)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) t

lemma lower_root (m : ℕ) :
    Real.sqrt (nextShell m) ≤ (19/20:ℝ) * Real.sqrt m := by
  have g : (10:ℝ)*(nextShell m:ℝ) ≤ 9*m := by
    exact_mod_cast (show 10*nextShell m ≤ 9*m by unfold nextShell;omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [g,Nat.cast_nonneg (α:=ℝ) m]

lemma allowance_step (j m : ℕ) :
    3*blockAllowance j m + 200*blockAllowance (j+1) (nextShell m) ≤
      200*blockAllowance j m := by
  have g := mul_le_mul_of_nonneg_left (lower_root m)
    (show 0 ≤ 2*(33/32:ℝ)^(j+1) by positivity)
  have p := allowance_positive j m
  unfold blockAllowance at p ⊢
  rw [pow_succ] at g ⊢
  linarith only [g,p]

lemma block_error (r : x ∈ sh m) (g : 0 < m) (u : t ≤ m)
    (a : x ∉ walkRisk (bandDepth j) m) :
    walkError t x ≤ 3 * blockAllowance j m := by
  have q : |parityDrift t x| ≤ widthAt (bandDepth j) m :=
    le_of_not_gt fun b => a (mem_filter.mpr ⟨r,t,u,b.le⟩)
  have f := (width_one (bandDepth j) g)
  obtain ⟨c,d⟩ := block_log ((Nat.pow_le_pow_right (by decide : 0 < 2) u).trans
    (mem_Ico.mp r).1)
  have s : |Real.log 3 / 2 * parityDrift t x| ≤ widthAt (bandDepth j) m := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)])).trans q
  have h : |logError t x| ≤ 2 * widthAt (bandDepth j) m := by
    rw [abs_le] at s ⊢
    constructor <;> linarith only [f,c,d,s.1,s.2,Real.log_two_lt_d9]
  rw [walkError]
  linarith only [q,h,allowance_covers j m]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Each planned shell is reached in time for the next block

On a coarse good block the endpoint has fewer than nine
tenths of the initial bits. A first downward crossing lands
inside the requested shell, since T can never more than halve.
-/

lemma step_floor (x : ℕ) : x ≤ 2*T x := by
  rcases Nat.even_or_odd x with e|o
  · rw [T,ite_eq_left e]
    have := Nat.even_iff.mp e
    omega
  rw [T_odd o]
  omega

lemma shell_index (r : x ∈ sh m) : Nat.log 2 x = m :=
  Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp r).1 (mem_Ico.mp r).2

lemma next_crossing (r : x ∈ sh m) (l : 2000 ≤ m) (h : ¬ Atypical x) :
    ∃ i ≤ m, T^[i] x ∈ sh (nextShell m) := by
  have v := (block_bits m x r).2
  change ¬ (50*odds (Nat.log 2 x) x < 23*Nat.log 2 x ∨ 27*Nat.log 2 x < 50*odds (Nat.log 2 x) x) at h
  rw [shell_index r] at h
  have a : Nat.log 2 (T^[m] x) ≤ nextShell m := by unfold nextShell;omega
  have t : T^[m] x < 2^(nextShell m+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ a))
  have b : ∃ i, T^[i] x < 2^(nextShell m+1) := ⟨m,t⟩
  refine ⟨Nat.find b,Nat.find_min' b t,mem_Ico.mpr ⟨?_,Nat.find_spec b⟩⟩
  cases e : Nat.find b with
  | zero =>
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold nextShell;omega :
      nextShell m ≤ m)).trans (mem_Ico.mp r).1
  | succ i =>
    have u := not_lt.mp (Nat.find_min b (by omega : i < Nat.find b))
    rw [pow_succ'] at u
    rw [Function.iterate_succ_apply']
    exact Nat.le_of_mul_le_mul_left (u.trans (step_floor _)) (by decide)

variable {Y : ℕ}

def Through (Y x t : ℕ) := ∀ i < t, Y < T^[i] x

lemma through_shift (u : Through Y x (i+t)) : Through Y (T^[i] x) t := by
  intro j l
  rw [← Function.iterate_add_apply]
  exact u _ (by omega)

lemma risk_shift {P Q : ℕ → Prop} (d : ∀ y, Q y → P y)
    (w : ¬TripOf P Y x) (l : Through Y x i) :
    ¬TripOf Q Y (T^[i] x) := by
  rintro ⟨j,h,g⟩
  apply w
  refine ⟨j+i,by rw [Function.iterate_add_apply];exact d _ h,fun u t => ?_⟩
  by_cases a : u < i
  · exact l u a
  have f := g (u-i) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at f

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A deterministic bound on every prefix up to the first low visit

The first bad state, if any, would belong either to the old
coarse hazards or to the one preselected union. The sequence
of restart heights does not depend on the observed parities.
-/

variable {Y : ℕ}

lemma head_clear {P : ℕ → Prop} (d : Y < x) (h : ¬TripOf P Y x) : ¬P x :=
  fun p => h ⟨0,p,fun k l => by rw [Nat.eq_zero_of_le_zero l,Function.iterate_zero_apply];exact d⟩

lemma high_bits (u : 2000 ≤ Nat.log 2 Y) (d : Y < x) (r : x ∈ sh m) : 2000 ≤ m := by
  rw [← shell_index r]
  exact u.trans (Nat.log_mono_right d.le)

theorem planned_walk (u : 2000 ≤ Nat.log 2 Y) (n : ℕ) (l : m ≤ n) (r : x ∈ sh m)
    (b : ¬TripOf Hazard Y x) (h : ¬TripOf (· ∈ plannedRisk n j m) Y x)
    (v : Through Y x t) : walkError t x ≤ 200*blockAllowance j m := by
  induction n generalizing x m j t with
  | zero =>
    have w : t = 0 := by
      by_contra g
      have := high_bits u (v 0 (by omega)) r
      omega
    rw [w]
    simp only [walkError,logError,parityDrift,odds,Function.iterate_zero_apply,Nat.cast_zero,
      mul_zero,zero_mul,sub_self,add_zero,abs_zero]
    exact mul_nonneg (by norm_num) (allowance_positive ..)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos t with rfl|p
    · simp only [walkError,logError,parityDrift,odds,Function.iterate_zero_apply,Nat.cast_zero,
        mul_zero,zero_mul,sub_self,add_zero,abs_zero]
      exact mul_nonneg (by norm_num) (allowance_positive ..)
    have d : Y < x := v 0 p
    have z := high_bits u d r
    rw [plannedRisk,ite_eq_right (by omega : m ≠ 0)] at h
    obtain ⟨i,a,e⟩ := next_crossing r z (fun w => head_clear d b (Or.inr w))
    have f : x ∉ walkRisk (bandDepth j) m := fun q =>
      head_clear d h (mem_union_left _ q)
    by_cases q : t ≤ i
    · exact (block_error r (by omega) (q.trans a) f).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (allowance_positive ..))
    have w : Through Y x i := fun _ k => v _ (by omega)
    have g : Through Y x (i+(t-i)) := by rwa [Nat.add_sub_of_le (by omega)]
    have y := ih (x:=T^[i] x) (m:=nextShell m) (j:=j+1) (t:=t-i)
      (by unfold nextShell;omega) e (risk_shift (fun _ q => q) b w)
      (risk_shift (fun _ a => mem_union_right _ a) h w) (through_shift g)
    have c := walk_join i (t-i) x
    rw [Nat.add_sub_of_le (by omega)] at c
    exact (c.trans (add_le_add (block_error r (by omega) a f) y)).trans (allowance_step ..)

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A maximal clock law for starts prime to three

The size of the finite exceptional set may grow without bound.
Only its total H-mass enters the community light-target lemma.
Use that lemma once per starting shell, for the union of all
the prescribed future shells at once.
-/

noncomputable def rootBits (x : ℕ) := Real.sqrt ((Nat.log 2 x:ℝ)+1)

def ClockFit (Y : ℕ) (C : ℝ) (x : ℕ) :=
  ∀ t, Through Y x t → walkError t x ≤ C * rootBits x

noncomputable def clockConstant (j : ℕ) := 400*(33/32:ℝ)^j

variable {Y : ℕ}

lemma trip_weaken {P : ℕ → Prop} (d : Y ≤ K) (h : TripOf P K x) :
    TripOf P Y x := by
  obtain ⟨i,u,l⟩ := h
  exact ⟨i,u,fun k v => d.trans_lt (l k v)⟩

lemma fit_plan (u : 2000 ≤ Nat.log 2 Y) (r : x ∈ sh m)
    (b : ¬TripOf Hazard Y x) (h : ¬TripOf (· ∈ plannedRisk m j m) Y x) :
    ClockFit Y (clockConstant j) x := by
  intro t v
  refine (planned_walk u m le_rfl r b h v).trans ?_
  rw [blockAllowance,clockConstant,rootBits,shell_index r]
  have z := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) :
    (m:ℝ) ≤ m+1)
  linarith only [mul_le_mul_of_nonneg_left z
    (by positivity : 0 ≤ (33/32:ℝ)^j)]

noncomputable def failedUnits (Y : ℕ) (C : ℝ) (S : Finset ℕ) :=
  S.filter (fun x => ¬3 ∣ x ∧ ¬ ClockFit Y C x)

lemma shell_exists (B R a : ℕ) : ∃ Y : ℕ, B ≤ Y ∧ R ≤ Y ∧ 0 < Y ∧ a ≤ Nat.log 2 Y := by
  have := Nat.two_pow_pos a
  refine ⟨B+R+2^a,by omega,by omega,by omega,?_⟩
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_add_left ..)

theorem stop_shells (ε : ℝ) (e : 0 < ε) : ∃ Y : ℕ, 1 ≤ Y ∧ ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, ((failedUnits Y C (sh m)).card:ℝ) ≤ ε * 2^m := by
  obtain ⟨ledgerC,ledger_oscillation⟩ : ∃ C, DepthBound C := h_osc
  obtain ⟨B,h⟩ := hazard_rare (ε/4) (by positivity)
  obtain ⟨R,d,l,t⟩ := light_targets (ε/4) (by positivity)
  obtain ⟨j,f⟩ := ((schedule_decay ledgerC).eventually (gt_mem_nhds l)).exists
  obtain ⟨Y,b,s,p,w⟩ := shell_exists B R 2000
  refine ⟨Y,p,clockConstant j,by unfold clockConstant;positivity,fun m => ?_⟩
  let A := plannedRisk m j m
  have z := t A ((schedule_bound ledger_oscillation m j m).trans f.le) (2^(m+1))
  have g := h Y b (2^(m+1))
  let V := (Icc 1 (2^(m+1))).filter fun x => ¬3 ∣ x ∧ TripOf Hazard Y x
  let U := (Icc 1 (2^(m+1))).filter fun x => ¬3 ∣ x ∧ TripOf (· ∈ A) R x
  have a : failedUnits Y (clockConstant j) (sh m) ⊆ V ∪ U := by
    intro x h
    obtain ⟨r,o,c⟩ := mem_filter.mp h
    obtain ⟨d,y⟩ := mem_Ico.mp r
    have q := mem_Icc.mpr ⟨(Nat.one_le_two_pow.trans d),y.le⟩
    by_cases v : TripOf Hazard Y x
    · exact mem_union_left _ (mem_filter.mpr ⟨q,o,v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨q,o,by
      by_contra u
      exact c (fit_plan w r v (mt (trip_weaken s) u))⟩)
  have i := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card a).trans (card_union_le ..))
  rw [Nat.cast_add] at i
  refine i.trans ?_
  have k := add_le_add g z
  push_cast at k
  rw [pow_succ] at k
  exact k.trans_eq (by ring)

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## From shells to actual starts

The initial-interval calculation uses the geometric shell
sum in FirstExitClockCapture.hazard_rare. No conditional
independence between different shells is needed.
-/

theorem initial_units (ε : ℝ) (hε : 0 < ε) : ∃ Y : ℕ, 1 ≤ Y ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ((failedUnits Y C (Icc 1 n)).card : ℝ) ≤ ε * n := by
  obtain ⟨Y,y,C,c,h⟩ := stop_shells (ε/2) (half_pos hε)
  refine ⟨Y,y,C,c,fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [failedUnits]
  unfold failedUnits at h ⊢
  have sub : ((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ ¬ ClockFit Y C x) ⊆
      (Finset.range (Nat.log 2 n + 1)).biUnion fun m => (sh m).filter fun x => ¬ 3 ∣ x ∧ ¬ ClockFit Y C x := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right a2)), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩, b⟩⟩
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c' : (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ ¬ ClockFit Y C x).card : ℝ) ≤
      ∑ m ∈ Finset.range (Nat.log 2 n + 1), ε / 2 * 2 ^ m :=
    le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun m _ => h m)
  refine c'.trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ]
  nlinarith

lemma root_bits_mono (l : x ≤ y) : rootBits x ≤ rootBits y :=
  Real.sqrt_le_sqrt (add_le_add (Nat.cast_le.mpr (Nat.log_mono_right l)) le_rfl)

lemma root_bits_one (x : ℕ) : 1 ≤ rootBits x := by
  rw [rootBits]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)) :
      1 ≤ (Nat.log 2 x:ℝ)+1)

lemma root_bits_twice (l : y ≤ 2*x) : rootBits y ≤ 2*rootBits x := by
  have v := Nat.cast_le (α:=ℝ) |>.mpr (log_double y x l)
  push_cast at v
  unfold rootBits
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [v,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)]

lemma walk_one (l : 2 ≤ x) : walkError 1 x ≤ 3 := by
  have u : |parityDrift 1 x| ≤ 1 := by
    have d := Nat.cast_le (α:=ℝ) |>.mpr (odds_le 1 x)
    rw [parityDrift,Nat.cast_one,abs_le]
    rw [Nat.cast_one] at d
    constructor <;> linarith only [d,Nat.cast_nonneg (α:=ℝ) (odds 1 x)]
  obtain ⟨a,b⟩ := block_log (by simpa using l : 2^1 ≤ x)
  have f : |Real.log 3 / 2 * parityDrift 1 x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)])).trans u
  have h : |logError 1 x| ≤ 2 := by
    rw [abs_le] at f ⊢
    constructor <;> linarith only [a,b,f.1,f.2,Real.log_two_lt_d9]
  rw [walkError]
  linarith only [u,h]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Transferring one exceptional set to all starts

Odd starts inject into the unit sample in a single shortcut step.
Each even step costs at most three in the two errors together.
After a fixed number of initial even steps we charge the entire
remaining sample.
-/

variable {Y : ℕ} {C B : ℝ}

lemma extend_clock (e : 1 ≤ Y) (p : ClockFit Y C (T x))
    (v : 3 + C * rootBits (T x) ≤ B * rootBits x) (q : 0 ≤ B) :
    ClockFit Y B x := by
  intro t h
  cases t with
  | zero =>
    simp [walkError,logError,parityDrift,odds]
    exact mul_nonneg q (by unfold rootBits; positivity)
  | succ t =>
    rw [add_comm t 1] at h ⊢
    have d : 2 ≤ x := by
      have g := h 0 (by omega)
      rw [Function.iterate_zero_apply] at g
      omega
    refine (walk_join 1 t x).trans ((add_le_add (walk_one d) ?_).trans v)
    have z := through_shift (i:=1) h
    rw [Function.iterate_one] at z ⊢
    exact p _ z

noncomputable def failedClock (Y : ℕ) (C : ℝ) (N : ℕ) :=
  (Icc 1 N).filter (fun x => ¬ ClockFit Y C x)

noncomputable def extraClock (C : ℝ) (a : ℕ) := 2*C+3*a

lemma walk_split (e : 1 ≤ Y) (c : 0 ≤ C) (a N : ℕ) :
    failedClock Y (extraClock C (a+1)) N ⊆
      (failedUnits Y C (Icc 1 (2*N))).image (fun y => (2*y-1)/3) ∪
      (failedClock Y (extraClock C a) (N/2)).image (fun y => 2*y) := by
  intro x r
  obtain ⟨g,f⟩ := mem_filter.mp r
  obtain ⟨l,u⟩ := mem_Icc.mp g
  have b : 0 ≤ extraClock C (a+1) := by unfold extraClock; positivity
  rcases Nat.even_or_odd x with v|o
  · have w := Nat.even_iff.mp v
    have t : T x = x/2 := by rw [T,ite_eq_left v]
    refine mem_union_right _ (mem_image.mpr ⟨T x,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fun d => f (extend_clock e d ?_ b)⟩,by omega⟩)
    have k := mul_le_mul_of_nonneg_left (root_bits_mono (by omega : T x ≤ x))
      (show 0 ≤ extraClock C a by unfold extraClock;positivity)
    have z : extraClock C (a+1) = extraClock C a + 3 := by
      unfold extraClock
      push_cast
      ring
    rw [z,add_mul]
    linarith only [k,root_bits_one x]
  have r := T_odd o
  refine mem_union_left _ (mem_image.mpr ⟨T x,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,fun d => f (extend_clock e d ?_ b)⟩,by omega⟩)
  have k := mul_le_mul_of_nonneg_left (root_bits_twice (by omega : T x ≤ 2*x)) c
  rw [extraClock]
  push_cast
  linarith only [k,root_bits_one x,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
    (show 0 ≤ rootBits x by unfold rootBits;positivity)]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A joint square-root window for all starts

At every sample size one common exceptional set controls every
prefix up to and including the first low hit. The width uses
the bit length of the particular start, even in a larger sample.
-/

theorem clock_count {Y : ℕ} (e : 1 ≤ Y) {C ε : ℝ} (c : 0 ≤ C) (d : 0 < ε)
    (h : ∀ N, ((failedUnits Y C (Icc 1 N)).card:ℝ) ≤ ε*N) (a N : ℕ) :
    ((failedClock Y (extraClock C a) N).card:ℝ) ≤ (4*ε+(1/2)^a)*N := by
  induction a generalizing N with
  | zero =>
    have w : (failedClock Y (extraClock C 0) N).card ≤ N := by
      simpa [failedClock] using (card_filter_le (Icc 1 N) (fun x => ¬ ClockFit Y (extraClock C 0) x))
    refine (Nat.cast_le.mpr w).trans ?_
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  | succ a ih =>
    have f := (card_le_card (walk_split e c a N)).trans
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
    have z := Nat.cast_le (α:=ℝ) |>.mpr f
    rw [Nat.cast_add] at z
    have q := h (2*N)
    push_cast at q
    have t : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    rw [pow_succ]
    linarith only [z,q,ih (N/2),mul_le_mul_of_nonneg_left t
      (show 0 ≤ 4*ε+(1/2)^a by positivity)]

theorem square_root_clock (ε : ℝ) (d : 0 < ε) : ∃ Y : ℕ, 1 ≤ Y ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, ((failedClock Y C N).card:ℝ) ≤ ε*N := by
  obtain ⟨Y,y,C,c,h⟩ := initial_units (ε/8) (by positivity)
  obtain ⟨a,u⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds (half_pos d))).exists
  refine ⟨Y,y,extraClock C a,by unfold extraClock;positivity,fun N => ?_⟩
  refine (clock_count y c.le (by positivity) h a N).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [u]) (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Simultaneous first arrivals

A good start must have a finite crossing time. Every shortcut
samples the ordinary path exactly once or skips a single state
strictly higher than its predecessor. Thus the first downward
crossing of every ceiling is preserved, including its endpoint.
-/

variable {Y : ℕ} {C : ℝ}

lemma fit_finite (u : 0 < x) (g : ClockFit Y C x) (w : Y ≤ K) :
    ∃ t, T^[t] x ≤ K := by
  obtain ⟨t,h⟩ := exists_nat_gt ((C*rootBits x+Real.log x)/scale)
  by_contra! p
  have v := g t (fun i _ => w.trans_lt (p i))
  have a : logError t x ≤ C * rootBits x :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans v)
  have f := Real.log_nonneg (show (1:ℝ) ≤ T^[t] x by exact_mod_cast shortcut_positive u t)
  rw [logError] at a
  linarith only [a,f,(div_lt_iff₀ scale_pos).mp h]

theorem through_ordinary (g : Through K x t) :
    ∀ i < t+odds t x, K < collatzStep^[i] x := by
  induction t generalizing x with
  | zero => simp [odds]
  | succ t ih =>
    intro i l
    have d : K < x := by simpa using g 0 (by omega)
    rw [odds_succ'] at l
    change i < t+1+(x%2+odds t (T x)) at l
    by_cases a : i < 1+x%2
    · by_cases b : i = 0
      · simpa [b] using d
      have z : i = 1 := by omega
      have o : Odd x := Nat.odd_iff.mpr (by omega)
      rw [z,Function.iterate_one,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
      omega
    have v : Through K (T x) t := by
      intro j h
      rw [← Function.iterate_succ_apply]
      exact g _ (by omega)
    have f := ih v (i-(1+x%2)) (by omega)
    rwa [← show collatzStep^[1+x%2] x = T x by
      simpa [odds] using (actual_time x 1),← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega)] at f

def FirstBelow (K x t : ℕ) :=
  Through K x t ∧ T^[t] x ≤ K

lemma first_below (u : 0 < x) (g : ClockFit Y C x) (w : Y ≤ K) :
    ∃ t, FirstBelow K x t := by
  have q := fit_finite u g w
  exact ⟨Nat.find q,(fun i h => lt_of_not_ge (Nat.find_min q h)),Nat.find_spec q⟩

lemma FirstBelow.window (h : FirstBelow K x t) (b : K ≤ x) :
    K ≤ 2*T^[t] x ∧ T^[t] x ≤ K := by
  refine ⟨?_,h.2⟩
  cases t with
  | zero => simp;omega
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact (h.1 t (by omega)).le.trans (step_floor _)

theorem FirstBelow.ordinary (h : FirstBelow K x t) :
    (∀ i < t + odds t x, K < collatzStep^[i] x) ∧ collatzStep^[t+odds t x] x ≤ K :=
  ⟨through_ordinary h.1,by rw [actual_time];exact h.2⟩

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A single window for shortcut, odd and ordinary dates

Write the bounds after multiplication by the appropriate speed.
An endpoint can undershoot a ceiling by a factor at most two,
so the common allowance grows by only log 2.
-/

variable {Y : ℕ} {C : ℝ}

lemma scale_small : scale ≤ 1 := by
  rw [scale]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]

lemma log_window (g : FirstBelow K x t) (l : 0 < K) (b : K ≤ x) :
    0 ≤ Real.log K - Real.log (T^[t] x) ∧
    Real.log K - Real.log (T^[t] x) ≤ Real.log 2 := by
  obtain ⟨a,d⟩ := g.window b
  have v := shortcut_positive (l.trans_le b) t
  refine ⟨sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast d)),?_⟩
  have f := Real.log_le_log (by positivity : 0 < (K:ℝ))
    (show (K:ℝ) ≤ 2*(T^[t] x:ℝ) by exact_mod_cast a)
  rwa [Real.log_mul (by norm_num) (by positivity),← sub_le_iff_le_add] at f

def DateWindow (x K t : ℕ) (D : ℝ) :=
  |(t:ℝ)*scale - (Real.log x - Real.log K)| ≤ D ∧
  |(odds t x:ℝ)*(2*scale) - (Real.log x - Real.log K)| ≤ D ∧
  |((t+odds t x:ℕ):ℝ)*(2*scale/3) - (Real.log x - Real.log K)| ≤ D

theorem fit_clocks (g : ClockFit Y C x) (y : 1 ≤ Y) (w : Y ≤ K) (b : K ≤ x)
    (v : FirstBelow K x t) : DateWindow x K t ((C+1)*rootBits x) := by
  obtain ⟨a,d⟩ := log_window v (y.trans w) b
  have u := g t (fun i l => w.trans_lt (v.1 i l))
  rw [walkError] at u
  have f : |parityDrift t x * scale| ≤ |parityDrift t x| := by
    rw [abs_mul,abs_of_pos scale_pos]
    exact mul_le_of_le_one_right (abs_nonneg _) scale_small
  have p := le_abs_self (logError t x)
  have q := neg_le_abs (logError t x)
  have h := le_abs_self (parityDrift t x * scale)
  have k := neg_le_abs (parityDrift t x * scale)
  have r := abs_nonneg (parityDrift t x)
  simp only [parityDrift,logError] at u f p q h k r
  simp only [DateWindow,abs_le,Nat.cast_add]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [a,d,u,f,p,q,h,k,r,root_bits_one x,Real.log_two_lt_d9]

def AllDates (Y : ℕ) (C : ℝ) (x : ℕ) :=
  ∀ K, Y ≤ K → K ≤ x → ∃ t,
    FirstBelow K x t ∧ (∀ i < t+odds t x, K < collatzStep^[i] x) ∧
    collatzStep^[t+odds t x] x = T^[t] x ∧ DateWindow x K t (C*rootBits x)

theorem joint_clocks (ε : ℝ) (d : 0 < ε) : ∃ Y : ℕ, 1 ≤ Y ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, (((Icc 1 N).filter (fun x => ¬ AllDates Y C x)).card:ℝ) ≤ ε*N := by
  obtain ⟨Y,y,C,c,h⟩ := square_root_clock ε d
  refine ⟨Y,y,C+1,by positivity,fun N => le_trans ?_ (h N)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x r
  obtain ⟨l,u⟩ := mem_filter.mp r
  refine mem_filter.mpr ⟨l,fun f => u ?_⟩
  intro K a b
  obtain ⟨t,g⟩ := first_below ((mem_Icc.mp l).1) f a
  exact ⟨t,g,g.ordinary.1,actual_time x t,fit_clocks f y a b g⟩

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower test for the scale of the joint estimate

The first m steps on shell m have the exact centered moments of
a fair walk. Derive symmetry and the second and fourth moments
from the same two-child identity used for the stopped square.
-/

theorem child_test (f : ℝ → ℝ) (t x : ℕ) :
    f (parityDrift (t+1) x) + f (parityDrift (t+1) (x+2^t)) =
      f (parityDrift t x - 1) + f (parityDrift t x + 1) := by
  have b := odds_child t x
  have c : odds (t+1) x = odds t x + shortcutStep^[t] x % 2 := rfl
  rcases (show shortcutStep^[t] x%2=0 ∨ shortcutStep^[t] x%2=1 by omega) with v|v
  · have e : odds (t+1) (x+2^t) = odds t x + 1 := by omega
    simp only [parityDrift,e,c,v,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    congr 2 <;> ring
  have e : odds (t+1) (x+2^t) = odds t x := by omega
  simp only [parityDrift,e,c,v,Nat.cast_add,Nat.cast_one]
  rw [add_comm (f _)]
  congr 2 <;> ring

lemma depth_sum (f : ℝ → ℝ) (t : ℕ) :
    (∑ x ∈ range (2^(t+1)), f (parityDrift (t+1) x)) =
    ∑ x ∈ range (2^t), (f (parityDrift t x-1) + f (parityDrift t x+1)) := by
  rw [pow_succ 2, mul_two, sum_range_add,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [add_comm (2^t) x,child_test]

lemma depth_reflect (t : ℕ) (f : ℝ → ℝ) :
    ∑ x ∈ range (2^t), f (parityDrift t x) =
    ∑ x ∈ range (2^t), f (- parityDrift t x) := by
  induction t generalizing f with
  | zero => simp [parityDrift,odds]
  | succ t ih =>
    rw [depth_sum,depth_sum (fun z => f (-z)),ih (fun z => f (z-1)+f (z+1))]
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm (f _)]
    congr 2 <;> ring

lemma depth_second (m : ℕ) :
    ∑ x ∈ range (2^m), parityDrift m x ^ 2 = (2:ℝ)^m*m := by
  induction m with
  | zero => simp [parityDrift,odds]
  | succ m ih =>
    rw [pow_succ 2, mul_two, sum_range_add,← sum_add_distrib]
    simp_rw [show ∀ x, 2^m+x=x+2^m from fun x => add_comm _ _,drift_square]
    rw [← mul_sum,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul,pow_succ]
    push_cast
    ring

lemma depth_fourth (m : ℕ) :
    ∑ x ∈ range (2^m), parityDrift m x ^ 4 ≤ (2:ℝ)^m*(3*(m:ℝ)^2) := by
  induction m with
  | zero => simp [parityDrift,odds]
  | succ m ih =>
    rw [depth_sum (fun z => z^4)]
    simp_rw [show ∀ z : ℝ, (z-1)^4+(z+1)^4=2*z^4+12*z^2+2 from fun z => by ring]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,depth_second,
      sum_const,card_range,nsmul_eq_mul,pow_succ]
    push_cast
    linarith only [ih,show (0:ℝ) ≤ 2^m by positivity]

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower tail of fixed relative size at each dyadic scale

Use a polynomial minorant of the two tail indicators, then
reflect. The constants are chosen for a short integer certificate.
-/

noncomputable def lowerTail (A z : ℝ) : ℝ := if z ≤ -A then 1 else 0

lemma lower_poly {A m : ℝ} (a : 2*A^2 ≤ m) (q : 0 ≤ m) (z : ℝ) :
    12*m*z^2 - 6*m^2 - z^4 ≤ 36*m^2 * (lowerTail A z + lowerTail A (-z)) := by
  have g : 12*m*z^2-6*m^2-z^4 ≤ 36*m^2 := by
    linarith only [sq_nonneg (z^2-6*m),sq_nonneg m]
  unfold lowerTail
  split_ifs with h k
  · linarith only [g,sq_nonneg m]
  · linarith only [g]
  · linarith only [g]
  have j := mul_nonneg (by linarith : 0 ≤ A+z) (by linarith : 0 ≤ A-z)
  have r : 2*z^2 ≤ m := by linarith only [j,a]
  linarith only [mul_le_mul_of_nonneg_left r q,show 0 ≤ z^4 by positivity]

lemma lower_sum {A : ℝ} (q : 0 < m) (a : 2*A^2 ≤ m) :
    (2:ℝ)^m ≤ 24 * ∑ x ∈ range (2^m), lowerTail A (parityDrift m x) := by
  have w := sum_le_sum (s:=range (2^m)) fun x _ =>
    lower_poly a (Nat.cast_nonneg _) (parityDrift m x)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,depth_second,
    sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib,← depth_reflect m
      (lowerTail A)] at w
  push_cast at w
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m:ℝ)^2 by positivity)
  linarith only [w,depth_fourth m]

noncomputable def lowerStarts (A : ℝ) (m : ℕ) :=
  (sh m).filter fun x => parityDrift m x ≤ -A

theorem lower_share {A : ℝ} (q : 0 < m) (a : 2*A^2 ≤ m) :
    2^m ≤ 24 * (lowerStarts A m).card := by
  have l : ∑ x ∈ range (2^m), lowerTail A (parityDrift m x) =
      ((lowerStarts A m).card:ℝ) := by
    rw [← show ∑ x ∈ sh m, lowerTail A (parityDrift m x) =
        ∑ x ∈ range (2^m), lowerTail A (parityDrift m x) by
      rw [sh,sum_Ico_eq_sum_range,pow_succ,mul_two,Nat.add_sub_cancel_left]
      exact sum_congr rfl fun x _ => by rw [add_comm,drift_translate le_rfl]]
    simp [lowerTail,lowerStarts]
  have w := lower_sum q a
  rw [l] at w
  exact_mod_cast w

end CollatzConjecture.Ceiling.SquareRootClock

namespace CollatzConjecture.Ceiling.SquareRootClock
open Finset Filter Topology InvariantDensity TaoDensity NeighbourSlopeWalk
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower bound for all three clocks on the same starts

Take a shell of index 2m. The drift date for dropping from 4^m
to 3^m is exactly 2m in shortcut time, m in odd steps and 3m
in ordinary time. Starting farther up the shell only moves
the drift dates later. At least 1/24 of the shell arrives early
by order sqrt m in all three counts.
-/

lemma shortcut_floor (x i j : ℕ) :
    T^[i] x ≤ 2^j * T^[i+j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',pow_succ,mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (step_floor _))

lemma low_shortcut (b : 3 ≤ a) : 2^a * 3 ≤ 3^a := by
  induction a, b using Nat.le_induction with
  | base => decide
  | succ i _ ih =>
    rw [pow_succ,pow_succ]
    omega

lemma early_below (b : 3 ≤ a) (d : x ∈ sh (2*m))
    (p : odds (2*m) x + a ≤ m) : T^[2*m-a] x ≤ 3^m := by
  have v := (shortcut_affine_bounds x (2*m)).2
  have z := (mem_Ico.mp d).2
  rw [pow_succ] at z
  have h : T^[2*m] x ≤ 3^odds (2*m) x * 3 := by
    refine Nat.le_of_mul_le_mul_left (v.trans ?_) (Nat.two_pow_pos _)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have f := shortcut_floor x (2*m-a) a
  rw [Nat.sub_add_cancel (by omega)] at f
  refine f.trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (low_shortcut b)).trans
    ((pow_add 3 (odds (2*m) x) a).symm.trans_le (Nat.pow_le_pow_right (by decide) p))

def ArrivesEarly (m a x : ℕ) :=
  ∃ t, FirstBelow (3^m) x t ∧
  (∀ i < t+odds t x, 3^m < collatzStep^[i] x) ∧ collatzStep^[t+odds t x] x ≤ 3^m ∧
  t+a ≤ 2*m ∧ odds t x + a ≤ m ∧ t+odds t x + 2*a ≤ 3*m

lemma early_start (b : 3 ≤ a) (u : x ∈ lowerStarts (2*(a:ℝ)) (2*m)) :
    ArrivesEarly m a x := by
  obtain ⟨d,r⟩ := mem_filter.mp u
  rw [parityDrift] at r
  push_cast at r
  have p : odds (2*m) x + a ≤ m := by
    exact_mod_cast (show (odds (2*m) x:ℝ) + a ≤ m by linarith only [r])
  have e := early_below b d p
  have w : ∃ t, T^[t] x ≤ 3^m := ⟨_,e⟩
  have l := Nat.find_min' w e
  have h : FirstBelow (3^m) x (Nat.find w) :=
    ⟨fun i q => lt_of_not_ge (Nat.find_min w q),Nat.find_spec w⟩
  have j := count_add (Nat.find w) (2*m-Nat.find w) x
  rw [Nat.add_sub_of_le (by omega)] at j
  exact ⟨_,h,h.ordinary.1,h.ordinary.2,by omega,by omega,by omega⟩

theorem sharp_share (b : 3 ≤ a) (v : 4*a^2 ≤ m) :
    2^(2*m) ≤ 24 * ((sh (2*m)).filter (ArrivesEarly m a)).card := by
  have c := lower_share (m:=2*m) (A:=2*(a:ℝ)) (by nlinarith) (by
    have d := Nat.cast_le (α:=ℝ) |>.mpr v
    push_cast at d ⊢
    linarith only [d])
  exact c.trans (Nat.mul_le_mul_left _ (card_le_card (fun _ u =>
    mem_filter.mpr ⟨(mem_filter.mp u).1,early_start b u⟩)))

end CollatzConjecture.Ceiling.SquareRootClock
