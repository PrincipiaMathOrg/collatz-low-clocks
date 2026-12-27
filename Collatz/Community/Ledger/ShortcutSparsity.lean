import Collatz.Community.Ledger.SquareRootClock
import Collatz.Community.Ledger.MaximalOccupation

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
# Sparse shortcut visits and uniform estimates for trit tables on positive integers

Uses the community shortcut odd-count moment, NeighbourSlopeWalk,
the shortcut bounds in SquareRootClock, and the proof of integer
weights via UniformTraceFloor, UniformFirstWeight and MaximalOccupation.
Compare Eric Hou n-470c81cb72 on the entropy exponent. The count here
uses a single fixed date for both the rare event and the push of every
remaining member of a set. No restriction on the time since a first hit.

* orbit_twentieth and cycles_twentieth. In [0,2^(20n)) there are at
  most 1701 * 524272^n distinct states of any single shortcut trajectory.
  The same bound holds for all periodic shortcut points TOGETHER.
  More generally, ThinPath.count allows a forward-closed set whose
  finite subsets lose at most one element when advanced one step.
* every_depth and depth_bracket. The highest value of h k y over
  all positive trit depths is within an absolute factor of its
  limit at y. The factor uses the community trit floor.
* trit_selection. For independent choices of depth k(y)>=1, the sum
  of min(1,h k(y) y / y) over any subset of this same interval
  is O(524272^n), uniformly in n and all depth choices. This holds
  for positive even and odd targets, including repeated cycles.
  On nonperiodic targets there is no need to clip.
* shallow_zero. At depth k even all odd positions y^19 <= k^20
  within the first ternary period have a total capped square o(k).
  The strict numerical slack 524272 < 2^19 is used here.

These estimates concern counts and sums. A sparse trajectory or
a sequence of high individual trit values is still possible.
Neither open Collatz step is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S A : Finset ℕ} {P : ℕ → Prop} {k d b h : ℕ}

/-!
## A tail at the exponent 1/20

The rational tilt 17/10 and slope 429/680 are chosen so that
both the moment estimate and the comparison with the output
threshold reduce to fixed integer inequalities.
-/

theorem rare_twenty (a : S ⊆ range (2^(20*n)))
    (p : ∀ x ∈ S, 429*n < 34*(shortcutOddCount (20*n) x+14)) :
    S.card ≤ 1700*524272^n := by
  let r : ℝ := 17/10
  have g : 1 ≤ r := by norm_num [r]
  let m := (429*n+33)/34
  have z : ((S.card:ℝ))*r^m ≤ (1+r)^(20*n)*r^14 := by
    calc
      _ = ∑ _x ∈ S, r^m := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, r^(shortcutOddCount (20*n) x+14) := by
        refine sum_le_sum fun x h => pow_le_pow_right₀ g ?_
        have := p x h
        unfold m
        omega
      _ ≤ ∑ x ∈ range (2^(20*n)*1), r^(shortcutOddCount (20*n) x+14) :=
        sum_le_sum_of_subset_of_nonneg (by simpa only [mul_one] using a)
          fun _ _ _ => by unfold r; positivity
      _ = _ := by
        simp_rw [pow_add]
        rw [← sum_mul,sum_shortcutOddCount_pow_dyadic,one_smul]
  have c : (1+r)^(20*n) ≤ 524272^n * r^m := by
    have b : (1+r)^680 ≤ 524272^34 * r^429 := by
      rw [show 1+r=27/10 by norm_num [r], show r=17/10 from rfl,
        div_pow,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (show (27:ℕ)^680*10^429 ≤ 524272^34*17^429*10^680 by decide +kernel)
    have w := pow_le_pow_left₀ (by unfold r;positivity) b n
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at w
    by_contra! h
    have v := pow_lt_pow_left₀ h (by unfold r; positivity) (by decide : (34:ℕ) ≠ 0)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
      show n*34 = 34*n by omega, show 20*n*34 = 680*n by omega] at v
    exact v.not_ge (w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ g (by unfold m;omega)) (by positivity)))
  have u := z.trans (mul_le_mul_of_nonneg_right c (by unfold r; positivity))
  have v : r^14 ≤ 1700 := by norm_num [r]
  have b : (S.card:ℝ) ≤ 1700*524272^n := by
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le g) m)
    refine u.trans ?_
    rw [mul_comm _ (r^14),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right v (by positivity)) (by unfold r; positivity)
  exact_mod_cast b

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S A : Finset ℕ} {P : ℕ → Prop} {k d b h : ℕ}

set_option exponentiation.threshold 800 in
lemma drops_twenty (l : x < 2^(20*(n+1)))
    (e : 34*(shortcutOddCount (20*(n+1)) x+14) ≤ 429*(n+1)) :
    T^[20*(n+1)] x < 2^(20*n) := by
  let t := 20*(n+1)
  let j := odds t x
  have b : 680*(j+14) ≤ 429*t := by unfold j t; rw [odds_count]; omega
  have v : 3^(j+14) ≤ 2^t := by
    have d := Nat.pow_le_pow_left (show 3^429 ≤ (2:ℕ)^680 by decide +kernel) t
    rw [← pow_mul,← pow_mul,mul_comm 680] at d
    by_contra! h
    have a := Nat.pow_lt_pow_left h (by decide : 680 ≠ 0)
    rw [← pow_mul,← pow_mul,mul_comm (j+14)] at a
    exact a.not_ge ((Nat.pow_le_pow_right (by decide) b).trans d)
  have f : T^[t] x < 3^j * 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^t))
    refine (SquareRootClock.shortcut_affine_bounds x t).2.trans_lt ?_
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (show x+2^t < 2^t*2 by unfold t; omega) (by positivity)
  have g : 3^j*2*2^20 ≤ 2^(20*n)*2^20 := by
    rw [mul_assoc, ← pow_add]
    rw [pow_add,show t=20*n+20 by unfold t;omega] at v
    exact (Nat.mul_le_mul_left _ (by decide : (2:ℕ)*2^20 ≤ 3^14)).trans v
  exact f.trans_le (Nat.le_of_mul_le_mul_right g (by positivity))

structure ThinPath (P : ℕ → Prop) : Prop where
  forward : ∀ y, P y → P (T y)
  loss : ∀ A : Finset ℕ, (∀ y ∈ A, P y) → A.card ≤ (A.image T).card + 1

lemma ThinPath.advance (p : ThinPath P) (a : ∀ y ∈ A, P y) (t : ℕ) :
    A.card ≤ (A.image (T^[t])).card + t ∧ ∀ y ∈ A.image (T^[t]), P y := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Function.iterate_succ',← image_image]
    have := p.loss _ ih.2
    refine ⟨by omega,?_⟩
    intro y m
    obtain ⟨x,l,rfl⟩ := mem_image.mp m
    exact p.forward x (ih.2 x l)

theorem ThinPath.count (p : ThinPath P) (n : ℕ) (u : S ⊆ range (2^(20*n)))
    (s : ∀ y ∈ S, P y) : S.card ≤ 1701*524272^n := by
  induction n generalizing S with
  | zero =>
    have := card_le_card u
    rw [card_range,mul_zero,pow_zero] at this
    norm_num
    omega
  | succ n ih =>
    let Q (x : ℕ) := 429*(n+1) < 34*(shortcutOddCount (20*(n+1)) x+14)
    let B := S.filter fun x => ¬Q x
    have h := rare_twenty ((filter_subset Q S).trans u) (fun _ m => (mem_filter.mp m).2)
    have v := p.advance (A:=B) (fun y m => s y (mem_filter.mp m).1) (20*(n+1))
    have w := ih (S:=B.image (T^[20*(n+1)])) (by
      intro y m
      obtain ⟨z,l,rfl⟩ := mem_image.mp m
      obtain ⟨g,f⟩ := mem_filter.mp l
      exact mem_range.mpr (drops_twenty (mem_range.mp (u g)) (le_of_not_gt f))) v.2
    have a : (S.filter Q).card+B.card = S.card := card_filter_add_card_filter_not ..
    have z : n < 524272^n :=
      (Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_left (by decide) n)
    have t : 524272^(n+1) = 524272^n*524272 := pow_succ _ _
    rw [t] at h ⊢
    have := v.1
    omega

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S A : Finset ℕ} {P : ℕ → Prop} {k d b h : ℕ}

/-!
## A single shortcut trajectory and all periodic points together

The latter set is genuinely injective. For a single trajectory
delete its last first visit before advancing a finite set.
-/

noncomputable def shortcutDate (x y : ℕ) :=
  if v : ∃ t, T^[t] x = y then Nat.find v else 0

lemma shortcutDate_eq (u : Arrive y x) : T^[shortcutDate x y] x = y := by
  unfold Arrive at u
  rw [shortcutDate,dite_eq_left u]
  exact Nat.find_spec u

lemma shortcutDate_strict (p : Arrive y x) (q : j ≤ shortcutDate x y)
    (l : i < j) : T^[i] x ≠ T^[j] x := by
  intro b
  let d := shortcutDate x y
  have v : j ≤ d := q
  have a : T^[d-j+i] x = y := by
    rw [Function.iterate_add_apply,b,← Function.iterate_add_apply,Nat.sub_add_cancel v]
    exact shortcutDate_eq p
  have e : d ≤ d-j+i := by
    unfold d at a ⊢
    unfold Arrive at p
    rw [shortcutDate,dite_eq_left p] at a ⊢
    exact Nat.find_min' p a
  omega

lemma dated_injective (p : Arrive y x) (q : i ≤ shortcutDate x y)
    (r : j ≤ shortcutDate x y) (e : T^[i] x = T^[j] x) : i = j := by
  rcases lt_trichotomy i j with u|u|u
  · exact (shortcutDate_strict p r u e).elim
  · exact u
  exact (shortcutDate_strict p q u e.symm).elim

lemma shortcut_loss (p : ∀ y ∈ S, Arrive y x) :
    S.card ≤ (S.image T).card + 1 := by
  rcases S.eq_empty_or_nonempty with u|u
  · simp [u]
  obtain ⟨y,h,v⟩ := exists_max_image S (shortcutDate x) u
  have a (z : ℕ) (g : z ∈ S.erase y) : shortcutDate x z + 1 ≤ shortcutDate x y := by
    obtain ⟨k,b⟩ := mem_erase.mp g
    have d : shortcutDate x z ≠ shortcutDate x y := fun w =>
      k ((shortcutDate_eq (p z b)).symm.trans ((congrArg (fun i => T^[i] x) w).trans
        (shortcutDate_eq (p y h))))
    exact lt_of_le_of_ne (v z b) d
  have b : (S.erase y).card ≤ (S.image T).card := by
    refine card_le_card_of_injOn T (fun z r => mem_image.mpr
      ⟨z,mem_of_mem_erase r,rfl⟩) ?_
    intro z g w l e
    have vz := shortcutDate_eq (p z (mem_of_mem_erase g))
    have vw := shortcutDate_eq (p w (mem_of_mem_erase l))
    have t : shortcutDate x z + 1 = shortcutDate x w + 1 := by
      apply dated_injective (p y h) (a z g) (a w l)
      rwa [Function.iterate_succ_apply',Function.iterate_succ_apply',vz,vw]
    rw [← vz,← vw,show shortcutDate x z = shortcutDate x w by omega]
  rw [card_erase_of_mem h] at b
  omega

theorem thin_orbit (x : ℕ) : ThinPath (fun y => Arrive y x) := by
  refine ⟨?_,fun _ a => shortcut_loss a⟩
  rintro y ⟨i,rfl⟩
  exact ⟨i+1,Function.iterate_succ_apply' ..⟩

def Returns (x : ℕ) := Arrive x (T x)

lemma returns_iff (x : ℕ) : Returns x ↔ ∃ p, 0 < p ∧ T^[p] x = x := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i+1,by omega,by rw [Function.iterate_succ_apply,e]⟩
  rintro ⟨_|p,h,e⟩
  · omega
  exact ⟨p,by rwa [Function.iterate_succ_apply] at e⟩

lemma returns_inj (a : Returns x) (b : Returns y) (e : T x = T y) : x = y := by
  obtain ⟨i,h,u⟩ := (returns_iff x).mp a
  obtain ⟨j,g,v⟩ := (returns_iff y).mp b
  have p : Function.IsPeriodicPt T i x := u
  have q : Function.IsPeriodicPt T j y := v
  have c := (p.mul_const j).eq
  have d := (q.mul_const i).eq
  rw [Nat.mul_comm j i] at d
  obtain ⟨l,r⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos h g).ne'
  have f : T^[i*j] x = T^[i*j] y := by
    rw [r,Function.iterate_succ_apply,Function.iterate_succ_apply,e]
  exact c.symm.trans (f.trans d)

theorem thin_cycles : ThinPath Returns := by
  constructor
  · intro y h
    obtain ⟨i,q,e⟩ := (returns_iff y).mp h
    refine (returns_iff _).mpr ⟨i,q,?_⟩
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',e]
  intro A h
  have p : Set.InjOn T A := fun _ a _ b e => returns_inj (h _ a) (h _ b) e
  rw [card_image_of_injOn p]
  omega

theorem orbit_twentieth (x n : ℕ) :
    ((range (2^(20*n))).filter fun y => Arrive y x).card ≤ 1701*524272^n :=
  (thin_orbit x).count n (filter_subset ..) fun _ m => (mem_filter.mp m).2

theorem cycles_twentieth (n : ℕ) :
    ((range (2^(20*n))).filter Returns).card ≤ 1701*524272^n :=
  thin_cycles.count n (filter_subset ..) fun _ m => (mem_filter.mp m).2

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A ceiling at every trit depth, including periodic integers

Use the positive trace as a supersolution. The even term
does not lower the trit depth, but its coefficient is a half.
Its possible excess disappears by repeated doubling.
-/

variable {c : ℝ}

lemma single_trace_limit (x : ℕ) : Tendsto (fun n => h (n+1) x) atTop (𝓝 (traceValue x)) := by
  rcases Nat.eq_zero_or_pos x with rfl|a
  · simp [h_three _ _ (dvd_zero 3),traceValue]
  exact (positive_integer_trace x a).comp (tendsto_add_atTop_nat 1)

lemma trace_rule (x : ℕ) :
    traceValue x = 1/2*traceValue (2*x) +
      if x%3=2 then 3/2*traceValue (inputAt x) else 0 := by
  have t := (single_trace_limit x).comp (tendsto_add_atTop_nat 1)
  have f := ((single_trace_limit (2*x)).comp (tendsto_add_atTop_nat 1)).const_mul (1/2:ℝ)
  by_cases a : x%3=2
  · rw [ite_eq_left a]
    refine tendsto_nhds_unique t ((f.add ((single_trace_limit (inputAt x)).const_mul (3/2:ℝ))).congr ?_)
    intro i
    simp only [Function.comp_apply,trit_step (i+1) x,a,ite_true]
  rw [ite_eq_right a,add_zero]
  refine tendsto_nhds_unique t (f.congr ?_)
  intro i
  simp only [Function.comp_apply,trit_step (i+1) x,ite_eq_right a,add_zero]

lemma integer_nonneg (x : ℕ) : 0 ≤ traceValue x :=
  mul_nonneg (root_nonneg _) (Nat.cast_nonneg _)

lemma trit_control (p : TraceFloor c)
    (q : ∀ x, c*h n x ≤ 2*traceValue x) (y : ℕ) :
    c*h (n+1) y ≤ 2*traceValue y := by
  have b (j z : ℕ) : c*h (n+1) z - 2*traceValue z ≤ (1/2:ℝ)^j*(c*3^(n+1)) := by
    induction j generalizing z with
    | zero =>
      rw [pow_zero,one_mul]
      exact (sub_le_self _ (mul_nonneg (by norm_num) (integer_nonneg z))).trans
        (mul_le_mul_of_nonneg_left (h_le _ _) p.1.le)
    | succ j ih =>
      rw [trit_step n z,trace_rule z,pow_succ',mul_assoc]
      by_cases a : z%3=2
      · rw [ite_eq_left a,ite_eq_left a]
        linarith only [ih (2*z),q (inputAt z)]
      rw [ite_eq_right a,ite_eq_right a]
      linarith only [ih (2*z)]
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (c*3^(n+1))
  rw [zero_mul] at g
  exact sub_nonpos.mp (ge_of_tendsto' g fun j => b j y)

theorem every_depth (p : TraceFloor c) (k y : ℕ) :
    c*h (k+1) y ≤ 2*traceValue y := by
  induction k generalizing y with
  | zero =>
    by_cases a : 3 ∣ y
    · rw [h_three _ _ a,mul_zero]
      exact mul_nonneg (by norm_num) (integer_nonneg _)
    have v := mul_le_mul_of_nonneg_left (SquareRootClock.trit_peak 1 y) p.1.le
    rw [pow_one] at v
    exact v.trans (by linarith only [p.2 y a])
  | succ k ih => exact trit_control p ih y

theorem depth_bracket (p : TraceFloor c) (y : ℕ) :
    traceValue y ≤ ⨆ k : ℕ, h (k+1) y ∧
    (⨆ k : ℕ, h (k+1) y) ≤ 2*traceValue y/c := by
  have h (k : ℕ) : TaoDensity.h (k+1) y ≤ 2*traceValue y/c :=
    (le_div_iff₀' p.1).mpr (every_depth p k y)
  exact ⟨le_of_tendsto (single_trace_limit y) (Eventually.of_forall fun k =>
    le_ciSup (f:=fun i => TaoDensity.h (i+1) y) ⟨_,Set.forall_mem_range.mpr h⟩ k),ciSup_le h⟩

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def hRow (k y : ℕ) := h k y / y

lemma h_row_nn (k y : ℕ) : 0 ≤ hRow k y :=
  div_nonneg (h_nonneg _ _) (Nat.cast_nonneg _)

noncomputable def clippedEntry (k y : ℕ) :=
  if Odd y then (min 1 (hRow k y))^2 else 0

lemma entry_range (k y : ℕ) : 0 ≤ clippedEntry k y ∧ clippedEntry k y ≤ 1 := by
  rw [clippedEntry]
  split
  · have c := le_min zero_le_one (h_row_nn k y)
    exact ⟨sq_nonneg _,pow_le_one₀ c (min_le_left ..)⟩
  norm_num

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S A : Finset ℕ} {P : ℕ → Prop} {k d b h : ℕ}

variable {f : ℕ → ℕ} {c : ℝ}

/-!
## A bound on the sum of first-visit weights

Even targets, all original positive starts, time zero and
periodic targets are included.
-/

theorem initial_visit_sum (n N : ℕ) (u : S ⊆ range (2^(20*n))) :
    ∑ y ∈ S, initialMean N (firstWeight y) ≤ 1701*(524272:ℝ)^n := by
  rcases Nat.eq_zero_or_pos N with rfl|a
  · simp [initialMean]
  have z (x : ℕ) : ∑ y ∈ S, firstWeight y x ≤ 1701*(524272:ℝ)^n := by
    let B := S.filter fun y => Arrive y x
    have d := (thin_orbit x).count (S:=B) n ((filter_subset _ S).trans u) (fun _ m => (mem_filter.mp m).2)
    calc
      _ = ∑ y ∈ B, firstWeight y x := by
        unfold B
        rw [sum_filter]
        exact sum_congr rfl fun y _ => by
          by_cases h : Arrive y x
          · rw [ite_eq_left h]
          rw [ite_eq_right h,firstWeight,dite_eq_right h]
      _ ≤ ∑ _y ∈ B, (1:ℝ) := sum_le_sum fun y _ => (first_range y x).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast d
  simp only [initialMean,← sum_div]
  rw [sum_comm,div_le_iff₀ (by positivity)]
  have g := sum_le_sum (s:=Icc 1 N) (fun x _ => z x)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show N+1-1=N by omega,mul_comm (N:ℝ)] at g
  exact g

theorem hit_trace_sum (n : ℕ) (u : S ⊆ range (2^(20*n))) (a : ∀ y ∈ S, 0 < y) :
    ∑ y ∈ S, hitTrace y ≤ scale * (1701*(524272:ℝ)^n) := by
  apply le_of_tendsto
    (tendsto_finsetSum (f:=fun y N => scale * initialMean N (firstWeight y)) S (fun y m => initial_first_limit (a y m)))
  exact Eventually.of_forall fun N => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (initial_visit_sum n N u) scale_pos.le

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S A : Finset ℕ} {P : ℕ → Prop} {k d b h : ℕ}

variable {f : ℕ → ℕ} {c : ℝ}

/-!
## A bound for the clipped mass of any selection of trit depths

The coordinates may be chosen at different depths and need
not lie in the first ternary period. The transient part can
be estimated even before clipping.
-/

theorem trit_transient (p : TraceFloor c) (k y : ℕ) (u : ¬Returns y) :
    c*hRow (k+1) y ≤ 2*hitTrace y := by
  have v : 0 < y := by
    by_contra! h
    obtain rfl : y = 0 := by omega
    exact u ⟨0,rfl⟩
  have a := every_depth p k y
  rw [traceValue] at a
  rw [hitTrace,away_gap u,one_mul,hRow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rwa [mul_assoc (2:ℝ)]

lemma trit_column (p : TraceFloor c) (n : ℕ) (u : S ⊆ range (2^(20*n)))
    (s : ∀ y ∈ S, ¬Returns y) (f : ℕ → ℕ) :
    c*(∑ y ∈ S, hRow (f y+1) y) ≤ 2*(scale*(1701*(524272:ℝ)^n)) := by
  have a : ∀ y ∈ S, 0 < y := by
    intro y m
    by_contra! h
    obtain rfl : y = 0 := by omega
    exact s _ m ⟨0,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_trace_sum n u a) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun y m => trit_transient p _ y (s _ m)

theorem trit_selection :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ range (2^(20*n)) →
      ∀ f : ℕ → ℕ, ∑ y ∈ S, min 1 (hRow (f y+1) y) ≤ B*(524272:ℝ)^n := by
  obtain ⟨c,p⟩ := floor_exists
  have h := p.1
  have s := scale_pos
  refine ⟨1701 + 2*scale*1701/c,by positivity,fun n S u f => ?_⟩
  rw [← sum_filter_add_sum_filter_not S Returns,add_mul]
  refine add_le_add ?_ ?_
  · have g := thin_cycles.count (S:=S.filter Returns) n ((filter_subset ..).trans u)
      fun _ l => (mem_filter.mp l).2
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => min_le_left ..) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast g
  have d := trit_column p n (S:=S.filter fun y => ¬Returns y) ((filter_subset ..).trans u)
      (fun _ m => (mem_filter.mp m).2) f
  refine le_trans (sum_le_sum (g:=fun y => hRow (f y+1) y) fun _ _ => min_le_right ..) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h]
  linarith only [d]

theorem square_selection :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ range (2^(20*n)) →
      ∀ f : ℕ → ℕ, ∑ y ∈ S, clippedEntry (f y+1) y ≤ B*(524272:ℝ)^n := by
  obtain ⟨B,h,d⟩ := trit_selection
  refine ⟨B,h,fun n S u f => le_trans ?_ (d n S u f)⟩
  refine sum_le_sum fun y _ => ?_
  have p := le_min zero_le_one (h_row_nn (f y+1) y)
  rw [clippedEntry]
  split
  · rw [sq]
    exact mul_le_of_le_one_left p (min_le_left ..)
  exact p

end CollatzConjecture.Ceiling.ShortcutSparsity

namespace CollatzConjecture.Ceiling.ShortcutSparsity
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace UniformFirstWeight MaximalOccupation
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S A : Finset ℕ} {P : ℕ → Prop} {k d b h : ℕ}

variable {f : ℕ → ℕ} {c : ℝ}

/-!
## A critical lower cut for the square

For k trits, discard even the first floor(k^(20/19))
positions. The strict slack in the integer base matters here.
-/

def bandNumber (k : ℕ) := Nat.log 2 k/19

lemma band_top (q : y^19 ≤ k^20) : y < 2^(20*(bandNumber k+1)) := by
  have h : k < 2^(19*(bandNumber k+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold bandNumber;omega))
  have t := q.trans_lt (Nat.pow_lt_pow_left h (by decide : 20 ≠ 0))
  rw [← pow_mul,show 19*(bandNumber k+1)*20=20*(bandNumber k+1)*19 by omega,
    pow_mul] at t
  exact lt_of_not_ge (fun e => t.not_ge (Nat.pow_le_pow_left e _))

lemma band_bottom (q : 0 < k) : 524288^bandNumber k ≤ k := by
  rw [show (524288:ℕ) = 2^19 by decide, ← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by unfold bandNumber;omega)).trans
    (Nat.pow_log_le_self _ q.ne')

theorem band_grows : Tendsto bandNumber atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^(19*n))] with k l
  have a : 19*n ≤ Nat.log 2 k :=
    Nat.le_log_of_pow_le (by decide) l
  unfold bandNumber
  omega

noncomputable def shallowSquare (k : ℕ) :=
  (k⁻¹:ℝ)*∑ y ∈ (range (3^k)).filter (fun y => y^19 ≤ k^20), clippedEntry k y

lemma shallow_bounds (v : 0 < k) : 0 ≤ shallowSquare k :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => (entry_range ..).1)

theorem shallow_zero : Tendsto shallowSquare atTop (𝓝 0) := by
  obtain ⟨B,h,a⟩ := square_selection
  have r := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 524272/524288) (by norm_num)).comp band_grows).const_mul
      (B*524272)
  rw [mul_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    ((eventually_gt_atTop 0).mono fun _ q => shallow_bounds q) ?_
  filter_upwards [eventually_gt_atTop 0] with k q
  let S := (range (3^k)).filter (fun y => y^19 ≤ k^20)
  have f := a (bandNumber k+1) S
    (fun _ m => mem_range.mpr (band_top (mem_filter.mp m).2)) (fun _ => k-1)
  simp only [Nat.sub_add_cancel q] at f
  have g : (524288:ℝ)^bandNumber k ≤ (k:ℝ) := by exact_mod_cast band_bottom q
  simp only [shallowSquare,Function.comp_apply,div_pow,← mul_div_assoc,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right f (by positivity : 0 ≤ (k:ℝ))).trans ?_
  rw [pow_succ,mul_comm _ (524272:ℝ),← mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) g

end CollatzConjecture.Ceiling.ShortcutSparsity
