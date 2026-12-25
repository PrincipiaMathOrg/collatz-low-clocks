import Collatz.Community.Ledger.IntegerEntryTrace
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
# The first-visit product on actual starts, uniformly in every positive target

Use the shortcut T, with time zero allowed. Stop immediately before
the first visit to y. Multiply 3x/(3x+1) over earlier odd x, retaining
the empty product on an immediate hit and assigning zero on a miss.

* entry_bracket: for any compatible test, the scaled limiting average
  at first entry exceeds a low correction by at most highLoss K.
* hit_bracket: the correction for y is rootValue y times lapGap y.
  Off periodic targets lapGap is exactly one.
* initial_uniform: the low correction approximates the true scaled
  average of compatible tests over all starts through N. For any
  tolerance, one L works whenever N ≥ L (K+1).
* uniform_first_weight: for first visits the tolerance works for
  every positive y at once, with no bound at all on y.
* uniform_nonperiodic: for these targets it gives the trace itself.

The uniform error is absolute. A positive fixed trace or a large sample
agreement is not an upper estimate as y grows. These proofs use the
community density, before-low and clock estimates.
-/

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A finite portion of the path between successive low entries

The harmonic potential itself need not be summable. We only
test it against the excess on paths with a bounded time to
the next low entry. This makes the test finitely supported.
-/

def Soon (K n x : ℕ) := ∃ i ≤ n, T^[i] x ≤ K

def Compatible (K : ℕ) (g : ℕ → ℝ) :=
  g 0 = 0 ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x, g x ≤ g (entry K x)) ∧
  ∀ x > K, g x = factor x * g (T x)

noncomputable def excessCut (K n : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  if Soon K n x then g (entry K x)-g x else 0

variable {g : ℕ → ℝ}

lemma soon_next (a : K < x) (q : Soon K n x) : Soon K n (T x) := by
  obtain ⟨_|i,t,e⟩ := q
  · exact (a.not_ge e).elim
  exact ⟨i,by omega,by rwa [← Function.iterate_succ_apply]⟩

lemma soon_bound (q : Soon K n x) : x ≤ 2^n*K := by
  obtain ⟨i,l,e⟩ := q
  exact (lower_clock x i).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) e)

lemma cut_off (g : ℕ → ℝ) (v : 2^n*K+1 ≤ x) : excessCut K n g x = 0 :=
  ite_eq_right (fun p => (Nat.not_succ_le_self _) (v.trans (soon_bound p)))

lemma cut_pos (p : Compatible K g) (n x : ℕ) : 0 ≤ excessCut K n g x := by
  unfold excessCut
  split
  · exact sub_nonneg.mpr (p.2.2.1 _)
  exact le_rfl

lemma cut_converges (p : Compatible K g) (x : ℕ) :
    ∀ᶠ n in atTop, excessCut K n g x = g (entry K x)-g x := by
  by_cases a : ∃ t, T^[t] x ≤ K
  · obtain ⟨t,h⟩ := a
    filter_upwards [eventually_ge_atTop t] with n q
    exact ite_eq_left (show Soon K n x from ⟨t,q,h⟩)
  have f : g (entry K x) = 0 := by rw [entry,dite_eq_right a,p.1]
  have e : g x = 0 := le_antisymm ((p.2.2.1 _).trans f.le) (p.2.1 _).1
  exact Eventually.of_forall fun n => by simp [excessCut,e,f]

lemma cut_low (g : ℕ → ℝ) (l : x ≤ K) (n : ℕ) : excessCut K n g x = 0 := by
  simp [excessCut,immediate l]

noncomputable def readExcess (K n : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  (excessCut K n g x - factor x * excessCut K n g (T x))*rootValue x

lemma read_high (p : Compatible K g) (a : K < x) (n : ℕ) :
    readExcess K n g x ≤ g (entry K (T x))*traceCost x := by
  by_cases t : Soon K n x
  · rw [readExcess,excessCut,excessCut,ite_eq_left t,ite_eq_left (soon_next a t),
      entry_above a,p.2.2.2 _ a,cost_eq,paid]
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_nonneg (p.2.1 _).1 (cost_nonneg _))
  rw [readExcess,excessCut,ite_eq_right t,zero_sub]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (factor_pos _).le (cut_pos p n _))) (root_nonneg _)

lemma read_all_zero (K n : ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ range (2*(2^n*K+1)), readExcess K n g x = 0 := by
  let B := excessCut K n g
  have t := read_root (N:=2^n*K+1) (B:=B) (fun _ q => cut_off g q)
  rw [← sub_eq_zero,← sum_sub_distrib] at t
  rw [← neg_zero,← t,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [cost_eq,paid,readExcess]
  unfold B
  ring

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A uniform sandwich for compatible tests at a first entry

For a compatible test the root pairing underestimates the
average. The error is at most the high loss, with no factor
depending on the test or number of low vertices.
-/

variable {g : ℕ → ℝ} {π : ℕ → ℕ → ℝ}

noncomputable def lowCharge (K : ℕ) (g : ℕ → ℝ) :=
  ∑ x ∈ range (K+1), (g x-factor x*g (T x))*rootValue x

noncomputable def entryLoss (K : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  g (entry K (T x))*traceCost x

noncomputable def lawRead (π : ℕ → ℕ → ℝ) (K : ℕ) (g : ℕ → ℝ) :=
  ∑ y ∈ range (K+1), g y * π K y

lemma loss_lower (p : Compatible K g) (x : ℕ) : 0 ≤ entryLoss K g x :=
  mul_nonneg (p.2.1 _).1 (cost_nonneg _)

lemma loss_upper (p : Compatible K g) (x : ℕ) : entryLoss K g x ≤ traceCost x :=
  mul_le_of_le_one_left (cost_nonneg _) (p.2.1 _).2

lemma loss_sum (p : Compatible K g) : Summable (entryLoss K g) :=
  Summable.of_nonneg_of_le (loss_lower p) (loss_upper p) trace_cost_sum

lemma choose_cut (p : Compatible K g) : ∃ n,
    lowCharge K g + ∑ x ∈ range (K+1), traceEdge K g x =
      ∑ x ∈ range (K+1), (entryLoss K g x-readExcess K n g x) := by
  obtain ⟨n,h⟩ := ((eventually_all_finset (range (K+1))).mpr
    (fun x _ => cut_converges p (T x))).exists
  refine ⟨n,?_⟩
  rw [lowCharge,← sum_add_distrib]
  refine sum_congr rfl fun x u => ?_
  have l := Nat.le_of_lt_succ (mem_range.mp u)
  rw [readExcess,h x u,cut_low g l,entryLoss,traceEdge,immediate l,cost_eq,paid]
  ring

lemma low_is_smaller (p : Compatible K g) :
    lowCharge K g + ∑ x ∈ range (K+1), traceEdge K g x ≤ sampleTrace K g := by
  obtain ⟨n,e⟩ := choose_cut p
  let M := 2*(2^n*K+1)
  have f : K+1 ≤ M := by
    have := Nat.le_mul_of_pos_left K (by positivity : 0 < 2^n)
    unfold M
    omega
  rw [e]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono f) ?_) ?_
  · intro x _ v
    exact sub_nonneg.mpr (read_high p (not_le.mp (fun h => v (mem_range.mpr
      (Nat.lt_succ_of_le h)))) _)
  rw [sum_sub_distrib,read_all_zero,sub_zero]
  exact (loss_sum p).sum_le_tsum _ (fun x _ => loss_lower p x)

lemma low_is_close (p : Compatible K g) :
    sampleTrace K g ≤ highLoss K +
      (lowCharge K g + ∑ x ∈ range (K+1), traceEdge K g x) := by
  obtain ⟨n,e⟩ := choose_cut p
  have t := (trace_cost_sum.sub (loss_sum p)).sum_le_tsum (range (K+1))
    (fun x _ => sub_nonneg.mpr (loss_upper p x))
  rw [sum_sub_distrib,trace_cost_sum.tsum_sub (loss_sum p)] at t
  have f : ∑ x ∈ range (K+1), readExcess K n g x ≤ 0 := by
    refine sum_nonpos fun x u => ?_
    have l := Nat.le_of_lt_succ (mem_range.mp u)
    rw [readExcess,cut_low g l,zero_sub]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (factor_pos _).le (cut_pos p n _))) (root_nonneg _)
  rw [e,sum_sub_distrib,highLoss]
  change (∑' x, entryLoss K g x) ≤ _
  linarith only [f,t]

theorem entry_bracket (h : EntryLaw π) (p : Compatible K g) :
    lowCharge K g ≤ scale*lawRead π K g ∧
    scale*lawRead π K g ≤ lowCharge K g + highLoss K := by
  rw [lawRead,entry_read h K p.1]
  constructor <;> linarith only [low_is_smaller p,low_is_close p]

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A first visit, with its correction for returns

The correction is exactly one off periodic orbits. At a
periodic target one subtracts the discount earned in a lap.
-/

variable {π : ℕ → ℕ → ℝ}

noncomputable def lapGap (y : ℕ) := 1-factor y * firstWeight y (T y)

noncomputable def hitTrace (y : ℕ) := lapGap y * rootValue y

lemma away_gap (v : ¬ Arrive y (T y)) : lapGap y = 1 := by
  rw [lapGap,firstWeight,dite_eq_right v,mul_zero,sub_zero]

lemma hit_compatible (o : 0 < y) (l : y ≤ K) : Compatible K (firstWeight y) :=
  ⟨first_at_zero o,first_range y,high_lower l,fun _ a => hit_weight_step (by omega)⟩

lemma charge_hit (l : y ≤ K) : lowCharge K (firstWeight y) = hitTrace y := by
  rw [lowCharge,sum_eq_single_of_mem y (mem_range.mpr (Nat.lt_succ_of_le l)),
    at_anchor,hitTrace,lapGap]
  intro x _ v
  rw [hit_weight_step v,sub_self,zero_mul]

theorem hit_bracket (h : EntryLaw π) (o : 0 < y) (l : y ≤ K) :
    hitTrace y ≤ scale*lawRead π K (firstWeight y) ∧
    scale*lawRead π K (firstWeight y) ≤ hitTrace y + highLoss K := by
  simpa only [charge_hit l] using entry_bracket h (hit_compatible o l)

theorem hit_value (h : EntryLaw π) (o : 0 < y) :
    Tendsto (fun K => scale*lawRead π K (firstWeight y)) atTop (𝓝 (hitTrace y)) := by
  have t := highLoss_limit.const_add (hitTrace y)
  rw [add_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds t ((eventually_ge_atTop y).mono fun _ l => (hit_bracket h o l).1)
    ((eventually_ge_atTop y).mono fun _ l => (hit_bracket h o l).2)

theorem off_hit_value (h : EntryLaw π) (o : 0 < y) (v : ¬ Arrive y (T y)) :
    Tendsto (fun K => scale*lawRead π K (firstWeight y)) atTop (𝓝 (rootValue y)) := by
  simpa only [hitTrace,away_gap v,one_mul] using hit_value h o

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A common deadline on the whole sample

The community clock theorem counts odd starts. Here the lower
end of its time band is unnecessary. One extra ordinary step
takes an even start to the sample of half the size.
-/

def Timely (Y t x : ℕ) := ∃ i ≤ t, collatzStep^[i] x ≤ Y

noncomputable def behind (Y N C : ℕ) :=
  (Icc 1 N).filter (fun x => ¬ Timely Y (11 * Nat.log 2 N + C) x)

lemma clock_twos (h : 2 ≤ N) : 1 + Nat.log 2 (N/2) ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add,pow_one]
  have := Nat.pow_log_le_self 2 (show N/2 ≠ 0 by omega)
  omega

lemma behind_split (Y N C : ℕ) :
    behind Y N C ⊆ slowRows Y N C ∪ (behind Y (N/2) C).image (fun x => 2*x) := by
  intro x m
  obtain ⟨a,h⟩ := mem_filter.mp m
  obtain ⟨l,r⟩ := mem_Icc.mp a
  rcases Nat.even_or_odd x with e|o
  · have f := Nat.even_iff.mp e
    refine mem_union_right _ (mem_image.mpr ⟨x/2,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩)
    rintro ⟨i,u,v⟩
    have := clock_twos (N:=N) (by omega)
    refine h ⟨i+1,by omega,?_⟩
    rw [Function.iterate_succ_apply,collatzStep,ite_eq_left e]
    exact v
  refine mem_union_left _ (mem_filter.mpr ⟨a,o,?_⟩)
  rintro ⟨i,t,u,_⟩
  exact h ⟨i,u,t⟩

lemma behind_count {Y C : ℕ} {ε : ℝ} (e : 0 < ε)
    (p : ∀ N, ((slowRows Y N C).card:ℝ) ≤ ε*N) (N : ℕ) :
    ((behind Y N C).card:ℝ) ≤ 2*ε*N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|n
    · simp [behind]
    have a := (card_le_card (behind_split Y N C)).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))
    have z := Nat.cast_le (α:=ℝ) |>.mpr a
    rw [Nat.cast_add] at z
    have q := ih (N/2) (by omega)
    have t : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    linarith only [p N,z,q,mul_le_mul_of_nonneg_left t e.le]

theorem low_clock (ε : ℝ) (e : 0 < ε) : ∃ Y C, ∀ N,
    ((behind Y N C).card:ℝ) ≤ ε*N := by
  obtain ⟨Y,f⟩ := odd_clocks (ε/2) (half_pos e)
  obtain ⟨C,c⟩ := f Y le_rfl
  exact ⟨Y,C,fun N => (behind_count (half_pos e) c N).trans_eq (by ring)⟩

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Enlarging the first-entry interval

The correction at its boundary stays fixed. Up to the new
entry the total loss costs at most one unit per step divided
by one plus the cutoff.
-/

variable {g : ℕ → ℝ}

lemma factor_fee (v : K < x) : 1-factor x ≤ 1/((K:ℝ)+1) := by
  by_cases a : Odd x
  · have e : 1-factor x = 1/(3*(x:ℝ)+1) := by
      rw [factor,ite_eq_left a]
      field_simp
      ring
    rw [e]
    exact one_div_le_one_div_of_le (by positivity)
      (by have := Nat.cast_lt (α:=ℝ) |>.mpr v;linarith)
  rw [factor,ite_eq_right a,sub_self]
  positivity

lemma extend_cost (p : Compatible K g) (l : K ≤ R)
    (w : T^[t] x ≤ R) :
    g x ≤ g (entry R x) ∧ g (entry R x)-g x ≤ (t:ℝ)/((R:ℝ)+1) := by
  induction t generalizing x with
  | zero =>
    rw [immediate (show x ≤ R from w),sub_self,Nat.cast_zero,zero_div]
    exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    by_cases v : x ≤ R
    · rw [immediate v,sub_self]
      exact ⟨le_rfl,by positivity⟩
    rw [Function.iterate_succ_apply] at w
    obtain ⟨q,h⟩ := ih w
    have d := not_le.mp v
    rw [← entry_above d,p.2.2.2 _ (l.trans_lt d),Nat.cast_succ,add_div]
    refine ⟨(mul_le_of_le_one_left (p.2.1 _).1 (factor_le _)).trans q,?_⟩
    have z := (mul_le_of_le_one_right (sub_nonneg.mpr (factor_le x))
      (p.2.1 (T x)).2).trans (factor_fee d)
    linarith only [h,z]

lemma extend_compatible (p : Compatible K g) (l : K ≤ R) : Compatible R g := by
  refine ⟨p.1,p.2.1,fun x => ?_,fun x v => p.2.2.2 x (l.trans_lt v)⟩
  by_cases a : ∃ t, T^[t] x ≤ R
  · obtain ⟨t,h⟩ := a
    exact (extend_cost p l h).1
  have b : ¬∃ t, T^[t] x ≤ K := fun ⟨t,q⟩ => a ⟨t,q.trans l⟩
  have h := p.2.2.1 x
  rw [entry,dite_eq_right b] at h
  rwa [entry,dite_eq_right a]

lemma extend_charge (p : Compatible K g) (l : K ≤ R) :
    lowCharge K g = lowCharge R g := by
  refine sum_subset (range_mono (Nat.succ_le_succ l)) ?_
  intro x _ v
  have d : K < x := not_le.mp fun q => v (mem_range.mpr (Nat.lt_succ_of_le q))
  rw [p.2.2.2 x d,sub_self,zero_mul]

lemma short_when_timely {Y : ℕ} (a : Timely Y t x) (l : Y ≤ R) : Soon R t x := by
  obtain ⟨i,u,e⟩ := a
  suffices z : Soon R i x by
    obtain ⟨j,g,q⟩ := z
    exact ⟨j,g.trans u,q⟩
  clear u
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    by_cases h : x ≤ R
    · exact ⟨0,Nat.zero_le _,h⟩
    obtain ⟨k,g,b⟩ := shortcut_ordinary x
    have d : 0 < k := by rcases g with g|⟨g,_⟩ <;> omega
    by_cases f : k ≤ i
    · have r : collatzStep^[i-k] (T x) ≤ Y := by
        rwa [← b,← Function.iterate_add_apply,Nat.sub_add_cancel f]
      obtain ⟨j,v,q⟩ := ih _ (by omega) r
      exact ⟨j+1,by omega,by rwa [Function.iterate_succ_apply]⟩
    have w : 0 < i := by
      by_contra! p
      rw [Nat.eq_zero_of_le_zero p,Function.iterate_zero_apply] at e
      exact h (e.trans l)
    rcases g with g | ⟨g,a⟩
    · omega
    rw [show i=1 by omega,Function.iterate_one,a] at e
    exact ⟨1,w,by rw [Function.iterate_one];omega⟩

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A sample estimate independent of the test

Absorb all the discrepancies in entry frequencies in one
L1 error. The cost before the first entry is measured on the
physical starts. The charge at the bottom is unchanged.
-/

variable {g : ℕ → ℝ} {π : ℕ → ℕ → ℝ} {ε : ℝ} {Y C : ℕ}

noncomputable def initialMean (N : ℕ) (g : ℕ → ℝ) :=
  (∑ x ∈ Icc 1 N, g x)/(N:ℝ)

lemma read_initial (R N : ℕ) (g : ℕ → ℝ) :
    initialMean N (fun x => g (entry R x)) =
      ∑ y ∈ range (R+1), g y * entryCell R N y := by
  rw [initialMean,sum_congr rfl (fun x _ => (entry_expand g R x).symm),sum_comm,sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,mul_div_assoc,entryCell,← total_norm]
  rfl

lemma entry_test_error (p : Compatible K g) (π : ℕ → ℕ → ℝ) (R N : ℕ) :
    |initialMean N (fun x => g (entry R x)) - lawRead π R g| ≤ entryDistance π R N := by
  rw [read_initial,lawRead,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (p.2.1 _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (p.2.1 _).2

lemma path_mean_error (p : Compatible K g) (l : K ≤ R) (a : Y ≤ R)
    (d : 0 < N) (f : ((behind Y N C).card:ℝ) ≤ ε*N) :
    |initialMean N (fun x => g (entry R x))-initialMean N g| ≤
      ((11*Nat.log 2 N+C:ℕ):ℝ)/(R+1) + ε := by
  let t := 11*Nat.log 2 N+C
  let c := (t:ℝ)/(R+1)
  have hc : 0 ≤ c := by unfold c;positivity
  have b := extend_compatible p l
  have v (x : ℕ) : g (entry R x)-g x ≤ c + flag (¬Timely Y t x) := by
    by_cases q : Timely Y t x
    · obtain ⟨i,u,r⟩ := short_when_timely q a
      rw [flag_no (not_not.mpr q),add_zero]
      exact (extend_cost p l r).2.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr u) (by positivity))
    rw [flag_yes q]
    linarith only [hc,(p.2.1 (entry R x)).2,(p.2.1 x).1]
  have z : total N (fun x => ¬Timely Y t x) = ((behind Y N C).card:ℝ) := by
    rw [total_card]
    congr 2
    ext x
    simp [behind,t]
  change |_ - _| ≤ c + ε
  rw [initialMean,initialMean,← sub_div,← sum_sub_distrib,
    abs_of_nonneg (div_nonneg (sum_nonneg (fun _ _ => sub_nonneg.mpr (b.2.2.1 _)))
      (Nat.cast_nonneg _)),div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (s:=Icc 1 N) fun x _ => v x) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  change N*c + total N (fun x => ¬Timely Y t x) ≤ _
  rw [z]
  linarith only [f]

theorem test_error (p : Compatible K g) (h : EntryLaw π) (l : K ≤ R) (a : Y ≤ R)
    (d : 0 < N) (f : ((behind Y N C).card:ℝ) ≤ ε*N) :
    |scale*initialMean N g-lowCharge K g| ≤
      scale*(((11*Nat.log 2 N+C:ℕ):ℝ)/(R+1)+ε+entryDistance π R N)+highLoss R := by
  have e := path_mean_error p l a d f
  have b := entry_test_error p π R N
  rw [abs_sub_comm] at e
  have u := (abs_sub_le _ _ _).trans (add_le_add e b)
  have v := mul_le_mul_of_nonneg_left u scale_pos.le
  rw [← abs_of_pos scale_pos,← abs_mul,mul_sub,abs_of_pos scale_pos] at v
  obtain ⟨w,z⟩ := entry_bracket h (extend_compatible p l)
  rw [extend_charge p l]
  exact (abs_sub_le _ _ _).trans (add_le_add v (by
    rw [abs_of_nonneg (sub_nonneg.mpr w)]
    linarith only [z]))

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma log_eventually (a : ℕ) : ∀ᶠ K : ℕ in atTop, a ≤ Nat.log 2 K := by
  filter_upwards [eventually_ge_atTop (2^a)] with K k
  exact Nat.le_log_of_pow_le (by decide) k

/-!
## A cutoff well above the initial clock and well below the sample
-/

lemma two_square_cut (l : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n,l using Nat.le_induction with
  | base => decide
  | succ n l ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith

lemma clock_price (A C : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (11*Nat.log 2 n + C) ≤ n := by
  filter_upwards [log_eventually 4,log_eventually C,log_eventually (12*A),
    eventually_gt_atTop 0] with n a b c d
  refine le_trans ?_ ((two_square_cut a).trans (Nat.pow_log_le_self _ d.ne'))
  rw [sq]
  have z := Nat.mul_le_mul_right (Nat.log 2 n) c
  have y := Nat.mul_le_mul_left A b
  nlinarith only [z,y]

theorem cut_size (L B C : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ M : ℕ, ∀ K N : ℕ, M*(K+1) ≤ N →
      ∃ R : ℕ, 0 < N ∧ K ≤ R ∧ B ≤ R ∧ L*(R+1) ≤ N ∧
        ((11*Nat.log 2 N+C:ℕ):ℝ)/(R+1) ≤ δ := by
  obtain ⟨A,u⟩ := exists_nat_gt (1/δ)
  obtain ⟨m,e⟩ := eventually_atTop.mp (clock_price ((L+1)*A) C)
  let M := (L+1)*(B+L+1)+m
  refine ⟨M,fun K N t => ?_⟩
  let R := N/(L+1)
  have f : L+1 ≤ M := by
    unfold M
    have := Nat.le_mul_of_pos_right (L+1) (by omega : 0 < B+L+1)
    omega
  have g : M ≤ N := (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)).trans t
  have v : B+L+1 ≤ R := (Nat.le_div_iff_mul_le (by omega : 0 < L+1)).mpr
    (by rw [mul_comm];unfold M at g;omega)
  have k : K ≤ R := (Nat.le_div_iff_mul_le (by omega : 0 < L+1)).mpr
    ((Nat.mul_le_mul (Nat.le_succ _) f).trans (by rwa [mul_comm]))
  have h : (L+1)*R ≤ N := by rw [mul_comm];exact Nat.div_mul_le_self ..
  refine ⟨R,by omega,k,by omega,?_,?_⟩
  · rw [Nat.succ_mul] at h
    rw [Nat.mul_succ]
    omega
  have w : A * (11*Nat.log 2 N + C) ≤ R := by
    have q := e N (by unfold M at g;omega)
    rw [Nat.mul_assoc,mul_comm (L+1)] at q
    exact (Nat.le_div_iff_mul_le (by omega : 0 < L+1)).mpr q
  have l : (A:ℝ) * ((11*Nat.log 2 N + C:ℕ):ℝ) ≤ R := by exact_mod_cast w
  rw [div_le_iff₀ (by positivity)]
  have q := mul_le_mul_of_nonneg_right ((div_lt_iff₀ p).mp u).le
    (Nat.cast_nonneg (α:=ℝ) (11*Nat.log 2 N+C))
  linarith only [q,mul_le_mul_of_nonneg_left l p.le,p]

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A uniform sample law for bounded discounted tests

One onset works for all compatible labels at all cutoffs
K ≤ N/L - 1. The error concerns actual starts, measured from
time zero, including any visits before the enlarged cutoff.
-/

theorem initial_uniform (ε : ℝ) (e : 0 < ε) :
    ∃ M : ℕ, ∀ K N : ℕ, M*(K+1) ≤ N → ∀ g, Compatible K g →
      |scale*initialMean N g-lowCharge K g| < ε := by
  obtain ⟨π,h⟩ := has_entry_law
  let δ := ε/(6*scale)
  have s := scale_pos
  have t : 0 < δ := by unfold δ;positivity
  obtain ⟨Y,C,a⟩ := low_clock δ t
  obtain ⟨L,u⟩ := uniform_entry h t
  obtain ⟨B,b⟩ := eventually_atTop.mp (highLoss_limit.eventually (gt_mem_nhds (half_pos e)))
  obtain ⟨M,m⟩ := cut_size L (Y+B) C t
  refine ⟨M,fun K N v g p => ?_⟩
  obtain ⟨R,d,l,r,w,z⟩ := m K N v
  refine lt_of_le_of_lt (test_error p h l (by omega : Y ≤ R) d (a N)) ?_
  have f := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left z δ) (u R N w).le) s.le
  have q : scale * (δ+δ+δ) = ε/2 := by
    unfold δ
    field_simp
    ring
  linarith only [f,q,b R (by omega)]

theorem initial_hit (ε : ℝ) (e : 0 < ε) :
    ∃ M : ℕ, ∀ y N : ℕ, M*(y+1) ≤ N → 0 < y →
      |scale*initialMean N (firstWeight y)-hitTrace y| < ε := by
  obtain ⟨M,m⟩ := initial_uniform ε e
  exact ⟨M,fun y N l o => by
    rw [← charge_hit (le_refl y)]
    exact m y N l _ (hit_compatible o le_rfl)⟩

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Recovering large targets by stopping first

Read the first visit only from a low restart, with all the
discounts before it. This can only decrease the answer.
A strict decrease forces a visit above the whole low interval.
-/

noncomputable def restartTest (K : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  if v : ∃ t, T^[t] x ≤ K then pathWeight x (Nat.find v) * g (entry K x) else 0

variable {g : ℕ → ℝ}

lemma restart_low (q : x ≤ K) (g : ℕ → ℝ) : restartTest K g x = g x := by
  have v : ∃ t, T^[t] x ≤ K := ⟨0,q⟩
  have e : Nat.find v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' v q)
  rw [restartTest,dite_eq_left v,e,pathWeight,immediate q,one_mul]

lemma restart_high (l : K < x) (g : ℕ → ℝ) :
    restartTest K g x = factor x * restartTest K g (T x) := by
  by_cases a : ∃ t, T^[t] (T x) ≤ K
  · have u : T^[Nat.find a+1] x ≤ K := by
      rw [Function.iterate_succ_apply]
      exact Nat.find_spec a
    have q : ∃ t, T^[t] x ≤ K := ⟨_,u⟩
    have b : Nat.find q = Nat.find a+1 := by
      refine le_antisymm (Nat.find_min' q u) (not_lt.mp fun v => ?_)
      have f := Nat.find_spec q
      cases w : Nat.find q with
      | zero => rw [w,Function.iterate_zero_apply] at f;exact l.not_ge f
      | succ i =>
        rw [w,Function.iterate_succ_apply] at f
        exact Nat.find_min a (by omega) f
    rw [restartTest,restartTest,dite_eq_left a,dite_eq_left q,b,pathWeight,
      entry_above l,mul_assoc]
  have b : ¬∃ t, T^[t] x ≤ K := by
    rintro ⟨_|i,r⟩
    · exact l.not_ge r
    exact a ⟨i,by rwa [← Function.iterate_succ_apply]⟩
  rw [restartTest,restartTest,dite_eq_right a,dite_eq_right b,mul_zero]

lemma restart_ok (K : ℕ) (u : g 0 = 0) (v : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Compatible K (restartTest K g) := by
  have h (x : ℕ) : 0 ≤ restartTest K g x ∧ restartTest K g x ≤ g (entry K x) := by
    rw [restartTest]
    split
    · exact ⟨mul_nonneg (path_range ..).1.le (v _).1,
        mul_le_of_le_one_left (v _).1 (path_range ..).2⟩
    exact ⟨le_rfl,(v _).1⟩
  refine ⟨(restart_low (Nat.zero_le K) g).trans u,fun x =>
    ⟨(h x).1,(h x).2.trans (v _).2⟩,fun x => ?_,fun _ l => restart_high l g⟩
  rw [restart_low (entry_le ..)]
  exact (h x).2

lemma restart_le (K y x : ℕ) : restartTest K (firstWeight y) x ≤ firstWeight y x := by
  have t (n : ℕ) : pathWeight x n * firstWeight y (T^[n] x) ≤ firstWeight y x := by
    induction n generalizing x with
    | zero => simp [pathWeight]
    | succ n ih =>
      rw [pathWeight,Function.iterate_succ_apply,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih _) (factor_pos _).le).trans (step_lower ..)
  rw [restartTest,entry]
  split
  · exact t _
  exact (first_range ..).1

lemma guard_shift (q : K < x) (v : Guarded K y (T x)) : Guarded K y x := by
  obtain ⟨i,a,b⟩ := v
  obtain ⟨k,g,u⟩ := shortcut_ordinary x
  refine ⟨i+k,by rwa [Function.iterate_add_apply,u],fun j l => ?_⟩
  by_cases m : k ≤ j
  · have h := b (j-k) (by omega)
    rwa [← u,← Function.iterate_add_apply,Nat.sub_add_cancel m] at h
  by_cases h : j=0
  · simpa only [h,Function.iterate_zero_apply] using q
  rcases g with g|⟨g,e⟩
  · omega
  rw [show j=1 by omega,Function.iterate_one,e]
  have f : K < T x := b 0 (Nat.zero_le _)
  omega

lemma no_premature (o : 0 < y) (q : ¬Guarded K y x) :
    firstWeight y x ≤ restartTest K (firstWeight y) x := by
  by_cases h : Arrive y x
  · obtain ⟨i,e⟩ := h
    induction i generalizing x with
    | zero =>
      rw [Function.iterate_zero_apply] at e
      have l : x ≤ K := not_lt.mp fun t => q ⟨0,e,fun j v => by
        rwa [Nat.eq_zero_of_le_zero v,Function.iterate_zero_apply]⟩
      exact (restart_low l _).ge
    | succ i ih =>
      by_cases d : x ≤ K
      · exact (restart_low d _).ge
      have r : x ≠ y := fun v => q ⟨0,v,fun j l => by
        rw [Nat.eq_zero_of_le_zero l,Function.iterate_zero_apply];omega⟩
      rw [Function.iterate_succ_apply] at e
      rw [hit_weight_step r,restart_high (not_le.mp d)]
      exact mul_le_mul_of_nonneg_left (ih (mt (guard_shift (not_le.mp d)) q) e)
        (factor_pos _).le
  rw [firstWeight,dite_eq_right h]
  exact ((restart_ok K (first_at_zero o) (first_range y)).2.1 _).1

end CollatzConjecture.Ceiling.UniformFirstWeight

namespace CollatzConjecture.Ceiling.UniformFirstWeight
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open MovingLanding (total total_norm total_card entry entry_le entry_above immediate
  entryCell entryDistance EntryLaw has_entry_law uniform_entry)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A limit over actual starts, uniform over every positive target

All products are read up to but excluding the first visit.
There is no bound on how the target is chosen. On a
nonperiodic target the result reads the harmonic trace itself.
-/

lemma restart_error (o : 0 < y) {δ : ℝ} (n : 0 < N)
    (a : (((Icc 1 N).filter (Guarded K y)).card:ℝ) ≤ δ*N) :
    |initialMean N (firstWeight y) - initialMean N (restartTest K (firstWeight y))| ≤ δ := by
  rw [initialMean,initialMean,← sub_div,← sum_sub_distrib,
    abs_of_nonneg (div_nonneg (sum_nonneg (fun _ _ => sub_nonneg.mpr (restart_le ..)))
      (Nat.cast_nonneg _)),div_le_iff₀ (by positivity)]
  refine le_trans ?_ a
  rw [← total_card]
  refine sum_le_sum fun x _ => ?_
  by_cases q : Guarded K y x
  · rw [MovingLanding.flag_yes q]
    exact (sub_le_self _ (((restart_ok K (first_at_zero o)
      (first_range y)).2.1 _).1)).trans (first_range ..).2
  rw [MovingLanding.flag_no q]
  exact sub_nonpos.mpr (no_premature o q)

lemma common_cost (ε : ℝ) (e : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ y, 0 < y →
      ∀ M ≥ B, |scale*initialMean N (firstWeight y) -
        scale*initialMean M (firstWeight y)| < ε := by
  have s := scale_pos
  let δ := ε/(4*scale)
  have f : 0 < δ := by unfold δ;positivity
  have j : scale*δ = ε/4 := by unfold δ;field_simp
  obtain ⟨K,h⟩ := guarded_all δ f
  obtain ⟨L,u⟩ := initial_uniform (ε/4) (by positivity)
  refine ⟨L*(K+1)+1,fun N r y o M v => ?_⟩
  let g := restartTest K (firstWeight y)
  have b (X : ℕ) (l : L*(K+1)+1 ≤ X) :
      |scale*initialMean X (firstWeight y)-lowCharge K g| < ε/2 := by
    have q : (((Icc 1 X).filter (Guarded K y)).card:ℝ) ≤ δ*X := by
      by_cases t : K < y
      · exact h K le_rfl _ t _
      have a : ∀ x, ¬Guarded K y x := by
        rintro x ⟨i,p,b⟩
        exact t (p ▸ b i le_rfl)
      simpa only [a,filter_false,card_empty,Nat.cast_zero] using
        (mul_nonneg f.le (Nat.cast_nonneg (α:=ℝ) X))
    have z := mul_le_mul_of_nonneg_left (restart_error o (by omega) q) s.le
    rw [← abs_of_pos s,← abs_mul,mul_sub,abs_of_pos s,j] at z
    have d := u K X (by omega) _ (restart_ok K (first_at_zero o) (first_range y))
    refine lt_of_le_of_lt (abs_sub_le _ (scale*initialMean X g) _) ?_
    unfold g
    linarith only [z,d]
  have x := b M v
  rw [abs_sub_comm] at x
  exact lt_of_le_of_lt (abs_sub_le _ (lowCharge K g) _) (by linarith only [x,b N r])

theorem uniform_first_weight (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ y, 0 < y →
      |scale*initialMean N (firstWeight y)-hitTrace y| < ε := by
  obtain ⟨B,h⟩ := common_cost (ε/2) (half_pos e)
  obtain ⟨L,m⟩ := initial_hit (ε/2) (half_pos e)
  filter_upwards [eventually_ge_atTop B] with N g
  intro y o
  let M := B+L*(y+1)
  have f := h N g y o M (Nat.le_add_right ..)
  have a := m y M (Nat.le_add_left ..) o
  refine lt_of_le_of_lt (abs_sub_le _ (scale*initialMean M (firstWeight y)) _) ?_
  linarith only [f,a]

theorem uniform_nonperiodic (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ y, 0 < y → ¬Arrive y (T y) →
      |scale*initialMean N (firstWeight y)-rootValue y| < ε := by
  filter_upwards [uniform_first_weight ε e] with N u
  intro y o v
  simpa only [hitTrace,away_gap v,one_mul] using u y o

end CollatzConjecture.Ceiling.UniformFirstWeight
