import Collatz.Community.Ledger.InwardBalance
import Collatz.Community.Ledger.PhaseHistogram
import Collatz.Community.Ledger.ShortcutBasics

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
# A summable majorant for all negative trit displacements

Uses the project's two-depth h_osc, the integer trace on high
returns, and the 20-bit count from ShortcutSparsity. Compare Eric Hou
n-470c81cb72 on the entropy exponent. No Collatz assumption.

* reef_many. Let X=2^(20n). ALL visits in [0,X) from a finite set A
  of arbitrary shortcut starts take at most
  1701*524272^n + 20*n^2*|A| distinct values, regardless of earlier
  excursions or the dates of the visits.
* reef_sparse, reef_visits. There is one set R with
  |R intersect [0,X)| <= 1701*(1+20*n^2)*524272^n.
  From any positive x<X, at most 20*n^2 visits over its entire
  future lie outside R. This counts every date including repeats.
* reef_early. The high-table increments newTrit, restricted to
  cells outside R, are absolutely summable over BOTH extra depth
  and target. The sum of baseline H on R is finite as well.
* reef_uniform. There is a nonnegative summable B on positive y.
  Let l=kk y be physical trit depth, H y = h l y / y. Then
     H y - h (l+n) y / y <= B y
  simultaneously for all n,y. Outside R union T(R) this also holds
  in absolute value. No extra weight or truncation in the sum of B.
  The depth n may be chosen separately at each y.

This localizes possible excess. A positive contribution supported
on the sparse set is still possible. Neither open step is settled.
-/

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma reef_adjacent {C : ℝ} (p : DepthBound C) : AdjacentBound C :=
  ⟨p.1,fun k h => p.2 k _ h (Nat.le_succ _)⟩

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

/-- All visits, with arbitrary previous peaks, from finitely many starts. -/
def reefOrbit (A : Finset ℕ) (y : ℕ) := ∃ x ∈ A, Arrive y x

lemma reef_forward (e : reefOrbit A y) (t : ℕ) : reefOrbit A (T^[t] y) := by
  obtain ⟨x,hx,j,rfl⟩ := e
  exact ⟨x,hx,t+j,Function.iterate_add_apply ..⟩

lemma reef_before (e : Arrive y x) (g : ¬reefOrbit A y)
    (hj : j ≤ shortcutDate x y) : ¬reefOrbit A (T^[j] x) := by
  intro h
  have t := reef_forward h (shortcutDate x y-j)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj,shortcutDate_eq e] at t
  exact g t

/-- Adding one trajectory to a forward-closed family of trajectories
increases the loss in one step by at most one. -/
lemma reef_piece (p : ∀ y ∈ S, Arrive y x) (q : ∀ y ∈ S, ¬reefOrbit A y) :
    S.card ≤ ((S.image T).filter (fun y => ¬reefOrbit A y)).card + 1 := by
  rcases S.eq_empty_or_nonempty with u|u
  · simp [u]
  obtain ⟨y,h,v⟩ := exists_max_image S (shortcutDate x) u
  have a (z : ℕ) (g : z ∈ S.erase y) : shortcutDate x z + 1 ≤ shortcutDate x y := by
    obtain ⟨k,b⟩ := mem_erase.mp g
    have d : shortcutDate x z ≠ shortcutDate x y := fun w =>
      k ((shortcutDate_eq (p z b)).symm.trans ((congrArg (fun i => T^[i] x) w).trans
        (shortcutDate_eq (p y h))))
    exact lt_of_le_of_ne (v z b) d
  have b : (S.erase y).card ≤ ((S.image T).filter (fun z => ¬reefOrbit A z)).card := by
    refine card_le_card_of_injOn T (fun z r => mem_filter.mpr
      ⟨mem_image.mpr ⟨z,mem_of_mem_erase r,rfl⟩,?_⟩) ?_
    · have ha := reef_before (p y h) (q y h) (a z r)
      rwa [Function.iterate_succ_apply',shortcutDate_eq (p z (mem_of_mem_erase r))] at ha
    intro z g w l e
    have vz := shortcutDate_eq (p z (mem_of_mem_erase g))
    have vw := shortcutDate_eq (p w (mem_of_mem_erase l))
    have t : shortcutDate x z + 1 = shortcutDate x w + 1 := by
      apply dated_injective (p y h) (a z g) (a w l)
      rwa [Function.iterate_succ_apply',Function.iterate_succ_apply',vz,vw]
    rw [← vz,← vw,show shortcutDate x z = shortcutDate x w by omega]
  rw [card_erase_of_mem h] at b
  omega

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

lemma reef_loss (p : ∀ y ∈ S, reefOrbit A y) :
    S.card ≤ (S.image T).card + A.card := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := by
      ext y
      exact iff_of_false (fun h => by have h' := p y h; simp [reefOrbit] at h') (notMem_empty _)
    simp [this]
  | @insert x A hx ih =>
    let B := S.filter (reefOrbit A)
    let G := S.filter (fun y => ¬reefOrbit A y)
    have hB := ih (S:=B) (fun y h => (mem_filter.mp h).2)
    have q (y) (hy : y ∈ G) : Arrive y x := by
      obtain ⟨e,g⟩ := mem_filter.mp hy
      obtain ⟨v,hv,a⟩ := p y e
      rcases mem_insert.mp hv with rfl|b
      · exact a
      exact (g ⟨v,b,a⟩).elim
    have hg := reef_piece q (A:=A) fun y hy => (mem_filter.mp hy).2
    have h1 : B.image T ⊆ (S.image T).filter (reefOrbit A) := by
      intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      obtain ⟨hw,ha⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,reef_forward ha 1⟩
    have h2 : (G.image T).filter (fun y => ¬reefOrbit A y) ⊆
        (S.image T).filter (fun y => ¬reefOrbit A y) :=
      filter_subset_filter _ (image_subset_image (filter_subset _ _))
    have h3 : B.card + G.card = S.card := card_filter_add_card_filter_not ..
    have h4 := card_filter_add_card_filter_not (s:=S.image T) (reefOrbit A)
    have := card_le_card h1
    have := card_le_card h2
    rw [card_insert_of_notMem hx]
    omega

lemma reef_advance (p : ∀ y ∈ S, reefOrbit A y) (t : ℕ) :
    S.card ≤ (S.image (T^[t])).card + t*A.card ∧
      ∀ y ∈ S.image (T^[t]), reefOrbit A y := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Function.iterate_succ',← image_image,Nat.succ_mul]
    have := reef_loss ih.2
    refine ⟨by omega,?_⟩
    intro y m
    obtain ⟨x,l,rfl⟩ := mem_image.mp m
    exact reef_forward (ih.2 x l) 1

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

/-- The extra cost for an arbitrary finite set of starts is additive.
The maximum excursion height and the time horizon do not occur. -/
theorem reef_many (n : ℕ) (u : S ⊆ range (2^(20*n)))
    (s : ∀ y ∈ S, reefOrbit A y) :
    S.card ≤ 1701*524272^n + 20*n^2*A.card := by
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
    have v := reef_advance (A:=A) (S:=B) (fun y m => s y (mem_filter.mp m).1) (20*(n+1))
    have w := ih (S:=B.image (T^[20*(n+1)])) (by
      intro y m
      obtain ⟨z,l,rfl⟩ := mem_image.mp m
      obtain ⟨g,f⟩ := mem_filter.mp l
      exact mem_range.mpr (drops_twenty (mem_range.mp (u g)) (le_of_not_gt f))) v.2
    have a : (S.filter Q).card+B.card = S.card := card_filter_add_card_filter_not ..
    have t : 524272^(n+1) = 524272^n*524272 := pow_succ _ _
    have hb : 20*n^2*A.card+20*(n+1)*A.card ≤ 20*(n+1)^2*A.card := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    rw [t] at h ⊢
    have := v.1
    omega

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

def reefSeed (n : ℕ) :=
  (range (2^(20*(n+1)))).filter fun x => 2^(20*n) ≤ T^[20*(n+1)] x

lemma reef_seed_card (n : ℕ) : (reefSeed n).card ≤ 1700*524272^(n+1) := by
  refine rare_twenty (filter_subset _ _) fun x h => ?_
  obtain ⟨p,q⟩ := mem_filter.mp h
  exact lt_of_not_ge fun f => q.not_gt (drops_twenty (mem_range.mp p) f)

/-- A site in the forward orbit of a slow start, at least as high
as the slow start's lower cutoff. This set is independent of the
starting sample and of the depth of the trit table. -/
def reefLate (y : ℕ) :=
  ∃ n, 2^(20*n) ≤ y ∧ reefOrbit (reefSeed n) y

def reefSeeds (n : ℕ) := (range n).biUnion reefSeed

lemma reef_seed_sum (n : ℕ) : (reefSeeds n).card ≤ 1701*524272^n := by
  induction n with
  | zero => simp [reefSeeds]
  | succ n ih =>
    rw [reefSeeds,range_add_one,biUnion_insert,← reefSeeds,pow_succ]
    have h := card_union_le (reefSeed n) (reefSeeds n)
    have v := reef_seed_card n
    rw [pow_succ] at v
    omega

lemma reef_late_in (p : reefLate y) (q : y < 2^(20*n)) :
    reefOrbit (reefSeeds n) y := by
  obtain ⟨m,hm,x,hx,r⟩ := p
  have a : m < n := by
    by_contra! h
    exact q.not_ge ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 20 h)).trans hm)
  exact ⟨x,mem_biUnion.mpr ⟨m,mem_range.mpr a,hx⟩,r⟩

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

theorem reef_sparse (u : S ⊆ range (2^(20*n)))
    (s : ∀ y ∈ S, reefLate y) :
    S.card ≤ 1701*(1+20*n^2)*524272^n := by
  refine (reef_many n u (A:=reefSeeds n)
    (fun y hy => reef_late_in (s y hy) (mem_range.mp (u hy)))).trans ?_
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (reef_seed_sum n)) _).trans_eq (by ring)

theorem reef_thin :
    Tendsto (fun n : ℕ => (((range (2^(20*n))).filter reefLate).card:ℝ) /
      524288^n) atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => 1701*(1+20*(n:ℝ)^2)*(524272/524288)^n) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 2
      (show (0:ℝ) ≤ 524272/524288 by norm_num) (by norm_num)
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 524272/524288 by norm_num) (by norm_num)
    convert ((t.add (h.const_mul 20)).const_mul 1701) using 1
    · ext n;ring
    · norm_num
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) g
  rw [div_pow,← mul_div_assoc]
  have hh := reef_sparse (n:=n) (filter_subset reefLate _)
    (fun _ h => (mem_filter.mp h).2)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefOrd (y : ℕ) : ℕ := if reefLate y then 0 else 1

lemma reef_short (a : x < 2^(20*(n+1))) (e : 20*(n+1) ≤ t) (h : 2^(20*n) ≤ T^[t] x)
    (u : ∀ i < t, 2^(20*n) ≤ T^[i] x) : reefLate (T^[t] x) := by
  refine ⟨n,h,x,mem_filter.mpr ⟨mem_range.mpr a,?_⟩,t,rfl⟩
  rcases e.eq_or_lt with rfl|b
  · exact h
  exact u _ b

lemma reef_initial (a : x < 2^(20*(n+1)))
    (e : ∀ i < t, 2^(20*n) ≤ T^[i] x) :
    ∑ i ∈ range t, reefOrd (T^[i] x) ≤ 20*(n+1) := by
  have g : ∀ i < t, reefOrd (T^[i] x) ≤ if i < 20*(n+1) then 1 else 0 := by
    intro i hi
    split
    · unfold reefOrd;split <;> omega
    rename_i h
    rw [reefOrd,ite_eq_left (reef_short a (le_of_not_gt h) (e i hi)
      (fun j hj => e j (hj.trans hi)))]
  refine (sum_le_sum (fun i hi => g i (mem_range.mp hi))).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (card_le_card (show (range t).filter (fun i => i < 20*(n+1)) ⊆ range (20*(n+1))
    from fun _ hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _)

/-- Count every visit, even repeated visits to the same site.
The horizon is arbitrary and does not occur on the right. -/
theorem reef_visits (a : x < 2^(20*n)) (l : 0 < x) (t : ℕ) :
    ∑ i ∈ range t, reefOrd (T^[i] x) ≤ 20*n^2 := by
  induction n generalizing x t with
  | zero =>
    norm_num at a
    omega
  | succ n ih =>
    by_cases h : ∃ j, j < t ∧ T^[j] x < 2^(20*n)
    · let j := Nat.find h
      have hv : j < t ∧ T^[j] x < 2^(20*n) := Nat.find_spec h
      have hb := reef_initial (t:=j) a (fun i hi => le_of_not_gt fun e =>
        Nat.find_min h hi ⟨hi.trans hv.1,e⟩)
      have hr := ih hv.2 (shortcutIterate_pos l j) (t-j)
      conv => lhs; rw [← Nat.add_sub_of_le hv.1.le,sum_range_add]
      simp_rw [Nat.add_comm j _,Function.iterate_add_apply]
      exact (Nat.add_le_add hb hr).trans (by nlinarith)
    push Not at h
    exact (reef_initial a h).trans (by nlinarith)

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

lemma reef_duration (x : ℕ) : StrictMono (duration x) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  induction i generalizing x with
  | zero =>
    simp only [duration,stride]
    split <;> omega
  | succ i ih =>
    rw [duration,duration]
    exact Nat.add_lt_add_left (ih (turn x)) (stride x)

lemma reef_turns (l : 0 < x) (t : ℕ) :
    ∑ i ∈ range t, reefOrd (turn^[i] x) ≤ 20*(kk x)^2 := by
  have ha : x < 2^(20*kk x) := (level_top x).trans_le (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _)
  let A := (range t).image (duration x)
  have he : A ⊆ range (duration x t) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (reef_duration x (mem_range.mp hi))
  have hg := sum_le_sum_of_subset_of_nonneg (f:=fun i => reefOrd (T^[i] x)) he
    (fun _ _ _ => Nat.zero_le _)
  have hu := hg.trans (reef_visits ha l _)
  rw [show A = (range t).image (duration x) from rfl,sum_image (reef_duration x).injective.injOn] at hu
  simpa only [steps_at_return] using hu

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

lemma reef_shells (hw : ∀ x, 0 ≤ w x)
    (hs : Summable (fun j : ℕ => ∑ x ∈ Ico (3^j) (3^(j+1)), w x)) :
    Summable w := by
  let b := fun j : ℕ => ∑ x ∈ Ico (3^j) (3^(j+1)), w x
  have he (j : ℕ) : ∑ x ∈ range (3^j), w x = w 0 + ∑ i ∈ range j, b i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 3)
        (Nat.le_succ j)),ih,sum_range_succ,← add_assoc]
  refine summable_of_sum_range_le hw (c:=w 0+∑' j, b j) fun n => ?_
  have h : n < 3^n := (Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_left (by decide) n)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono h.le) (fun x _ _ => hw x)).trans ?_
  rw [he n]
  exact add_le_add_right ((show Summable b from hs).sum_le_tsum (range n)
    (fun i _ => sum_nonneg fun x _ => hw x)) _

lemma reef_square_test (hw : ∀ j, 0 ≤ w j)
    (hs : Tendsto (fun j : ℕ => (j:ℝ)^2*w j) atTop (𝓝 0)) :
    Summable w := by
  have g : Summable (fun j : ℕ => 1/(j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_norm_bounded_eventually_nat g ?_
  filter_upwards [eventually_gt_atTop 0,hs.eventually (gt_mem_nhds zero_lt_one)] with i hi h
  rw [Real.norm_eq_abs,abs_of_nonneg (hw i),le_div_iff₀ (by positivity),mul_comm]
  exact h.le

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefBill (C : ℝ) (m : ℕ) :=
  (1701*524272*2^21:ℝ)*(1+20*((m:ℝ)+1)^2)*(524272/524288)^m + 39*C/(m:ℝ)^6

lemma reef_bill_nn (hc : 0 < C) (m : ℕ) : 0 ≤ reefBill C m := by
  unfold reefBill
  positivity

lemma reef_bill_decay (C : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*reefBill C m) atTop (𝓝 0) := by
  have p (n : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one n
    (by norm_num : (0:ℝ) ≤ 524272/524288) (by norm_num)
  have f : Tendsto (fun m : ℕ => 39*C/(m:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have g := ((((p 2).const_mul 21).add ((p 3).const_mul 40)).add ((p 4).const_mul 20)).const_mul
    (1701*524272*2^21:ℝ)
  have v := g.add f
  simp only [mul_zero,add_zero] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  unfold reefBill
  field_simp
  ring

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

lemma reef_band (j : ℕ) :
    j ≤ 20*bandScale j ∧ 3^(j+1) ≤ 2^(20*(bandScale j+1)) := by
  have h := band_fits j
  unfold bandFloor at h
  constructor
  · have t : 2^j < 2^(20*bandScale j) := by
      have u := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (j+1)
      rw [pow_succ] at u
      omega
    by_contra! e
    exact t.not_ge (Nat.pow_le_pow_right (by decide) e.le)
  rw [Nat.mul_add,pow_add 2]
  norm_num
  omega

lemma reef_bill (p : DepthBound C) (l : 0 < j) (u : S ⊆ Ico (3^j) (3^(j+1)))
    (s : ∀ y ∈ S, reefLate y) :
    ∑ y ∈ S, TaoDensity.H y ≤ reefBill C (bandScale j) := by
  let m := bandScale j
  have hS : S ⊆ range (2^(20*(m+1))) := fun _ h => mem_range.mpr
    ((mem_Ico.mp (u h)).2.trans_le (reef_band j).2)
  have hc : (S.card:ℝ) ≤ 1701*(1+20*((m:ℝ)+1)^2)*524272^(m+1) := by
    exact_mod_cast reef_sparse hS s
  refine (window_weight p (by unfold bandScale;omega) (scale_before l)
    (S:=S) (fun x f => ⟨(mem_Ico.mp (u f)).1,(mem_Ico.mp (u f)).2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩)).trans (add_le_add_left ?_ _)
  refine (div_le_iff₀ (by positivity)).mpr ?_
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
  have hi : (2:ℝ)^m * 524272^m = (524272/524288)^m * 2^(20*m) := by
    rw [pow_mul,← mul_pow,← mul_pow]
    norm_num
  calc
    _ = (1701*524272:ℝ)*(1+20*((m:ℝ)+1)^2) * ((524272/524288)^m * 2^(20*m)) := by
      rw [← hi,pow_succ];ring
    _ ≤ (1701*524272:ℝ)*(1+20*((m:ℝ)+1)^2) * ((524272/524288)^m * (2^21*3^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_before j) (by positivity)) (by positivity)
    _ = _ := by unfold m; ring

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefBase (y : ℕ) := if reefLate y then TaoDensity.H y else 0

lemma reef_base_nn (y : ℕ) : 0 ≤ reefBase y := by
  unfold reefBase
  split
  · exact H_nonneg _
  exact le_rfl

/-- All baseline weights on the sparse set together are summable. -/
theorem reef_base_sum (p : DepthBound C) : Summable reefBase := by
  refine reef_shells reef_base_nn (reef_square_test
    (fun j => sum_nonneg fun x _ => reef_base_nn x) ?_)
  have h := ((reef_bill_decay C).comp band_scale_grows).const_mul 400
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun j =>
      mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => reef_base_nn x)) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have v := reef_bill p hj (filter_subset reefLate (Ico (3^j) (3^(j+1))))
    (fun _ hx => (mem_filter.mp hx).2)
  have f : (j:ℝ) ≤ 20*bandScale j := by exact_mod_cast (reef_band j).1
  have g : (j:ℝ)^2 ≤ 400*(bandScale j:ℝ)^2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) f 2).trans_eq (by ring)
  simp only [Function.comp_apply,reefBase,← sum_filter]
  rw [← mul_assoc (400:ℝ)]
  exact mul_le_mul g v (sum_nonneg fun _ _ => H_nonneg _) (by positivity)

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefCost (x : ℕ) := 20*(kk x:ℝ)^2*‖newTrit 0 x‖

lemma reef_cost_nn (x : ℕ) : 0 ≤ reefCost x := by unfold reefCost;positivity

lemma reef_cost_band (c : AdjacentBound C) (L : ℕ) :
    ∑ y ∈ Ico (3^L) (3^(L+1)), reefCost y ≤ 120*C*(1/((L+1:ℕ):ℝ)^4) := by
  calc
    _ = 20*((L+1:ℕ):ℝ)^2 * ∑ y ∈ Ico (3^L) (3^(L+1)), ‖newTrit 0 y‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [reefCost,kk,shell_kk (mem_Ico.mp hy).1 (mem_Ico.mp hy).2]
    _ ≤ 20*((L+1:ℕ):ℝ)^2 * (2*(3*C/((L+1:ℕ):ℝ)^6)) :=
      mul_le_mul_of_nonneg_left (source_shell c L) (by positivity)
    _ = _ := by field_simp;ring

theorem reef_cost_sum (c : AdjacentBound C) : Summable reefCost := by
  refine reef_shells reef_cost_nn ?_
  have h : Summable (fun j : ℕ => 1/(j:ℝ)^4) := Real.summable_one_div_nat_pow.mpr (by decide)
  have f := (summable_nat_add_iff 1).mpr h
  exact Summable.of_nonneg_of_le (fun n => sum_nonneg fun y _ => reef_cost_nn y)
    (reef_cost_band c) (f.mul_left (120*C))

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefPay (n x : ℕ) :=
  if reefLate (turn^[n] x) then (0:ℝ) else discount x n * newTrit 0 x

lemma reef_pay (n x : ℕ) : ‖reefPay n x‖ ≤ (reefOrd (turn^[n] x):ℝ)*‖newTrit 0 x‖ := by
  unfold reefPay reefOrd
  split
  · simp
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..),Nat.cast_one,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)

lemma reef_pay_bounded (n : ℕ) : Summable (reefPay n) := by
  refine Summable.of_norm_bounded newTrit_first.norm fun x =>
    (reef_pay n x).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  unfold reefOrd
  split <;> simp

lemma reef_pay_all (N x : ℕ) :
    ∑ i ∈ range N, ‖reefPay i x‖ ≤ reefCost x := by
  refine (sum_le_sum (fun i _ => reef_pay i x)).trans ?_
  rw [← sum_mul,← Nat.cast_sum,reefCost]
  rcases Nat.eq_zero_or_pos x with rfl|v
  · have f : ¬High 0 := fun b => (high_pos b).false
    rw [newTrit_off f,norm_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast reef_turns v N) (norm_nonneg _)

lemma reef_payments (c : AdjacentBound C) :
    Summable (fun n => ∑' x, ‖reefPay n x‖) := by
  refine summable_of_sum_range_le (fun n => tsum_nonneg fun x => norm_nonneg _)
    (c:=∑' x, reefCost x) fun N => ?_
  have h (i : ℕ) (_ : i ∈ range N) : Summable (fun x => ‖reefPay i x‖) :=
    (reef_pay_bounded i).norm
  rw [← Summable.tsum_finsetSum h]
  exact (summable_sum h).tsum_le_tsum (reef_pay_all N) (reef_cost_sum c)

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefEarly (n y : ℕ) :=
  if reefLate y then (0:ℝ) else newTrit n y

lemma reef_push (n : ℕ) : reefEarly n = pushed (turn^[n]) (reefPay n) := by
  funext y
  rw [reefEarly,pushed]
  by_cases a : reefLate y
  · rw [ite_eq_left a,← tsum_zero (α:=ℝ) (β:=ℕ)]
    refine tsum_congr fun x => ?_
    unfold delivered
    split
    · rename_i h
      rw [reefPay,h,ite_eq_left a]
    rfl
  rw [ite_eq_right a,piece_all]
  refine tsum_congr fun x => ?_
  unfold delivered tritPiece pieceTo
  split
  · rename_i h
    rw [reefPay,h,ite_eq_right a]
  rfl

theorem reef_early (c : AdjacentBound C) :
    Summable (fun b : ℕ × ℕ => ‖reefEarly b.1 b.2‖) := by
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro n
    change Summable (fun y => ‖reefEarly n y‖)
    rw [reef_push]
    exact (pushed_series _ (reef_pay_bounded n)).norm
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun y => norm_nonneg _)
    (fun n => ?_) (reef_payments c)
  change ∑' y, ‖reefEarly n y‖ ≤ _
  rw [reef_push]
  exact pushed_abs_total _ (reef_pay_bounded n)

noncomputable def reefRow (y : ℕ) := ∑' n, ‖reefEarly n y‖

lemma reef_row_nn (y : ℕ) : 0 ≤ reefRow y := tsum_nonneg fun _ => norm_nonneg _

theorem reef_rows (c : AdjacentBound C) : Summable reefRow :=
  (reef_early c).prod_symm.prod

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefCover (y : ℕ) := reefBase y + reefRow y

lemma reef_cover_nn (y : ℕ) : 0 ≤ reefCover y :=
  add_nonneg (reef_base_nn y) (reef_row_nn y)

lemma reef_cover_sum (p : DepthBound C) : Summable reefCover :=
  (reef_base_sum p).add (reef_rows (reef_adjacent p))

lemma reef_half_error (p : DepthBound C) (a : ¬reefLate y) (n : ℕ) :
    ‖onHalf n y - onHalf 0 y‖ ≤ reefRow y := by
  have he : (∑ i ∈ range n, reefEarly i y) = onHalf n y - onHalf 0 y := by
    simp only [reefEarly,ite_eq_right a,newTrit]
    exact sum_range_sub (fun k => onHalf k y) n
  have hs : Summable (fun i => ‖reefEarly i y‖) := (reef_early (reef_adjacent p)).prod_symm.prod_factor y
  rw [← he]
  exact (norm_sum_le ..).trans (hs.sum_le_tsum _ (fun _ _ => norm_nonneg _))

/-- The maximum downward displacement relative to the physical
depth has one summable majorant, uniform over the added depths. -/
theorem reef_down (p : DepthBound C) (n y : ℕ) :
    onHalf 0 y - onHalf n y ≤ reefCover y := by
  by_cases a : reefLate y
  · have g : onHalf 0 y ≤ TaoDensity.H y := by
      unfold onHalf
      split
      · exact le_rfl
      exact H_nonneg _
    rw [reefCover,reefBase,ite_eq_left a]
    exact (sub_le_self _ (on_half_nonneg n y)).trans (g.trans (le_add_of_nonneg_right (reef_row_nn _)))
  have h := reef_half_error p a n
  rw [norm_sub_rev,Real.norm_eq_abs] at h
  exact ((le_abs_self _).trans h).trans (le_add_of_nonneg_left (reef_base_nn _))

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

noncomputable def reefEnvelope (y : ℕ) := reefCover y + pushed T reefCover y

lemma reef_parent_nn (y : ℕ) : 0 ≤ pushed T reefCover y := by
  apply tsum_nonneg
  intro x
  unfold delivered
  split
  · exact reef_cover_nn _
  exact le_rfl

lemma reef_env_nn (y : ℕ) : 0 ≤ reefEnvelope y :=
  add_nonneg (reef_cover_nn _) (reef_parent_nn _)

lemma reef_env_sum (p : DepthBound C) : Summable reefEnvelope :=
  (reef_cover_sum p).add (pushed_series T (reef_cover_sum p))

/-- All positive integer cells. The extra depth can be arbitrary
and can be chosen separately at each cell. -/
theorem reef_all (p : DepthBound C) (n y : ℕ) :
    TaoDensity.H y - shiftedH n y ≤ reefEnvelope y := by
  change shiftedH 0 y - shiftedH n y ≤ _
  by_cases a : High y
  · have h := reef_down p n y
    simp only [onHalf,ite_eq_left a] at h
    exact h.trans (le_add_of_nonneg_right (reef_parent_nn _))
  refine le_trans ?_ (le_add_of_nonneg_left (reef_cover_nn y) :
    pushed T reefCover y ≤ reefEnvelope y)
  have he : pushed T reefCover y = pushAt T (fun _ => 1) reefCover (2*y+1) y := by
    simpa only [one_mul] using pushed_eq (fun _ q => shortcut_parent q)
      (fun _ => 1) reefCover (y:=y) (N:=2*y+1) (U:=T)
  rw [← incoming_low a 0 (Nat.lt_succ_self _),← incoming_low a n (Nat.lt_succ_self _),
    he,pushAt,pushAt,pushAt,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold pieceTo
  split
  · rw [← mul_sub,one_mul]
    exact (mul_le_mul_of_nonneg_left (reef_down p n x) (factor_pos x).le).trans
      (mul_le_of_le_one_left (reef_cover_nn _) (factor_le _))
  simp

/-- One convergent series controls the negative parts of the
offsets at any selection of trit depths beyond physical depth. -/
theorem reef_negative (p : DepthBound C) (d : ℕ → ℕ) :
    Summable (fun y => max (TaoDensity.H y - h (kk y + d y) y/y) 0) :=
  Summable.of_nonneg_of_le (fun _ => le_max_right ..)
    (fun y => max_le (reef_all p (d y) y) (reef_env_nn _)) (reef_env_sum p)

end CollatzConjecture.Ceiling.SparseTritDeficit

namespace CollatzConjecture.Ceiling.SparseTritDeficit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace ShortcutSparsity TritBandScreen InwardBalance PhaseHistogram
open SquareRootClock (DepthBound window_weight)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

/-- Include the intermediate low targets of the return clock. -/
def reefZone (y : ℕ) := reefLate y ∨ ∃ x, reefLate x ∧ T x = y

lemma reef_zone_size (u : S ⊆ range (2^(20*n)))
    (s : ∀ y ∈ S, reefZone y) :
    S.card ≤ 2*(1701*(1+20*(n+1)^2)*524272^(n+1)) := by
  let A := (range (2^(20*(n+1)))).filter reefLate
  have ha := reef_sparse (n:=n+1) (S:=A) (filter_subset _ _) fun _ h => (mem_filter.mp h).2
  have hb : S ⊆ A ∪ A.image T := by
    intro y hy
    have h : y < 2^(20*n) := mem_range.mp (u hy)
    rcases s y hy with v|⟨x,g,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr
        (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),v⟩)
    have t := shortcut_parent (x:=x) e
    refine mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr ?_,g⟩,e⟩)
    rw [Nat.mul_add,pow_add]
    norm_num
    omega
  exact (card_le_card hb).trans ((card_union_le ..).trans
    ((Nat.add_le_add ha (card_image_le.trans ha)).trans_eq (two_mul _).symm))

theorem reef_off (p : DepthBound C) (a : ¬reefZone y) (n : ℕ) :
    ‖shiftedH n y - TaoDensity.H y‖ ≤ reefEnvelope y := by
  change ‖shiftedH n y - shiftedH 0 y‖ ≤ _
  by_cases b : High y
  · have h := reef_half_error p (fun e => a (Or.inl e)) n
    simp only [onHalf,ite_eq_left b] at h
    exact h.trans ((le_add_of_nonneg_left (reef_base_nn _)).trans (le_add_of_nonneg_right
      (reef_parent_nn _)))
  refine le_trans ?_ (le_add_of_nonneg_left (reef_cover_nn y) :
    pushed T reefCover y ≤ reefEnvelope y)
  have he : pushed T reefCover y = pushAt T (fun _ => 1) reefCover (2*y+1) y := by
    simpa only [one_mul] using pushed_eq (fun _ q => shortcut_parent q)
      (fun _ => 1) reefCover (y:=y) (N:=2*y+1) (U:=T)
  rw [← incoming_low b 0 (Nat.lt_succ_self _),← incoming_low b n (Nat.lt_succ_self _),
    he,pushAt,pushAt,pushAt,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun x _ => ?_)
  unfold pieceTo
  split
  · rename_i e
    have g : ¬reefLate x := fun v => a (Or.inr ⟨x,v,e⟩)
    rw [← mul_sub,one_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (factor_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_le _)).trans
      ((reef_half_error p g n).trans (le_add_of_nonneg_left (reef_base_nn _)))
  simp

/-- An unconditional statement for every choice of extra depths.
The estimates use the project's h_osc. -/
theorem reef_uniform :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ y n : ℕ, TaoDensity.H y - shiftedH n y ≤ B y ∧
      (¬reefZone y → ‖shiftedH n y - TaoDensity.H y‖ ≤ B y) := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  exact ⟨reefEnvelope,reef_env_sum p,reef_env_nn,fun y n =>
    ⟨reef_all p n y,fun h => reef_off p h n⟩⟩

end CollatzConjecture.Ceiling.SparseTritDeficit
