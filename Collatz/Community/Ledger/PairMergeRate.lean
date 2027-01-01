import Collatz.Community.Ledger.PairChainMerge
import Collatz.Community.Ledger.UniformOddTargetLimits

/-!
# Finite quantitative merger of two shortcut trajectories

This proves a finite version of Anton Shakov's W (7), n-94f0448673,
as quoted in mali's audit n-97c83adc70. It uses jtsonis's folded
pair chain, descent theorem and moment idea from n-40799f2529.
The adjacent-label estimate on paper is also credited in that
audit to Leen, Theorem 1.2. No priority claim is intended.

* affine_block_rate: start at x+i and y+3^j i, for all i<2^k.
  Let b=(y+1)-3^j(x+1) and |b| ≤ 3^j 2^d. The fraction failing
  to meet by shortcut date k with the correct odd-count difference
  is at most C (1+j+sqrt d)/sqrt(k+1). The shift of the intercept
  from y-3^j x costs at most one extra bit.
* missed_meeting_rate, missed_meeting_lower: ordinary sample of
  starts x<N and x+u, testing just equality at shortcut date k.
  The two estimates match in order for fixed u>0 and 2^k=o(N).
* quantitative_shift, many_labels, landing_shift_rate: uniform
  upper bounds for labels invariant above a cutoff, including
  the first odd landing or no landing.

The constant is absolute and comes from existence of finitely
many descent words. No practical numerical constant is claimed.
A miss at a specified date need not persist forever.
-/

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## Finite word averages for the community pair chain

Start with the exact coin transition of jtsonis, PairChainDescent.
All estimates use the uniform distribution on a *finite* binary
tree. No measure on infinite paths or stopping theorem is needed.

Paper background: jtsonis n-40799f2529 and n-af31bd663d, and
the pair estimate W (7) cited by svenullrich n-12d3667ecd.
-/

abbrev PairSite := ℕ × ℤ
abbrev PairTest := PairSite → ℝ

variable {f g : PairTest} {s : PairSite}

noncomputable def coinMean (f : PairTest) (s : PairSite) :=
  (f (step s false) + f (step s true))/2

noncomputable def afterBits : ℕ → PairTest → PairTest
  | 0,f => f
  | n+1,f => coinMean (afterBits n f)

noncomputable def occupation (n : ℕ) (f : PairTest) (s : PairSite) :=
  ∑ t ∈ range n, afterBits t f s

noncomputable def bitMark (P : Prop) : ℝ := if P then 1 else 0

lemma bit_bounds (P : Prop) : 0 ≤ bitMark P ∧ bitMark P ≤ 1 := by
  unfold bitMark
  split <;> norm_num

lemma pair_compare (h : ∀ s, f s ≤ g s) (n : ℕ) (s : PairSite) :
    afterBits n f s ≤ afterBits n g s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    rw [afterBits,afterBits,coinMean,coinMean]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

lemma pair_const (n : ℕ) (a : ℝ) (s : PairSite) : afterBits n (fun _ => a) s = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [afterBits,coinMean,ih,ih];ring

lemma pair_pos (h : ∀ s, 0 ≤ f s) (n : ℕ) (s : PairSite) : 0 ≤ afterBits n f s :=
  (pair_const n 0 s).symm.trans_le (pair_compare (f:=fun _ => 0) h n s)

lemma after_sum (n : ℕ) (f g : PairTest) (s : PairSite) :
    afterBits n (fun u => f u + g u) s = afterBits n f s + afterBits n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [afterBits,coinMean,ih];ring

lemma after_scale (n : ℕ) (r : ℝ) (f : PairTest) (s : PairSite) :
    afterBits n (fun u => r*f u) s = r*afterBits n f s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [afterBits,coinMean,ih];ring

lemma after_diff (n : ℕ) (f g : PairTest) (s : PairSite) :
    afterBits n (fun u => f u - g u) s = afterBits n f s - afterBits n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [afterBits,coinMean,ih];ring

lemma after_last (n : ℕ) (f : PairTest) :
    afterBits n (coinMean f) = afterBits (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [afterBits,ih];rfl

lemma occ_mono (h : ∀ s, f s ≤ g s) (n : ℕ) (s : PairSite) :
    occupation n f s ≤ occupation n g s :=
  sum_le_sum fun t _ => pair_compare h t s

lemma occ_pos (h : ∀ s, 0 ≤ f s) (n : ℕ) (s : PairSite) : 0 ≤ occupation n f s :=
  sum_nonneg fun t _ => pair_pos h t _

lemma occ_add (n : ℕ) (f g : PairTest) (s : PairSite) :
    occupation n (fun u => f u + g u) s = occupation n f s + occupation n g s := by
  simp only [occupation,after_sum,sum_add_distrib]

lemma occ_scale (n : ℕ) (r : ℝ) (f : PairTest) (s : PairSite) :
    occupation n (fun u => r*f u) s = r*occupation n f s := by
  simp only [occupation,after_scale,mul_sum]

lemma occ_sum {ι : Type} (n : ℕ) (A : Finset ι) (f : ι → PairTest) (s : PairSite) :
    occupation n (fun u => ∑ i ∈ A, f i u) s = ∑ i ∈ A, occupation n (f i) s := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,occupation,pair_const,sum_const_zero]
  | @insert a A h ih => simp only [sum_insert h,occ_add,ih]

lemma occ_drop (n : ℕ) (f : PairTest) (s : PairSite) :
    occupation n (fun u => f u - coinMean f u) s = f s - afterBits n f s := by
  simp only [occupation,after_diff,after_last]
  exact sum_range_sub' (fun t => afterBits t f s) n

theorem finite_drift (n : ℕ) (s : PairSite) {V f g : PairTest}
    (a : ∀ u, 0 ≤ V u)
    (h : ∀ u, f u ≤ V u - coinMean V u + g u) :
    occupation n f s ≤ V s + occupation n g s := by
  have v := occ_mono (f:=f) (g:=fun u => V u - coinMean V u + g u) h n s
  rw [occ_add,occ_drop] at v
  exact v.trans (add_le_add (sub_le_self _ (pair_pos a n s)) le_rfl)

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## The aggregate cost of runs with the same exponent gap

At level m>0 the first differing coefficient is detected by
ν₂(3^m-1)+1 bits. The sum of these budgets is linear, with
no logarithmic factor.
-/

noncomputable def gapVal (m : ℕ) := multiplicity 2 (3^m-1 : ℕ)

lemma gap_pow (l : 0 < m) : 1 < 3^m := one_lt_pow₀ (by decide) l.ne'

lemma gap_dvd (m : ℕ) : (2:ℤ)^gapVal m ∣ (3:ℤ)^m-1 := by
  have g : (1:ℕ) ≤ 3^m := Nat.one_le_pow m 3 (by decide)
  have f := (Int.natCast_dvd_natCast.mpr (pow_multiplicity_dvd (2:ℕ) (3^m-1)))
  rw [Int.natCast_sub g] at f
  push_cast at f
  exact f

lemma gap_not (l : 0 < m) : ¬ (2:ℤ)^(gapVal m+1) ∣ (3:ℤ)^m-1 := by
  have g : ¬ (2:ℕ)^(gapVal m+1) ∣ (3:ℕ)^m-1 := by
    rw [Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.sub_ne_zero_of_lt (gap_pow l))]
    exact not_le.mpr (Nat.lt_succ_self _)
  rw [← Int.natCast_dvd_natCast,Int.natCast_sub (gap_pow l).le] at g
  push_cast at g
  exact g

lemma gap_even (m : ℕ) : (2:ℤ) ∣ (3:ℤ)^m-1 := by
  have a : Odd ((3:ℤ)^m) := Odd.pow (show Odd (3:ℤ) from ⟨1,rfl⟩)
  obtain ⟨k,s⟩ := a
  exact ⟨k,by omega⟩

lemma gap_pos (l : 0 < m) : 0 < gapVal m := by
  by_contra! h
  have t := gap_not l
  rw [Nat.eq_zero_of_le_zero h,zero_add,pow_one] at t
  exact t (gap_even m)

lemma gap_upper (l : 0 < m) : gapVal m ≤ 2 + multiplicity 2 m := by
  rcases Nat.even_or_odd m with a|a
  · have t := Nat.multiplicity_pow_two_sub_one (by decide : 1 < 3)
      (by decide) l.ne' a
    have q : multiplicity (2:ℕ) (3+1) = 2 := by
      rw [show (3:ℕ)+1=2^2 by decide,Nat.multiplicity_pow,Nat.multiplicity_self (by decide)]
    rw [q,show (3:ℕ)-1=2 by decide,Nat.multiplicity_self (by decide)] at t
    unfold gapVal
    omega
  suffices gapVal m < 2 by omega
  by_contra! h
  obtain ⟨i,rfl⟩ := a
  have g : (4:ℤ) ∣ (3:ℤ)^(2*i+1)-1 :=
    (pow_dvd_pow (2:ℤ) h).trans (gap_dvd _)
  have q : (3:ℤ)^(2*i+1) % 4 = 3 := by
    have z : ((3:ℤ)^2)^i ≡ 1 [ZMOD 4] := by
      simpa only [one_pow] using (show (3:ℤ)^2 ≡ 1 [ZMOD 4] by decide).pow i
    rw [pow_succ,pow_mul,Int.mul_emod,show ((3:ℤ)^2)^i%4=1%4 from z]
    norm_num
  omega

lemma sum_val (n : ℕ) : (∑ i ∈ range n, multiplicity 2 (i+1)) =
    multiplicity 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.multiplicity_mul
      (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),add_comm]

theorem hold_budget (n : ℕ) : (∑ i ∈ range n, (gapVal (i+1)+1)) ≤ 4*n := by
  have t := sum_le_sum (s:=range n) (fun i _ => gap_upper (Nat.succ_pos i))
  rw [sum_add_distrib,sum_val,sum_const,card_range,smul_eq_mul] at t
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have z : multiplicity 2 n.factorial ≤ n := multiplicity_factorial_le 2 n
  simp only [Nat.succ_eq_add_one] at t
  omega

lemma gap_line (l : 0 < m) : gapVal m + 1 ≤ 4*m := by
  cases m with
  | zero => omega
  | succ k =>
    exact (single_le_sum (f:=fun i => gapVal (i+1)+1) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self k))).trans (hold_budget (k+1))

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## Count jumps without assuming the waiting times are equal

A jump means only that the integer offset is odd. At positive
gap the two children have gaps one lower and one higher.
-/

noncomputable def pairLive (s : PairSite) := bitMark (s ≠ (0,0))
noncomputable def levelAt (k : ℕ) (s : PairSite) := bitMark (s.1 = k)
noncomputable def jumpAt (k : ℕ) (s : PairSite) := bitMark (s.1 = k ∧ s.2 % 2 = 1)
noncomputable def atFold (s : PairSite) := bitMark (s.1 = 0 ∧ s.2 ≠ 0)
noncomputable def gapSize (s : PairSite) : ℝ := s.1
noncomputable def clipped (k : ℕ) (s : PairSite) : ℝ := (min s.1 k : ℕ)

variable {s : PairSite}

lemma jump_fold (s : PairSite) : jumpAt 0 s ≤ atFold s := by
  by_cases a : s.1 = 0 ∧ s.2%2 = 1
  · have u : s.1 = 0 ∧ s.2 ≠ 0 := by omega
    rw [atFold,bitMark,ite_eq_left u]
    exact (bit_bounds _).2
  rw [jumpAt,bitMark,ite_eq_right a]
  exact (bit_bounds _).1

lemma gap_drift (s : PairSite) : coinMean gapSize s - gapSize s = jumpAt 0 s := by
  obtain ⟨m,b⟩ := s
  simp only [coinMean,gapSize,jumpAt,bitMark,step,Bool.false_eq_true,ite_true,ite_false]
  by_cases e : b % 2 = 0
  · simp [e]
  have o : b % 2 = 1 := by omega
  cases m with
  | zero => norm_num [e,o]
  | succ m =>
    simp [e]
    ring

theorem expected_gap (n : ℕ) (s : PairSite) :
    afterBits n gapSize s = gapSize s + occupation n (jumpAt 0) s := by
  have t := occ_drop n gapSize s
  have h : (fun x => gapSize x - coinMean gapSize x) = fun x => (-1:ℝ)*jumpAt 0 x := by
    funext x
    linarith only [gap_drift x]
  rw [h,occ_scale] at t
  linarith only [t]

lemma clipped_drop (l : 0 < k) (s : PairSite) :
    jumpAt k s = 2*(clipped k s - coinMean (clipped k) s) + 2*jumpAt 0 s := by
  obtain ⟨m,b⟩ := s
  simp only [coinMean,clipped,jumpAt,bitMark,step,Bool.false_eq_true,ite_true,ite_false]
  by_cases e : b % 2 = 0
  · simp [e]
  have o : b % 2 = 1 := by omega
  simp only [e,ite_false]
  simp only [o,and_true]
  cases m with
  | zero =>
    simp only [ite_eq_right l.ne,ite_eq_right (by omega : ¬1 ≤ 0),ite_true,
      min_eq_left (show 1 ≤ k by omega),min_eq_left (Nat.zero_le k),zero_add]
    norm_num
  | succ m =>
    simp only [ite_eq_left (show 1 ≤ m+1 by omega),ite_eq_right (Nat.succ_ne_zero m),
      Nat.add_sub_cancel]
    rcases lt_trichotomy (m+1) k with a|rfl|a
    · rw [ite_eq_right a.ne,min_eq_left a.le,min_eq_left (by omega : m ≤ k),
        min_eq_left (by omega : m+1+1 ≤ k)]
      push_cast
      ring
    · rw [ite_eq_left rfl,min_self,min_eq_left (Nat.le_succ m),min_eq_right (Nat.le_succ _)]
      push_cast
      ring
    rw [ite_eq_right a.ne',min_eq_right a.le,min_eq_right (by omega : k ≤ m),
      min_eq_right (by omega : k ≤ m+1+1)]
    ring

noncomputable def jumpBudget (n : ℕ) (s : PairSite) :=
  gapSize s + occupation n atFold s

lemma budget_nonneg (n : ℕ) (s : PairSite) : 0 ≤ jumpBudget n s :=
  add_nonneg (Nat.cast_nonneg _) (occ_pos (fun _ => (bit_bounds _).1) n s)

lemma jump_count (k n : ℕ) (s : PairSite) :
    occupation n (jumpAt k) s ≤ 2*jumpBudget n s := by
  have h := occ_mono jump_fold n s
  have p := occ_pos (f:=atFold) (fun _ => (bit_bounds _).1) n s
  have g : 0 ≤ gapSize s := Nat.cast_nonneg _
  unfold jumpBudget
  rcases Nat.eq_zero_or_pos k with rfl|a
  · linarith only [h,p,g]
  have e : jumpAt k = fun u => 2*(clipped k u - coinMean (clipped k) u) + 2*jumpAt 0 u :=
    funext (clipped_drop a)
  rw [e,occ_add,occ_scale n 2,occ_drop,occ_scale n 2]
  have u : clipped k s ≤ gapSize s := Nat.cast_le.mpr (min_le_left ..)
  linarith only [h,u,pair_pos (f:=clipped k) (fun _ => Nat.cast_nonneg _) n s]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A bounded clock for a constant positive gap

This function counts factors of two in b up to a cap v, with one
extra unit when the cap is reached. It loses exactly one unit on
average whenever b is even and v = ν₂(A) ≥ 1.
-/

noncomputable def waitBits : ℕ → ℤ → ℝ
  | 0,_ => 1
  | v+1,b => if b%2=0 then 1 + waitBits v (b/2) else 0

lemma wait_bounds (v : ℕ) (b : ℤ) : 0 ≤ waitBits v b ∧ waitBits v b ≤ (v:ℝ)+1 := by
  induction v generalizing b with
  | zero => norm_num [waitBits]
  | succ v ih =>
    rw [waitBits,Nat.cast_succ]
    split
    · constructor <;> linarith [(ih (b/2)).1,(ih (b/2)).2]
    exact ⟨le_rfl,by positivity⟩

lemma wait_odd (l : 0 < k) (t : b%2 ≠ 0) : waitBits k b = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [waitBits,ite_eq_right t]

lemma halve_dvd {a : ℤ} (e : 2 ∣ a) (n : ℕ) :
    (2:ℤ)^n ∣ a/2 ↔ (2:ℤ)^(n+1) ∣ a := by
  rw [pow_succ',← mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0),Int.mul_ediv_cancel' e]

lemma wait_drop {A : ℤ} (l : 0 < k) (g : (2:ℤ)^k ∣ A)
    (u : ¬(2:ℤ)^(k+1) ∣ A) (e : b % 2 = 0) :
    waitBits k (3*b/2) + waitBits k ((b-A)/2) = 2*(waitBits k b - 1) := by
  induction k generalizing b A with
  | zero => omega
  | succ k ih =>
    have d : 2 ∣ A := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) g
    have q := (halve_dvd d k).mpr g
    have t := mt (halve_dvd d (k+1)).mp u
    rw [show (b-A)/2 = b/2-A/2 by omega,show 3*b/2 = 3*(b/2) by omega]
    rcases Nat.eq_zero_or_pos k with rfl|a
    · norm_num at t
      norm_num [waitBits,e]
      split_ifs <;> first | omega | norm_num
    have z : 2 ∣ A/2 := dvd_trans (dvd_pow_self _ a.ne') q
    rw [waitBits,waitBits,waitBits,ite_eq_left e]
    by_cases h : b/2%2 = 0
    · rw [ite_eq_left (by omega : 3*(b/2)%2=0),ite_eq_left (by omega : (b/2-A/2)%2=0)]
      linarith only [ih a q t h]
    rw [ite_eq_right (by omega : 3*(b/2)%2≠0),ite_eq_right (by omega : (b/2-A/2)%2≠0),
      wait_odd a h]
    ring

theorem hold_drop (l : 0 < m) (t : b%2 = 0) :
    waitBits (gapVal m) (3*b/2) + waitBits (gapVal m) ((b+1-3^m)/2) =
      2*(waitBits (gapVal m) b - 1) := by
  rw [show b+1-3^m = b-(3^m-1) by ring]
  exact wait_drop (gap_pos l) (gap_dvd m) (gap_not l) t

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A bounded cost for visits to a finite set at gap zero

Use the community descent words at the finitely many offsets
in the set. Each visit has an absolute chance to merge in
bounded time. The short survival sums telescope even when
the successive chances overlap.
-/

variable {s : PairSite}

lemma live_zero (n : ℕ) : afterBits n pairLive (0,0) = 0 := by
  induction n with
  | zero => simp [afterBits,pairLive,bitMark]
  | succ n ih =>
    rw [afterBits,coinMean,show step (0,0) false = (0,0) by decide,
      show step (0,0) true = (0,0) by decide,ih]
    norm_num

lemma live_le (n : ℕ) (s : PairSite) : afterBits n pairLive s ≤ 1 :=
  (pair_compare (g:=fun _ => 1) (f:=pairLive) (fun _ => (bit_bounds _).2) n s).trans_eq
    (pair_const n 1 s)

lemma live_decreases (s : PairSite) :
    Antitone (fun n => afterBits n pairLive s) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← after_last]
  refine pair_compare (fun u => ?_) n s
  by_cases a : u = (0,0)
  · subst u
    exact (live_zero 1).le.trans_eq (live_zero 0).symm
  rw [pairLive,bitMark,ite_eq_left a]
  exact live_le 1 u

lemma reset_cost (w : List Bool) (a : w.foldl step s = (0,0)) :
    afterBits w.length pairLive s ≤ 1 - (1/2:ℝ)^w.length := by
  induction w generalizing s with
  | nil =>
    change s = (0,0) at a
    rw [a,live_zero,List.length_nil,pow_zero,sub_self]
  | cons c w ih =>
    rw [List.foldl_cons] at a
    rw [List.length_cons,afterBits,coinMean,pow_succ]
    cases c with
    | false => linarith only [ih a,live_le w.length (step s true)]
    | true => linarith only [ih a,live_le w.length (step s false)]

noncomputable def smallFold (B : ℕ) (s : PairSite) :=
  bitMark (s.1=0 ∧ s.2 ≠ 0 ∧ s.2.natAbs ≤ B)

lemma short_cost (L : ℕ) (s : PairSite) :
    occupation L pairLive s - coinMean (occupation L pairLive) s =
      pairLive s - afterBits L pairLive s := by
  have t : coinMean (occupation L pairLive) s =
      ∑ i ∈ range L, afterBits (i+1) pairLive s := by
    simp only [afterBits,coinMean,occupation,sum_div,sum_add_distrib,add_div]
  rw [t,occupation,← sum_sub_distrib]
  exact sum_range_sub' (fun t => afterBits t pairLive s) L

lemma finite_words (B : ℕ) :
    ∃ L : ℕ, ∀ b : ℤ, b.natAbs ≤ B →
      afterBits L pairLive (0,b) ≤ 1-(1/2:ℝ)^L := by
  choose w hw using PairChainDescent.reach
  let L := (Icc (-(B:ℤ)) B).sup fun b => (w b).length
  refine ⟨L,fun b e => ?_⟩
  have h : (w b).length ≤ L :=
    le_sup (f:=fun a => (w a).length) (mem_Icc.mpr (by omega))
  exact (live_decreases (0,b) h).trans ((reset_cost _ (hw b)).trans
    (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) _))

theorem small_total (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ s : PairSite, occupation n (smallFold B) s ≤ C := by
  obtain ⟨L,t⟩ := finite_words B
  have l : 0 < (1/2:ℝ)^L := by positivity
  refine ⟨(L:ℝ)/(1/2:ℝ)^L,by positivity,fun n s => ?_⟩
  have u (a : PairSite) : (1/2:ℝ)^L*smallFold B a ≤
      occupation L pairLive a - coinMean (occupation L pairLive) a := by
    rw [short_cost,smallFold,bitMark]
    split
    next v =>
      obtain ⟨m,b⟩ := a
      obtain ⟨rfl,d,f⟩ := (show m=0 ∧ b≠0 ∧ b.natAbs ≤ B from v)
      have z : pairLive (0,b) = 1 := by simp [pairLive,bitMark,d]
      linarith only [z,t b f]
    rw [mul_zero]
    exact sub_nonneg.mpr (live_decreases a (Nat.zero_le L))
  have g := occ_mono (f:=fun u => (1/2:ℝ)^L*smallFold B u)
    (g:=fun u => occupation L pairLive u - coinMean (occupation L pairLive) u) u n s
  rw [occ_scale,occ_drop] at g
  rw [le_div_iff₀ l,mul_comm]
  have z : occupation L pairLive s ≤ L := by
    simpa [occupation] using sum_le_sum (s:=range L) (fun i _ => live_le i s)
  exact g.trans ((sub_le_self _ (pair_pos (occ_pos (f:=pairLive)
    (fun _ => (bit_bounds _).1) L) n s)).trans z)

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A square-root estimate for the intercept

The coefficient of √|b| is multiplied by 9/16 at each higher
level. The additive cost then decays at least as fast as (39/40)^m.
This is the weighted moment in jtsonis n-40799f2529, with rational
bounds and a single-step drift.
-/

noncomputable def offsetRoot (b : ℤ) := Real.sqrt (b.natAbs:ℝ)
noncomputable def rootWeight (s : PairSite) :=
  (9/16:ℝ)^s.1 * offsetRoot s.2

lemma offset_pos (b : ℤ) : 0 ≤ offsetRoot b := Real.sqrt_nonneg _
lemma root_weight_pos (s : PairSite) : 0 ≤ rootWeight s :=
  mul_nonneg (by positivity) (offset_pos _)

lemma root_weight_zero : rootWeight (0,0) = 0 := by simp [rootWeight,offsetRoot]

lemma root_factor (m : ℕ) :
    (9/16:ℝ)^m * Real.sqrt ((3:ℝ)^m) ≤ (39/40:ℝ)^m := by
  have h : Real.sqrt ((3:ℝ)^m) = (Real.sqrt 3)^m := by
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  rw [h,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have f : Real.sqrt 3 ≤ 26/15 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith

lemma root_low {a b : ℤ} (q : 2*a.natAbs ≤ b.natAbs + 3^m) :
    offsetRoot a ≤ 71/100*offsetRoot b + Real.sqrt ((3:ℝ)^m) := by
  have t : (2:ℝ)*a.natAbs ≤ b.natAbs + (3:ℝ)^m := by exact_mod_cast q
  rw [offsetRoot,offsetRoot,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [t,Nat.cast_nonneg (α:=ℝ) b.natAbs,show 0 ≤ (3:ℝ)^m by positivity,
    show 0 ≤ 2*(71/100*Real.sqrt b.natAbs)*Real.sqrt ((3:ℝ)^m) by positivity]

lemma root_high {a b : ℤ} (q : 2*a.natAbs ≤ 3*b.natAbs + 3*3^m) :
    offsetRoot a ≤ 5/4*offsetRoot b + 2*Real.sqrt ((3:ℝ)^m) := by
  have t : (2:ℝ)*a.natAbs ≤ 3*b.natAbs + 3*(3:ℝ)^m := by exact_mod_cast q
  rw [offsetRoot,offsetRoot,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [t,Nat.cast_nonneg (α:=ℝ) b.natAbs,show 0 ≤ (3:ℝ)^m by positivity,
    show 0 ≤ 2*(5/4*Real.sqrt b.natAbs)*(2*Real.sqrt ((3:ℝ)^m)) by positivity]

lemma int_pow_three (m : ℕ) : (3:ℤ)^m = ((3^m:ℕ):ℤ) := by norm_cast

lemma offset_even (m : ℕ) (g : b%2=0) :
    coinMean rootWeight (m,b) ≤ 99/100*rootWeight (m,b) + 2*(39/40:ℝ)^m := by
  have a : 2*(3*b/2).natAbs ≤ 3*b.natAbs + 3*3^m := by omega
  have f := gap_even m
  have d : 2*((b+1-3^m)/2).natAbs ≤ b.natAbs + 3^m := by
    have := int_pow_three m
    have : 0 < (3:ℕ)^m := by positivity
    omega
  simp only [coinMean,rootWeight,step,g,ite_true,Bool.true_eq_false,ite_false]
  have z : 0 ≤ (9/16:ℝ)^m := by positivity
  linarith only [root_factor m,mul_le_mul_of_nonneg_left (root_high a) z,
    mul_le_mul_of_nonneg_left (root_low d) z,mul_nonneg z (offset_pos b),
    show (0:ℝ) ≤ (39/40)^m by positivity]

lemma offset_odd (m : ℕ) (g : b%2≠0) :
    coinMean rootWeight (m,b) ≤ 99/100*rootWeight (m,b) + 2*(39/40:ℝ)^m := by
  have f := gap_even m
  have d : 2*(3*(b-3^m)/2).natAbs ≤ 3*b.natAbs + 3*3^m := by
    have := int_pow_three m
    omega
  have z : 0 ≤ (9/16:ℝ)^m := by positivity
  have w := mul_le_mul_of_nonneg_left (root_high d) z
  simp only [coinMean,rootWeight,step,g,ite_false,Bool.false_eq_true,ite_true,pow_succ (9/16:ℝ) m]
  rcases Nat.eq_zero_or_pos m with rfl|a
  · have u : 2*(-3*(b+1)/2).natAbs ≤ 3*b.natAbs + 3*3^0 := by norm_num;omega
    have h := root_high u
    norm_num at w h ⊢
    linarith only [w,h,offset_pos b]
  have h : 2*((b+1)/2).natAbs ≤ b.natAbs + 3^m := by
    have : 0 < (3:ℕ)^m := by positivity
    omega
  simp only [ite_eq_left (show 1 ≤ m by omega)]
  rw [show (9/16:ℝ)^(m-1) = (16/9)*(9/16:ℝ)^m by
    conv => rhs; rw [← Nat.sub_add_cancel a,pow_succ]
    ring]
  linarith only [root_factor m,w,mul_le_mul_of_nonneg_left (root_low h) z,
    mul_nonneg z (offset_pos b),show (0:ℝ) ≤ (39/40)^m by positivity]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A bound on the number of clock steps at each positive gap

Charge even steps to a countdown. A new countdown may be
started only by a jump at an adjacent level.
-/

noncomputable def timer (k : ℕ) (s : PairSite) :=
  if s.1=k then waitBits (gapVal k) s.2 else 0

noncomputable def jumpNear (k : ℕ) (s : PairSite) :=
  jumpAt (k-1) s + jumpAt k s + jumpAt (k+1) s

lemma timer_bounds (k : ℕ) (s : PairSite) :
    0 ≤ timer k s ∧ timer k s ≤ (gapVal k:ℝ)+1 := by
  rw [timer]
  split
  · exact wait_bounds ..
  exact ⟨le_rfl,by positivity⟩

lemma timer_wait (l : 0 < k) (s : PairSite) (e : s.2%2 = 0) :
    levelAt k s = timer k s - coinMean (timer k) s := by
  obtain ⟨m,b⟩ := s
  change b%2=0 at e
  by_cases a : m=k
  · subst m
    simp only [levelAt,bitMark,timer,coinMean,step,e,ite_true,Bool.true_eq_false,ite_false]
    linarith only [hold_drop l e]
  simp [levelAt,bitMark,timer,coinMean,step,e,a]

lemma timer_far (s : PairSite) (e : s.2%2 ≠ 0)
    (a : s.1 ≠ k-1 ∧ s.1 ≠ k ∧ s.1 ≠ k+1) :
    levelAt k s = timer k s - coinMean (timer k) s := by
  obtain ⟨m,b⟩ := s
  change b%2 ≠ 0 at e
  change m ≠ k-1 ∧ m ≠ k ∧ m ≠ k+1 at a
  by_cases d : 1 ≤ m
  · simp [levelAt,bitMark,timer,coinMean,step,e,a.2.1,d,show m-1≠k by omega,show m+1≠k by omega]
  simp [levelAt,bitMark,timer,coinMean,step,e,a.2.1,d,show 1≠k by omega,show m+1≠k by omega]

lemma near_pos (k : ℕ) (s : PairSite) : 0 ≤ jumpNear k s :=
  add_nonneg (add_nonneg (bit_bounds _).1 (bit_bounds _).1) (bit_bounds _).1

lemma timer_cost (l : 0 < k) (s : PairSite) : levelAt k s ≤
    timer k s - coinMean (timer k) s + ((gapVal k:ℝ)+2)*jumpNear k s := by
  have t := mul_nonneg (show 0 ≤ (gapVal k:ℝ)+2 by positivity) (near_pos k s)
  by_cases e : s.2%2=0
  · rw [timer_wait l s e]
    exact le_add_of_nonneg_right t
  by_cases a : s.1 ≠ k-1 ∧ s.1 ≠ k ∧ s.1 ≠ k+1
  · rw [timer_far s e a]
    exact le_add_of_nonneg_right t
  have q : 1 ≤ jumpNear k s := by
    have d : s.2%2=1 := by omega
    have h : s.1=k-1 ∨ s.1=k ∨ s.1=k+1 := by omega
    simp only [jumpNear,jumpAt,bitMark,d,and_true]
    split_ifs <;> first | omega | norm_num
  have z : levelAt k s ≤ 1 := (bit_bounds _).2
  rw [coinMean]
  linarith only [z,(timer_bounds k s).1,(timer_bounds k (step s false)).2,
    (timer_bounds k (step s true)).2,
    mul_le_mul_of_nonneg_left q (show 0 ≤ (gapVal k:ℝ)+2 by positivity)]

theorem positive_level_count (l : 0 < k) (n : ℕ) (s : PairSite) :
    occupation n (levelAt k) s ≤ ((gapVal k:ℝ)+2)*(1+6*jumpBudget n s) := by
  have f := finite_drift (f:=levelAt k) (V:=timer k)
    (g:=fun u => ((gapVal k:ℝ)+2)*jumpNear k u) n s
    (fun u => (timer_bounds k u).1) (timer_cost l)
  have a : occupation n (jumpNear k) s ≤ 6*jumpBudget n s := by
    unfold jumpNear
    rw [occ_add,occ_add]
    linarith only [jump_count (k-1) n s,jump_count k n s,jump_count (k+1) n s]
  rw [occ_scale] at f
  linarith only [f,(timer_bounds k s).2,
    mul_le_mul_of_nonneg_left a (show 0 ≤ (gapVal k:ℝ)+2 by positivity)]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## Sum the positive levels

We need both an unweighted estimate through any fixed height and
a geometrically weighted estimate through every reachable height.
The latter constant is independent of the time horizon.
-/

noncomputable def lowerLevels (M : ℕ) (s : PairSite) :=
  ∑ i ∈ range M, levelAt (i+1) s

noncomputable def weightedLevels (M : ℕ) (s : PairSite) :=
  ∑ i ∈ range M, (39/40:ℝ)^(i+1)*levelAt (i+1) s

noncomputable def stepWeight (s : PairSite) :=
  (39/40:ℝ)^s.1*pairLive s

lemma lower_count (M n : ℕ) (s : PairSite) :
    occupation n (lowerLevels M) s ≤ 5*M*(1+6*jumpBudget n s) := by
  have a : ∑ i ∈ range M, ((gapVal (i+1):ℝ)+2) ≤ 5*M := by
    have q : ∑ i ∈ range M, (gapVal (i+1)+2) ≤ 5*M := by
      have u := hold_budget M
      simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at u ⊢
      omega
    exact_mod_cast q
  unfold lowerLevels
  rw [occ_sum n _ (fun i => levelAt (i+1))]
  have z := budget_nonneg n s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ => positive_level_count (by omega) n s

noncomputable def weightCap (i : ℕ) :=
  (200*(i:ℝ)+8000)*(39/40:ℝ)^i

lemma cap_diff (l : 0 < k) :
    (39/40:ℝ)^k * ((gapVal k:ℝ)+2) ≤ weightCap k - weightCap (k+1) := by
  have a : ((gapVal k:ℝ)+1) ≤ 4*k := by exact_mod_cast gap_line l
  have p := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ (39/40)^k by positivity)
  rw [weightCap,weightCap,Nat.cast_succ,pow_succ]
  linarith only [p,show (0:ℝ) ≤ (39/40)^k by positivity,
    show (0:ℝ) ≤ k*(39/40)^k by positivity]

lemma cap_total (M : ℕ) :
    ∑ i ∈ range M, (39/40:ℝ)^(i+1)*((gapVal (i+1):ℝ)+2) ≤ 8000 := by
  refine (sum_le_sum (s:=range M) (fun i _ => cap_diff (Nat.succ_pos i))).trans ?_
  rw [sum_range_sub' (fun i => weightCap (i+1))]
  exact (sub_le_self _ (by unfold weightCap;positivity)).trans (by norm_num [weightCap])

theorem weighted_count (M n : ℕ) (s : PairSite) :
    occupation n (weightedLevels M) s ≤ 8000*(1+6*jumpBudget n s) := by
  unfold weightedLevels
  rw [occ_sum n _ (fun i t => (39/40:ℝ)^(i+1)*levelAt (i+1) t)]
  have z := budget_nonneg n s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap_total M) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [occ_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (positive_level_count (by omega) n s) (by positivity)

lemma gap_move (s : PairSite) (c : Bool) : (step s c).1 ≤ s.1+1 := by
  obtain ⟨m,b⟩ := s
  rw [step]
  split_ifs <;> omega

lemma compare_levels {f g : PairTest} (n : ℕ) (s : PairSite)
    (h : ∀ u : PairSite, u.1 ≤ s.1+n → f u ≤ g u) :
    afterBits n f s ≤ afterBits n g s := by
  induction n generalizing s with
  | zero => exact h s le_rfl
  | succ n ih =>
    rw [afterBits,afterBits,coinMean,coinMean]
    have a (c : Bool) : afterBits n f (step s c) ≤ afterBits n g (step s c) :=
      ih _ fun u l => h _ (by have := gap_move s c;omega)
    exact div_le_div_of_nonneg_right (add_le_add (a _) (a _)) (by norm_num)

lemma shown_level {s : PairSite} {M : ℕ} (a : 0 < s.1) (u : s.1 ≤ M)
    (f : ℕ → ℝ) :
    (∑ i ∈ range M, f (i+1)*levelAt (i+1) s) = f s.1 := by
  rw [sum_eq_single_of_mem (s.1-1) (mem_range.mpr (by omega)),Nat.sub_add_cancel a]
  · simp [levelAt,bitMark]
  intro i _ h
  simp [levelAt,bitMark,show s.1≠i+1 by omega]

lemma step_covered {s : PairSite} {M : ℕ} (u : s.1 ≤ M) :
    stepWeight s ≤ atFold s + weightedLevels M s := by
  by_cases a : 0 < s.1
  · rw [weightedLevels,shown_level a u (fun i => (39/40:ℝ)^i),stepWeight]
    exact (mul_le_of_le_one_right (by positivity) (show pairLive s ≤ 1 from (bit_bounds _).2)).trans
      (le_add_of_nonneg_left (bit_bounds _).1)
  have g : stepWeight s = atFold s := by
    obtain ⟨m,b⟩ := s
    have t : m=0 := by exact Nat.eq_zero_of_not_pos a
    simp [stepWeight,atFold,bitMark,pairLive,t]
  rw [g]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (by positivity) (bit_bounds _).1)

theorem weight_total (n : ℕ) (s : PairSite) :
    occupation n stepWeight s ≤ occupation n atFold s + 8000*(1+6*jumpBudget n s) := by
  let M := s.1+n
  refine le_trans ?_ (add_le_add (le_refl _) (weighted_count M n s))
  rw [← occ_add]
  exact sum_le_sum fun i hi => compare_levels i s fun u b => step_covered
    (by have := mem_range.mp hi;unfold M;omega)

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A uniform bound on the number of returns to level zero

The intercept is uncontrolled at individual returns. We charge
large offsets to the accumulated square-root drift, and small
ones to the bounded success words. All bounds hold at finite n.
-/

noncomputable def pairSize (s : PairSite) := 1 + gapSize s + rootWeight s

lemma size_one (s : PairSite) : 1 ≤ pairSize s :=
  (le_add_of_nonneg_right (show 0 ≤ gapSize s from Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (root_weight_pos s))

lemma root_drift (s : PairSite) :
    1/100*rootWeight s ≤ rootWeight s - coinMean rootWeight s + 2*stepWeight s := by
  by_cases a : s = (0,0)
  · subst s
    rw [coinMean,show step (0,0) false = (0,0) by decide,
      show step (0,0) true = (0,0) by decide,root_weight_zero]
    norm_num [stepWeight,pairLive,bitMark]
  rw [stepWeight,pairLive,bitMark,ite_eq_left a,mul_one]
  obtain ⟨m,b⟩ := s
  change _ ≤ _ - _ + 2*(39/40:ℝ)^m
  by_cases g : b%2=0
  · linarith only [offset_even m g]
  linarith only [offset_odd m g]

lemma root_total_bound (n : ℕ) (s : PairSite) :
    occupation n rootWeight s ≤ 10000000*(pairSize s + occupation n atFold s) := by
  have t := finite_drift (V:=rootWeight) (f:=fun a => 1/100*rootWeight a)
    (g:=fun a => 2*stepWeight a) n s root_weight_pos root_drift
  rw [occ_scale,occ_scale] at t
  have h := weight_total n s
  unfold jumpBudget at h
  unfold pairSize
  linarith only [t,h,root_weight_pos s,show 0 ≤ gapSize s from Nat.cast_nonneg _,
    occ_pos (f:=atFold) (fun _ => (bit_bounds _).1) n s]

lemma large_fold (s : PairSite) :
    20000000*atFold s ≤ rootWeight s + 20000000*smallFold (20000000^2) s := by
  have r := root_weight_pos s
  by_cases a : s.1=0 ∧ s.2 ≠ 0
  · rw [atFold,bitMark,ite_eq_left a,smallFold,bitMark]
    by_cases b : s.2.natAbs ≤ 20000000^2
    · rw [ite_eq_left (And.intro a.1 (And.intro a.2 b))]
      exact le_add_of_nonneg_left r
    rw [ite_eq_right (fun v => b v.2.2),mul_one,mul_zero,add_zero,rootWeight,a.1,pow_zero,one_mul]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (not_le.mp b).le
  rw [atFold,bitMark,ite_eq_right a,mul_zero]
  exact add_nonneg r (mul_nonneg (by norm_num) (bit_bounds _).1)

theorem fold_budget :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ s : PairSite, jumpBudget n s ≤ C * pairSize s := by
  obtain ⟨A,a,h⟩ := small_total (20000000^2)
  refine ⟨2+2*A,by linarith,fun n s => ?_⟩
  have t := occ_mono (f:=fun a => 20000000 * atFold a)
    (g:=fun a => rootWeight a + 20000000*smallFold (20000000^2) a) large_fold n s
  rw [occ_scale,occ_add,occ_scale] at t
  have v := root_total_bound n s
  have q := mul_le_mul_of_nonneg_left (size_one s) a
  have z : gapSize s ≤ pairSize s := by unfold pairSize;linarith only [root_weight_pos s]
  unfold jumpBudget
  linarith only [t,h n s,v,q,z]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## Survival through n bits

Split the contribution at ⌊√n⌋. Above this height, use the
expected gap at each date. Below it, sum the local times. No
estimate is claimed for a single point of the residue space.
-/

lemma lower_mark {s : PairSite} {M : ℕ} (a : 0 < s.1) (u : s.1 ≤ M) :
    lowerLevels M s = 1 := by
  simpa only [one_mul,lowerLevels] using shown_level a u (fun _ => 1)

lemma survival_split (M : ℕ) (s : PairSite) :
    ((M:ℝ)+1)*pairLive s ≤ gapSize s + ((M:ℝ)+1)*(atFold s + lowerLevels M s) := by
  have h : 0 ≤ atFold s := (bit_bounds _).1
  have r : 0 ≤ lowerLevels M s := sum_nonneg fun _ _ => (bit_bounds _).1
  have z : 0 ≤ gapSize s := Nat.cast_nonneg _
  by_cases a : s.1 ≤ M
  · rcases Nat.eq_zero_or_pos s.1 with q|q
    · have u : pairLive s = atFold s := by simp [pairLive,atFold,bitMark,Prod.ext_iff,q]
      rw [u]
      exact le_add_of_nonneg_of_le z (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right r) (by positivity))
    rw [lower_mark q a]
    exact le_add_of_nonneg_of_le z (mul_le_mul_of_nonneg_left
      ((bit_bounds _).2.trans (le_add_of_nonneg_left h)) (by positivity))
  have g : (M:ℝ)+1 ≤ gapSize s := by unfold gapSize;exact_mod_cast (show M+1 ≤ s.1 by omega)
  exact (mul_le_of_le_one_right (by positivity)
    (show pairLive s ≤ 1 from (bit_bounds _).2)).trans
    (g.trans (le_add_of_nonneg_right (by positivity)))

lemma occ_le_more {f : PairTest} (h : ∀ s, 0 ≤ f s) (a : k ≤ n) (s : PairSite) :
    occupation k f s ≤ occupation n f s :=
  sum_le_sum_of_subset_of_nonneg (range_mono a) fun _ _ _ => pair_pos h _ _

lemma gap_sum (n : ℕ) (s : PairSite) :
    occupation n gapSize s ≤ n * jumpBudget n s := by
  have g (i : ℕ) (h : i ∈ range n) : afterBits i gapSize s ≤ jumpBudget n s := by
    rw [expected_gap,jumpBudget]
    exact add_le_add le_rfl ((occ_mono jump_fold i s).trans
      (occ_le_more (f:=atFold) (fun _ => (bit_bounds _).1) (mem_range.mp h).le s))
  simpa [occupation] using sum_le_sum g

lemma survival_time (n : ℕ) (s : PairSite) :
    n * afterBits n pairLive s ≤ occupation n pairLive s := by
  simpa [occupation] using sum_le_sum (s:=range n)
    (fun i h => live_decreases s (mem_range.mp h).le)

lemma survival_cut (M n : ℕ) (s : PairSite) :
    ((M:ℝ)+1)*(n * afterBits n pairLive s) ≤
      n*jumpBudget n s + ((M:ℝ)+1)*(jumpBudget n s + 5*M*(1+6*jumpBudget n s)) := by
  have t := occ_mono (f:=fun a => ((M:ℝ)+1)*pairLive a)
    (g:=fun a => gapSize a + ((M:ℝ)+1)*(atFold a + lowerLevels M a)) (survival_split M) n s
  rw [occ_scale,occ_add,occ_scale,occ_add] at t
  exact ((mul_le_mul_of_nonneg_left (survival_time n s) (by positivity)).trans t).trans
    (add_le_add (gap_sum n s) (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_left (show 0 ≤ gapSize s from Nat.cast_nonneg _))
        (lower_count M n s)) (by positivity)))

lemma survival_root (n : ℕ) (s : PairSite) :
    Real.sqrt ((n:ℝ)+1) * afterBits n pairLive s ≤ 64*(1+jumpBudget n s) := by
  have z := budget_nonneg n s
  rcases Nat.eq_zero_or_pos n with rfl|a
  · rw [Nat.cast_zero,zero_add,Real.sqrt_one,one_mul]
    linarith only [live_le 0 s,z]
  let M := n.sqrt
  have p : Real.sqrt ((n:ℝ)+1) ≤ (M:ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast
      (show n+1 ≤ (M+1)^2 from Nat.lt_succ_sqrt' n)⟩
  have l : (M:ℝ)+1 ≤ 2*n := by
    exact_mod_cast (show M+1 ≤ 2*n by have : M ≤ n := Nat.sqrt_le_self _;omega)
  have f : ((M:ℝ)+1)*M ≤ 2*n := by
    have e : (M:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
    have g : (M:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    linarith only [e,g]
  refine (mul_le_mul_of_nonneg_right p
    (pair_pos (f:=pairLive) (fun _ => (bit_bounds _).1) n s)).trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [survival_cut M n s,mul_le_mul_of_nonneg_right l z,
    mul_le_mul_of_nonneg_right f (show 0 ≤ 1+6*jumpBudget n s by positivity),
    show (0:ℝ) ≤ n by positivity,show (0:ℝ) ≤ n*jumpBudget n s by positivity]

theorem survival_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ s : PairSite,
      Real.sqrt ((n:ℝ)+1)*afterBits n pairLive s ≤ C*pairSize s := by
  obtain ⟨A,a,h⟩ := fold_budget
  refine ⟨64*(1+A),by linarith,fun n s => ?_⟩
  linarith only [survival_root n s,size_one s,h n s]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A diffusive price for the exponent gap

Allow a short initial block specifically for the offset to
contract. The gap pays only the square root of that time, even
when every bit causes a jump. We only need a second moment.
-/

noncomputable def gapSquare (s : PairSite) := (gapSize s)^2

lemma one_square_step (s : PairSite) : coinMean gapSquare s ≤ gapSquare s + 1 := by
  obtain ⟨m,b⟩ := s
  simp only [coinMean,gapSquare,gapSize,step,Bool.false_eq_true,ite_true,ite_false]
  by_cases e : b%2=0
  · simp [e]
  cases m with
  | zero => norm_num [e]
  | succ m =>
    simp [e]
    linarith

lemma after_square (n : ℕ) (s : PairSite) :
    afterBits n gapSquare s ≤ gapSquare s + n := by
  induction n with
  | zero => simp [afterBits]
  | succ n ih =>
    rw [← after_last]
    have h := pair_compare (g:=fun u => gapSquare u + 1) one_square_step n s
    rw [after_sum,pair_const] at h
    rw [Nat.cast_succ]
    linarith only [h,ih]

lemma after_cauchy (f : PairTest) (n : ℕ) (s : PairSite) :
    (afterBits n f s)^2 ≤ afterBits n (fun u => (f u)^2) s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [afterBits,afterBits,coinMean,coinMean]
    linarith only [ih (step s false),ih (step s true),
      sq_nonneg (afterBits n f (step s false)-afterBits n f (step s true))]

lemma diffusive_gap (n : ℕ) (s : PairSite) :
    afterBits n gapSize s ≤ gapSize s + Real.sqrt n := by
  have a : (afterBits n gapSize s)^2 ≤ gapSquare s + n :=
    (after_cauchy gapSize n s).trans (after_square n s)
  have f : 0 ≤ gapSize s := Nat.cast_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [gapSquare] at a
  linarith only [a,mul_nonneg f (Real.sqrt_nonneg n), Real.sq_sqrt (Nat.cast_nonneg n)]

lemma step_weight_le (s : PairSite) : stepWeight s ≤ 1 :=
  (mul_le_of_le_one_right (by positivity : 0 ≤ (39/40:ℝ)^s.1)
    (show pairLive s ≤ 1 from (bit_bounds _).2)).trans
    (pow_le_one₀ (by norm_num) (by norm_num))

lemma root_expected (n : ℕ) (s : PairSite) :
    afterBits n rootWeight s ≤ (99/100:ℝ)^n*rootWeight s + 200 := by
  have u (a : PairSite) : coinMean rootWeight a ≤ 99/100*rootWeight a + 2 := by
    linarith only [root_drift a,step_weight_le a]
  induction n with
  | zero => simp [afterBits]
  | succ n ih =>
    have h := pair_compare (g:=fun a => 99/100*rootWeight a+2) u n s
    rw [after_last,after_sum,after_scale,pair_const] at h
    rw [pow_succ]
    linarith only [ih,h]

theorem after_block (n k : ℕ) (f : PairTest) :
    afterBits (k+n) f = afterBits k (afterBits n f) := by
  induction k with
  | zero => simp [afterBits]
  | succ k ih => rw [Nat.succ_add,afterBits,ih];rfl

lemma start_cost (n : ℕ) (s : PairSite)
    (r : (99/100:ℝ)^n*rootWeight s ≤ 1) :
    afterBits n pairSize s ≤ 202 + gapSize s + Real.sqrt n := by
  unfold pairSize
  rw [after_sum,after_sum,pair_const]
  linarith only [r,root_expected n s,diffusive_gap n s]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A uniform rate with a square root of the offset bit length

If |b| ≤ 3^m 2^d, use 100d bits for the intercept. The gap
pays only √(100d). The constants are absolute and meant for
asymptotic estimates.
-/

variable {s : PairSite} {d : ℕ}

noncomputable def bitSize (s : PairSite) (d : ℕ) :=
  1 + gapSize s + Real.sqrt d

lemma bit_size_one (s : PairSite) (d : ℕ) : 1 ≤ bitSize s d :=
  (le_add_of_nonneg_right (show 0 ≤ gapSize s from Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))

lemma weight_bits (h : s.2.natAbs ≤ 3^s.1*2^d) :
    rootWeight s ≤ (2:ℝ)^d := by
  have t : (s.2.natAbs:ℝ) ≤ 3^s.1*2^d := by exact_mod_cast h
  have z : Real.sqrt (2^d:ℝ) ≤ 2^d :=
    Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)⟩
  have e := (root_factor s.1).trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt t)
    (show (0:ℝ) ≤ (9/16)^s.1 by positivity)).trans ?_
  rw [Real.sqrt_mul (by positivity),← mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) e).trans z

lemma initial_block (h : s.2.natAbs ≤ 3^s.1*2^d) :
    afterBits (100*d) pairSize s ≤ 202*bitSize s d := by
  have g : (99/100:ℝ)^(100*d)*rootWeight s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (weight_bits h) (by positivity :
      0 ≤ (99/100:ℝ)^(100*d))).trans ?_
    rw [pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have f := start_cost (100*d) s g
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num),
    show Real.sqrt 100 = 10 by norm_num] at f
  unfold bitSize
  linarith only [f,Real.sqrt_nonneg d,show 0 ≤ gapSize s from Nat.cast_nonneg _]

lemma short_time (l : n < 200*d) (s : PairSite) :
    Real.sqrt ((n:ℝ)+1)*afterBits n pairLive s ≤ 15*bitSize s d := by
  have a : (n:ℝ)+1 ≤ 200*d := by exact_mod_cast (show n+1 ≤ 200*d by omega)
  have q : Real.sqrt ((n:ℝ)+1) ≤ 15*Real.sqrt d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [a,Nat.cast_nonneg (α:=ℝ) d]
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (live_le n s)).trans (q.trans ?_)
  unfold bitSize
  linarith only [show 0 ≤ gapSize s from Nat.cast_nonneg _]

lemma long_time (k l : ℕ) (u : k ≤ l) :
    Real.sqrt (((k+l:ℕ):ℝ)+1) ≤ 2*Real.sqrt ((l:ℝ)+1) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_add]
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr u,Nat.cast_nonneg (α:=ℝ) l]

lemma long_tail {C : ℝ} (a : 1 ≤ C)
    (h : ∀ n : ℕ, ∀ s : PairSite, Real.sqrt ((n:ℝ)+1)*afterBits n pairLive s ≤ C*pairSize s)
    (f : s.2.natAbs ≤ 3^s.1*2^d) (u : 100*d ≤ n) :
    Real.sqrt (((100*d+n:ℕ):ℝ)+1)*afterBits (100*d+n) pairLive s ≤ 404*C*bitSize s d := by
  have v := pair_compare (f:=fun a => Real.sqrt ((n:ℝ)+1)*afterBits n pairLive a)
    (g:=fun a => C*pairSize a) (h n) (100*d) s
  rw [after_scale,after_scale,← after_block] at v
  have t := mul_le_mul_of_nonneg_left (initial_block f) (show 0 ≤ C by linarith)
  refine (mul_le_mul_of_nonneg_right (long_time _ _ u)
    (pair_pos (f:=pairLive) (fun _ => (bit_bounds _).1) (100*d+n) s)).trans ?_
  linarith only [v,t]

theorem uniform_pair_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : PairSite) (d n : ℕ), s.2.natAbs ≤ 3^s.1*2^d →
      Real.sqrt ((n:ℝ)+1)*afterBits n pairLive s ≤ C*bitSize s d := by
  obtain ⟨A,a,h⟩ := survival_rate
  refine ⟨404*A,by linarith,fun s d n f => ?_⟩
  rcases lt_or_ge n (200*d) with v|v
  · exact (short_time v s).trans (mul_le_mul_of_nonneg_right
      (by linarith) ((by norm_num : (0:ℝ) ≤ 1).trans (bit_size_one s d)))
  have e : 100*d + (n-100*d) = n := by omega
  have t := long_tail a h f (show 100*d ≤ n-100*d by omega)
  rwa [e] at t

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## Realizing the fair coins on every full block of integers

Use the community shifted state St. The two affine slopes need
only be odd. Exposing one bit at the left of the unread quotient
updates each slope by either 1 or 3. This also handles a swap of
the primary coordinate.
-/

def affState (s : St) (a c : ℤ) (r : ℕ) : St :=
  { s with X := s.X + a*r, Y := s.Y + c*r }

def affSlope (x a : ℤ) : ℤ := if x % 2 = 0 then 3*a else a

lemma aff_odd {a : ℤ} (h : Odd a) (x : ℤ) : Odd (affSlope x a) := by
  rw [affSlope]
  split
  · exact (show Odd (3:ℤ) from ⟨1,rfl⟩).mul h
  exact h

lemma aff_even (x a : ℤ) (r : ℕ) :
    x + a*((2*r:ℕ):ℤ) = x + 2*(a*r) := by push_cast;ring

lemma aff_step (x a : ℤ) (r : ℕ) :
    S (x + a*((2*r:ℕ):ℤ)) = S x + affSlope x a * r := by
  rw [aff_even,S,S,affSlope]
  have h : (x + 2*(a*r))%2 = x%2 := by omega
  rw [h]
  split
  · rw [mul_assoc]
    omega
  omega

lemma aff_start (s : St) (a c : ℤ) : affState s a c 0 = s := by simp [affState]

lemma aff_shift (s : St) (a c : ℤ) (r t : ℕ) :
    affState s a c (r+t) = affState (affState s a c r) a c t := by
  simp [affState,mul_add,add_assoc]

lemma aff_next (s : St) (a c : ℤ) (r : ℕ) :
    adv (affState s a c (2*r)) =
      affState (adv s) (affSlope s.X a) (affSlope s.Y c) r := by
  have x : (s.X + a*((2*r:ℕ):ℤ))%2 = s.X%2 := by rw [aff_even];omega
  have y : (s.Y + c*((2*r:ℕ):ℤ))%2 = s.Y%2 := by rw [aff_even];omega
  cases t : s.σ <;> simp only [adv,affState,t,ite_true,Bool.false_eq_true,ite_false,x,y,aff_step]

lemma aff_flip (s : St) {a c : ℤ} (u : Odd a) (v : Odd c) :
    coin (affState s a c 1) = !(coin s) := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  have h (x k : ℤ) :
      decide ((x + (2*k+1)*((1:ℕ):ℤ)) % 2 = 1) = !(decide (x % 2 = 1)) := by
    by_cases q : x%2=1
    · have a : (x + (2*k+1)*((1:ℕ):ℤ)) % 2 ≠ 1 := by omega
      simp only [decide_eq_false a,decide_eq_true q,Bool.not_true]
    have a : (x + (2*k+1)*((1:ℕ):ℤ)) % 2 = 1 := by omega
    simp only [decide_eq_true a,decide_eq_false q,Bool.not_false]
  cases t : s.σ <;> simp only [coin,affState,t,Bool.false_eq_true,ite_false,ite_true,h]

lemma aff_exchange (s : St) {a c : ℤ} (u : Odd a) (v : Odd c) (f : PairTest) :
    f (proj (adv s)) + f (proj (adv (affState s a c 1))) = 2*coinMean f (proj s) := by
  have e : proj (affState s a c 1) = proj s := rfl
  rw [proj_adv,proj_adv,aff_flip s u v,e,coinMean]
  cases coin s <;> simp only [Bool.not_true,Bool.not_false] <;> ring

lemma split_range_bits (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2*N), f i =
      (∑ i ∈ range N, f (2*i)) + ∑ i ∈ range N, f (1+2*i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ,
      add_comm 1]
    ring

theorem affine_average (n : ℕ) (s : St) {a c : ℤ} (u : Odd a) (v : Odd c) (f : PairTest) :
    ∑ i ∈ range (2^n), f (proj (adv^[n] (affState s a c i))) =
      (2:ℝ)^n * afterBits n f (proj s) := by
  induction n generalizing s a c with
  | zero => simp [aff_start,afterBits]
  | succ n ih =>
    rw [pow_succ',split_range_bits]
    simp only [Function.iterate_succ_apply,aff_shift s a c 1,aff_next]
    rw [ih _ (aff_odd u _) (aff_odd v _),ih _ (aff_odd u _) (aff_odd v _),
      ← mul_add,aff_exchange s u v,afterBits,pow_succ,mul_assoc]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open PairChainMerge
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A quantitative equal-clock merge on natural arguments

Read every consecutive block of length 2^n. The two affine
families have slopes 1 and 3^j. Equal endpoints alone would
not guarantee the same comparison on the next block.
-/

def affStart (j : ℕ) (b : ℤ) (x y : ℕ) : St :=
  ⟨j,b,false,(x:ℤ)+1,(y:ℤ)+1,0,0⟩

def Aligned (j n x y : ℕ) : Prop :=
  shortcutStep^[n] y = shortcutStep^[n] x ∧ shortcutOddCount n x = shortcutOddCount n y + j

def relation (j : ℕ) (b : ℤ) (x y : ℕ) : Prop :=
  (y:ℤ) + 1 = 3^j*((x:ℤ)+1) + b

variable {x y : ℕ}

lemma initial_relation (h : relation j b x y) : Inv j (affStart j b x y) := by
  refine ⟨fun _ => ⟨h,by simp [affStart]⟩,fun e => by simp [affStart] at e⟩

lemma aff_orbits (j n x y : ℕ) (b : ℤ) :
    let s := adv^[n] (affStart j b x y)
    s.X = ((shortcutStep^[n] x:ℕ):ℤ) + 1 ∧ s.Y = ((shortcutStep^[n] y:ℕ):ℤ) + 1 ∧
      s.kX = shortcutOddCount n x ∧ s.kY = shortcutOddCount n y := by
  induction n with
  | zero => simp [affStart,shortcutOddCount]
  | succ n ih =>
    obtain ⟨u,v,t,z⟩ := ih
    rw [Function.iterate_succ_apply']
    simp only [adv,u,v,t,z,S_succ,Function.iterate_succ_apply',shortcutOddCount_succ_last]
    refine ⟨trivial,trivial,?_,?_⟩ <;> split_ifs <;> omega

lemma aligned_state {s : St} (u : Inv j s) :
    proj s = (0,0) ↔ s.Y=s.X ∧ s.kX=s.kY+j := by
  obtain ⟨m,b,σ,X,Y,p,q⟩ := s
  simp only [proj,Prod.mk.injEq]
  cases σ with
  | false =>
    obtain ⟨a,d⟩ := u.1 rfl
    simp only at a d
    by_cases g : m=0
    · simp [g] at a ⊢
      omega
    omega
  | true =>
    obtain ⟨a,d⟩ := u.2 rfl
    simp only at a d
    by_cases g : m=0
    · simp [g] at a ⊢
      omega
    omega

lemma aff_iff (h : relation j b x y) (n : ℕ) :
    proj (adv^[n] (affStart j b x y)) = (0,0) ↔ Aligned j n x y := by
  obtain ⟨u,v,a,d⟩ := aff_orbits j n x y b
  rw [aligned_state (iter_inv (initial_relation h) n),u,v,a,d,Aligned]
  omega

lemma relation_add (h : relation j b x y) (i : ℕ) :
    relation j b (x+i) (y+3^j*i) := by
  unfold relation at *
  push_cast
  linarith only [h]

lemma block_state (j x y i : ℕ) (b : ℤ) :
    affState (affStart j b x y) 1 (3^j) i = affStart j b (x+i) (y+3^j*i) := by
  simp [affStart,affState,add_right_comm]

noncomputable def unpaired (j n x y : ℕ) :=
  ∑ i ∈ range (2^n), bitMark (¬ Aligned j n (x+i) (y+3^j*i))

theorem block_exact (h : relation j b x y) (n : ℕ) :
    unpaired j n x y = 2^n*afterBits n pairLive (j,b) := by
  have a : Odd ((3:ℤ)^j) := Odd.pow (show Odd (3:ℤ) from ⟨1,rfl⟩)
  have f := affine_average n (affStart j b x y) (show Odd (1:ℤ) from ⟨0,rfl⟩) a pairLive
  refine Eq.trans ?_ f
  refine sum_congr rfl fun i _ => ?_
  rw [block_state,pairLive,Ne,aff_iff (relation_add h i)]

theorem affine_block_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j n x y d : ℕ, ∀ b : ℤ, relation j b x y →
      b.natAbs ≤ 3^j*2^d →
      Real.sqrt ((n:ℝ)+1) * unpaired j n x y ≤
        C * (1+j+Real.sqrt d) * 2^n := by
  obtain ⟨C,c,f⟩ := uniform_pair_rate
  refine ⟨C,c,fun j n x y d b h a => ?_⟩
  have g := f (j,b) d n a
  rw [block_exact h,mul_left_comm,mul_comm (C * _)]
  exact mul_le_mul_of_nonneg_left g (by positivity)

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A quantitative replacement for the fixed-time merger input

The two estimates are simultaneous in the offset and the
sample size. They are applied below to labels with a finite
exception list, as in UniformOddTargetLimits.late_shift.
-/

open AdjacentMergeFraction

variable {u x y d : ℕ}

lemma aligned_shift (t : Aligned 0 k x y) (i : ℕ) :
    shortcutStep^[k] (x+2^k*i) = shortcutStep^[k] (y+2^k*i) := by
  obtain ⟨e,a⟩ := t
  rw [shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,e,a,Nat.add_zero]

lemma aligned_class (h : Aligned 0 k x (x+1)) : ClassMerges k x := by
  refine ⟨h.1.symm,?_⟩
  have t := aligned_shift h 1
  rwa [mul_one,add_right_comm x 1] at t

lemma unpaired_shift (k x u : ℕ) :
    unpaired 0 k x (x+u) =
      ∑ i ∈ range (2^k), bitMark (¬ Aligned 0 k (x+i) (x+i+u)) := by
  simp only [unpaired,pow_zero,one_mul,add_right_comm x u]

lemma block_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k x u d : ℕ, u ≤ 2^d →
      Real.sqrt ((k:ℝ)+1) * (∑ i ∈ range (2^k), bitMark (¬ Aligned 0 k (x+i) (x+i+u))) ≤
        C * (1+Real.sqrt d) * 2^k := by
  obtain ⟨C,c,h⟩ := affine_block_rate
  refine ⟨C,c,fun k x u d a => ?_⟩
  have t := h 0 k x (x+u) d u (by simp [relation];ring)
    (by simpa using a)
  rwa [unpaired_shift,Nat.cast_zero,add_zero] at t

lemma finite_chunks {f : ℕ → ℝ} {a B : ℝ} (p : 0 ≤ a) (b : 0 ≤ B)
    (z : ∀ i, 0 ≤ f i) (h : ∀ x : ℕ, a * ∑ i ∈ range (2^k), f (x+i) ≤ B*2^k) (N : ℕ) :
    a * ∑ i ∈ range N, f i ≤ B*(N+2^k) := by
  have t (m : ℕ) : a * ∑ i ∈ range (2^k*m), f i ≤ B*((2^k:ℝ)*m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add,mul_add,Nat.cast_succ]
      linarith only [ih,h (2^k*m)]
  have l := Nat.lt_mul_div_succ N (by positivity : 0 < 2^k)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono l.le) (fun i _ _ => z i)) p).trans ((t _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ b
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_le_add (by exact_mod_cast Nat.mul_div_le N (2^k)) le_rfl

theorem finite_shift_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k N u d : ℕ, u ≤ 2^d →
      Real.sqrt ((k:ℝ)+1) *
        (∑ x ∈ range N, bitMark (¬ Aligned 0 k x (x+u))) ≤
          C * (1+Real.sqrt d) * (N+2^k) := by
  obtain ⟨C,c,h⟩ := block_rate
  have g : 0 < C := by linarith
  refine ⟨C,c,fun k N u d a => ?_⟩
  exact finite_chunks (k:=k) (f:=fun x => bitMark (¬ Aligned 0 k x (x+u)))
    (by positivity) (by positivity) (fun _ => (bit_bounds _).1) (fun x => h k x u d a) N

lemma marked_card (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ i ∈ A, bitMark (P i) = ((A.filter P).card:ℝ) := by
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases a : P i <;> simp [bitMark,a]

theorem missed_meeting_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k N u d : ℕ, u ≤ 2^d →
      Real.sqrt ((k:ℝ)+1) *
        (((range N).filter fun x => ¬ MeetAt k u x).card:ℝ) ≤
          C * (1+Real.sqrt d) * (N+2^k) := by
  obtain ⟨C,c,h⟩ := finite_shift_rate
  refine ⟨C,c,fun k N u d a => le_trans ?_ (h k N u d a)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have f : (range N).filter (fun x => ¬ MeetAt k u x) ⊆
      (range N).filter (fun x => ¬ Aligned 0 k x (x+u)) := by
    intro x m
    obtain ⟨l,g⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨l,fun t => g t.1.symm⟩
  rw [marked_card _ (fun x => ¬ Aligned 0 k x (x+u))]
  exact Nat.cast_le.mpr (card_le_card f)

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A finite bound for eventual-invariant labels

Everything beyond the displayed initial interval keeps its label
through the first k shortcut steps. The constant in the inequality
is independent of the label, its cutoff R and the offset u.
-/

open InvariantDensity TaoDensity
variable {u x R d : ℕ} {f : ℕ → ℝ}

lemma label_time (h : ∀ a > R, f (T a) = f a) (a : 2^k*R < x) :
    f (shortcutStep^[k] x) = f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have l : x ≤ 2*T x := by
      rcases Nat.even_or_odd x with ⟨v,hv⟩|ho
      · rw [hv,← two_mul,T_even]
      rw [T_odd ho]
      omega
    rw [pow_succ',mul_assoc] at a
    have r : R ≤ 2^k*R := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Function.iterate_succ_apply,ih (show 2^k*R < shortcutStep x from
      (show 2^k*R < T x by omega))]
    exact h _ (by omega)

lemma split_shift (w : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (h : ∀ a > R, f (T a) = f a)
    (k u x : ℕ) :
    |f (x+u)-f x| ≤ bitMark (x ≤ 2^k*R) + bitMark (¬ Aligned 0 k x (x+u)) := by
  have z : |f (x+u)-f x| ≤ 1 := by rw [abs_le];constructor <;> linarith [(w x).1,(w x).2,
    (w (x+u)).1,(w (x+u)).2]
  by_cases a : x ≤ 2^k*R
  · rw [bitMark,ite_eq_left a]
    exact z.trans (le_add_of_nonneg_right (bit_bounds _).1)
  rw [bitMark,ite_eq_right a,zero_add]
  by_cases q : Aligned 0 k x (x+u)
  · rw [← label_time (k:=k) (x:=x+u) h (by omega),← label_time (k:=k) h (not_le.mp a),
      q.1,sub_self,abs_zero]
    exact (bit_bounds _).1
  rwa [bitMark,ite_eq_left q]

lemma finite_prefix (N K : ℕ) :
    (∑ x ∈ range N, bitMark (x ≤ K)) ≤ (K:ℝ)+1 := by
  rw [marked_card _ (fun x => x ≤ K)]
  have t : ((range N).filter fun x => x ≤ K) ⊆ range (K+1) :=
    fun x m => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp m).2)
  simpa using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card t)

theorem quantitative_shift :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℕ → ℝ) (R u d k N : ℕ),
      (∀ a, 0 ≤ f a ∧ f a ≤ 1) → (∀ a > R, f (T a) = f a) → u ≤ 2^d →
      dis f u N ≤
        (2^k*R+1 + C*(1+Real.sqrt d)*(N+2^k)/Real.sqrt ((k:ℝ)+1)) / N := by
  obtain ⟨C,c,h⟩ := finite_shift_rate
  refine ⟨C,c,fun f R u d k N w g a => ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have f' := sum_le_sum (s:=range N) fun x _ => split_shift w g k u x
  rw [sum_add_distrib] at f'
  refine f'.trans (add_le_add (by simpa using finite_prefix N (2^k*R))
    ((le_div_iff₀ (by positivity)).mpr ?_))
  rw [mul_comm]
  exact h k N u d a

theorem invariant_shift_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : ℕ → ℝ) (u d k N : ℕ),
      (∀ a, 0 ≤ f a ∧ f a ≤ 1) → (∀ a, f (T a) = f a) → u ≤ 2^d → 2^k ≤ N →
      Real.sqrt ((k:ℝ)+1)*dis f u N ≤ C*(1+Real.sqrt d) := by
  obtain ⟨C,c,h⟩ := quantitative_shift
  refine ⟨1+2*C,by linarith,fun f u d k N w g a l => ?_⟩
  have t := h f 0 u d k N w (fun x _ => g x) a
  push_cast at t
  have ln : 0 < N := lt_of_lt_of_le (by positivity) l
  have x : (2:ℝ)^k ≤ N := by exact_mod_cast l
  have z : Real.sqrt ((k:ℝ)+1) ≤ N := by
    refine le_trans ?_ x
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    exact (show (k:ℝ)+1 ≤ 2^k by exact_mod_cast Nat.lt_two_pow_self (n:=k)).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  have p := mul_le_mul_of_nonneg_left x (show (0:ℝ) ≤ C*(1+Real.sqrt d) by
    have : 0 < C := by linarith
    positivity)
  have v := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp t)
    (Real.sqrt_nonneg ((k:ℝ)+1))
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at v
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
  linarith only [v,p,z,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Real.sqrt_nonneg d)]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A *single* error event for every low label

The range need not be finite. For first odd landings we include
the possibility of no landing. Both the cutoff and the shift can
vary with N.
-/

open InvariantDensity TaoDensity

variable {u x R d : ℕ} {α : Type*}

lemma keep_label {F : ℕ → α} (h : ∀ a > R, F (T a) = F a) (a : 2^k*R < x) :
    F (shortcutStep^[k] x) = F x := by
  have t := label_time (f:=fun y => bitMark (F y = F x))
    (fun z l => by rw [h z l]) a
  simpa [bitMark] using t

theorem many_labels [DecidableEq α] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ℕ → α) (R u d k N : ℕ),
      (∀ a > R, F (T a) = F a) → u ≤ 2^d →
      (((range N).filter fun x => F (x+u) ≠ F x).card:ℝ) ≤
          2^k*R+1 + C*(1+Real.sqrt d)*(N+2^k)/Real.sqrt ((k:ℝ)+1) := by
  obtain ⟨C,c,h⟩ := finite_shift_rate
  refine ⟨C,c,fun F R u d k N g a => ?_⟩
  have f (x : ℕ) : bitMark (F (x+u) ≠ F x) ≤
      bitMark (x ≤ 2^k*R) + bitMark (¬ Aligned 0 k x (x+u)) := by
    by_cases v : x ≤ 2^k*R
    · rw [bitMark,bitMark,ite_eq_left v]
      exact (bit_bounds _).2.trans (le_add_of_nonneg_right (bit_bounds _).1)
    rw [show bitMark (x ≤ 2^k*R) = 0 by simp [bitMark,v],zero_add]
    by_cases q : Aligned 0 k x (x+u)
    · rw [← keep_label (k:=k) (x:=x+u) g (by omega),← keep_label (k:=k) g (not_le.mp v),q.1]
      simpa [bitMark] using (bit_bounds (¬ Aligned 0 k x (x+u))).1
    simpa [bitMark,q] using (bit_bounds (F (x+u) ≠ F x)).2
  rw [← marked_card]
  have z := sum_le_sum (s:=range N) fun x _ => f x
  rw [sum_add_distrib] at z
  refine z.trans (add_le_add (by simpa using finite_prefix N (2^k*R))
    ((le_div_iff₀ (by positivity)).mpr ?_))
  rw [mul_comm]
  exact h k N u d a

lemma same_low (R x : ℕ) (h : R < x) :
    firstOddLanding R (T x) = firstOddLanding R x := by
  have e : ∀ a, firstOddLanding R (T x) = some a ↔ firstOddLanding R x = some a :=
    fun _ => cell_late h
  cases l : firstOddLanding R x with
  | some a => exact (e a).mpr l
  | none =>
    cases t : firstOddLanding R (T x) with
    | none => rfl
    | some a => rw [(e a).mp t] at l; cases l

theorem landing_shift_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R u d k N : ℕ, u ≤ 2^d →
      (((range N).filter fun x => firstOddLanding R (x+u) ≠ firstOddLanding R x).card:ℝ) ≤
          2^k*R+1 + C*(1+Real.sqrt d)*(N+2^k)/Real.sqrt ((k:ℝ)+1) := by
  obtain ⟨C,c,h⟩ := many_labels (α:=Option ℕ)
  exact ⟨C,c,fun R u d k N => h (firstOddLanding R) R u d k N (same_low R)⟩

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A lower estimate by stopping the gap at an integer height

At height M the second moment suffices for all times n ≤ M².
Below that height, use the mean of the two successor gaps.
Even at gap zero, a nonzero offset never passes directly into
the absorbed state.
-/

variable {s : PairSite} {M : ℕ}

lemma lower_quadratic (M : ℕ) (s : PairSite) :
    4*M*gapSize s - gapSquare s ≤ (4*(M:ℝ)^2)*pairLive s := by
  by_cases a : s = (0,0)
  · subst s; simp [gapSquare,gapSize,pairLive,bitMark]
  rw [pairLive,bitMark,ite_eq_left a,gapSquare]
  linarith only [sq_nonneg (2*(M:ℝ)-gapSize s)]

lemma lower_at_height (a : n ≤ M^2) (e : s.1 = M) (l : 0 < M) :
    1 ≤ 2*afterBits n pairLive s := by
  have g : gapSize s = M := by rw [gapSize,e]
  have f := pair_compare (lower_quadratic M) n s
  rw [after_diff,after_scale,after_scale,expected_gap,g] at f
  have q := after_square n s
  rw [gapSquare,g] at q
  have t : 0 ≤ occupation n (jumpAt 0) s :=
    occ_pos (fun _ => (bit_bounds _).1) n s
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(M:ℝ)^2 by positivity)
  linarith only [f,q,show (n:ℝ) ≤ (M:ℝ)^2 by exact_mod_cast a,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) t]

lemma child_le (s : PairSite) (c : Bool) : (step s c).1 ≤ s.1+1 := by
  obtain ⟨m,b⟩ := s
  simp only [step]
  split_ifs <;> simp
  omega

theorem lower_gap (l : 0 < M) (a : n ≤ M^2) (h : s.1 ≤ M) :
    gapSize s ≤ 2*M*afterBits n pairLive s := by
  induction n generalizing s with
  | zero =>
    by_cases v : s = (0,0)
    · subst s; simp [gapSize,afterBits,pairLive,bitMark]
    simp only [afterBits,pairLive,bitMark,ite_eq_left v,mul_one,gapSize]
    exact_mod_cast (show s.1 ≤ 2*M by omega)
  | succ n ih =>
    rcases h.eq_or_lt with g|g
    · have r := mul_le_mul_of_nonneg_left (lower_at_height a g l) (Nat.cast_nonneg M)
      rw [gapSize,g]
      linarith only [r]
    have p (c : Bool) := ih (s:=step s c) (by omega) ((child_le s c).trans g)
    have v := gap_drift s
    have u : 0 ≤ jumpAt 0 s := (bit_bounds _).1
    rw [afterBits,coinMean]
    rw [coinMean] at v
    linarith only [p true,p false,u,v]

lemma lower_fold_children (a : b ≠ 0) (c : Bool) :
    (step (0,b) c).1 = 1 ∨ (step (0,b) c).1 = 0 ∧ (step (0,b) c).2 ≠ 0 := by
  cases c <;> simp only [step,pow_zero] <;> split_ifs <;> simp_all <;> omega

theorem lower_zero (l : 0 < M) (a : n ≤ M^2) (g : b ≠ 0) :
    1 ≤ 2*M*afterBits n pairLive (0,b) := by
  induction n generalizing b with
  | zero =>
    simp only [afterBits,pairLive,bitMark,ne_eq,Prod.mk.injEq,true_and,g,not_false_eq_true,
      ite_true,mul_one]
    exact_mod_cast (show 1 ≤ 2*M by omega)
  | succ n ih =>
    have f (c : Bool) : 1 ≤ 2*M*afterBits n pairLive (step (0,b) c) := by
      rcases lower_fold_children g c with e|⟨e,z⟩
      · have t := lower_gap (s:=step (0,b) c) l (show n ≤ M^2 by omega) (by omega)
        simpa [gapSize,e] using t
      rw [show step (0,b) c = (0,(step (0,b) c).2) from Prod.ext e rfl]
      exact ih (by omega) z
    rw [afterBits,coinMean]
    linarith only [f false,f true]

end CollatzConjecture.Ceiling.PairMergeRate

namespace CollatzConjecture.Ceiling.PairMergeRate
open Finset Filter Topology PairChainDescent
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

/-!
## A lower estimate for missed *endpoint* meetings

A second block handles the possible mismatch between equality
of endpoints and equality of the two slopes. No claim is made
about the eventual labels of two points missing a meeting.
-/

variable {u x y : ℕ}

lemma twice_aligned (a : MeetAt k u x) (t : MeetAt k u (x+2^k)) :
    Aligned 0 k x (x+u) := by
  refine ⟨a.symm,?_⟩
  have v (z : ℕ) : shortcutStep^[k] (z+2^k) =
      shortcutStep^[k] z + 3^shortcutOddCount k z := by
    simpa using shortcutIterate_add_two_pow_mul k z 1
  unfold MeetAt at a t
  rw [add_right_comm x (2^k),v,v,a] at t
  exact Nat.pow_right_injective (show 2 ≤ 3 by decide) (Nat.add_left_cancel t)

noncomputable def missed (k u x : ℕ) := bitMark (¬ MeetAt k u x)

lemma twice_marked (k u x : ℕ) :
    bitMark (¬ Aligned 0 k x (x+u)) ≤ missed k u x + missed k u (x+2^k) := by
  by_cases a : MeetAt k u x
  · by_cases t : MeetAt k u (x+2^k)
    · simp [bitMark,missed,a,t,twice_aligned a t]
    simpa [missed,bitMark,a,t] using (bit_bounds (¬ Aligned 0 k x (x+u))).2
  have p : 0 ≤ missed k u (x+2^k) := (bit_bounds _).1
  rw [show missed k u x = 1 by simp [missed,bitMark,a]]
  exact (bit_bounds _).2.trans (le_add_of_nonneg_right p)

theorem double_block_lower (k x : ℕ) (g : 0 < u) :
    (2:ℝ)^k ≤ 2*((k.sqrt:ℝ)+1) * (∑ i ∈ range (2^(k+1)), missed k u (x+i)) := by
  have m := lower_zero (Nat.succ_pos k.sqrt) (n:=k) (Nat.lt_succ_sqrt' k).le
    (show (u:ℤ) ≠ 0 by omega)
  rw [Nat.cast_succ] at m
  have z : relation 0 u x (x+u) := by simp [relation];ring
  have v := sum_le_sum (s:=range (2^k)) (fun i _ => twice_marked k u (x+i))
  rw [← unpaired_shift,block_exact z,sum_add_distrib] at v
  rw [pow_succ (n:=k),Nat.mul_two,sum_range_add]
  simp only [← add_assoc,add_right_comm x (2^k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity))
  linarith only [mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 2^k by positivity)]

lemma whole_block_lower (k m : ℕ) (g : 0 < u) :
    (m:ℝ)*2^k ≤ 2*((k.sqrt:ℝ)+1) * (∑ i ∈ range (2^(k+1)*m), missed k u i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,mul_add,Nat.cast_succ]
    linarith only [ih,double_block_lower k (2^(k+1)*m) g]

theorem missed_meeting_lower (k N : ℕ) (g : 0 < u) :
    (N:ℝ) ≤ 2^(k+1) + 4*((k.sqrt:ℝ)+1) *
        (((range N).filter fun x => ¬ MeetAt k u x).card:ℝ) := by
  let m := N/2^(k+1)
  have f : (N:ℝ) < 2^(k+1)*((m:ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ N (by positivity : 0 < 2^(k+1))
  have v : (∑ i ∈ range (2^(k+1)*m), missed k u i) ≤
      ∑ i ∈ range N, missed k u i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_div_le ..))
      (fun i _ _ => (bit_bounds _).1)
  have q := (whole_block_lower k m g).trans (mul_le_mul_of_nonneg_left v (by positivity))
  unfold missed at q
  rw [marked_card _ (fun x => ¬ MeetAt k u x)] at q
  rw [pow_succ] at f ⊢
  linarith only [q,f]

end CollatzConjecture.Ceiling.PairMergeRate
