import Collatz.Community.Ledger.PairMergeRate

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
# Uniform excess above the initial grade gap

The shifted fair-bit pair chain and the notation are those of
PairMergeRate. We adapt jump_count, positive_level_count, cap_diff,
weight_total and fold_budget there, keeping the clipping at each
positive level until after summing the geometric series.

For all dates and all starting sites (r,b), the expected absolute
grade gap differs from r by at most C*(1+(9/16)^r*sqrt(|b|)).
The same bound holds for the limiting excess and for the expected
total number of live visits to zero. In particular b=0 costs O(1)
independently of r. This is a finite-chain estimate with its
monotone limit, not a law for permanent labels. See n-daeca8a1d2
and Anton Shakov n-ee39a1208b on the scalar capacity.
-/

namespace CollatzConjecture.Ceiling.PairExcessCapacity
open Finset Filter Topology PairMergeRate
open scoped Classical

variable {i j k l m n p N : ℕ} {b : ℤ}

lemma excess_zero_pos (n : ℕ) (s : PairSite) : 0 ≤ occupation n atFold s :=
  occ_pos (f:=atFold) (fun _ => (bit_bounds _).1) n s

lemma excess_jumps (k n : ℕ) (s : PairSite) :
    occupation n (jumpAt k) s ≤ 2*((k:ℝ)+occupation n atFold s) := by
  have h := occ_mono jump_fold n s
  have p := excess_zero_pos n s
  rcases Nat.eq_zero_or_pos k with rfl|a
  · rw [Nat.cast_zero]
    linarith only [h,p]
  have e : jumpAt k = fun u => 2*(clipped k u - coinMean (clipped k) u) + 2*jumpAt 0 u :=
    funext (clipped_drop a)
  rw [e,occ_add,occ_scale n 2,occ_drop,occ_scale n 2]
  have u : clipped k s ≤ (k:ℝ) := Nat.cast_le.mpr (min_le_right ..)
  linarith only [h,u,pair_pos (f:=clipped k) (fun _ => Nat.cast_nonneg _) n s]

lemma excess_level (l : 0 < k) (n : ℕ) (s : PairSite) :
    occupation n (levelAt k) s ≤ ((gapVal k:ℝ)+2)*(1+6*k+6*occupation n atFold s) := by
  have f := finite_drift (f:=levelAt k) (V:=timer k)
    (g:=fun u => ((gapVal k:ℝ)+2)*jumpNear k u) n s
    (fun u => (timer_bounds k u).1) (timer_cost l)
  have a : occupation n (jumpNear k) s ≤ 6*k+6*occupation n atFold s := by
    have d : jumpNear k = fun u => jumpAt (k-1) u + jumpAt k u + jumpAt (k+1) u := rfl
    rw [d,occ_add,occ_add]
    have x := excess_jumps (k-1) n s
    have y := excess_jumps (k+1) n s
    rw [Nat.cast_sub l, Nat.cast_one] at x
    rw [Nat.cast_succ] at y
    linarith only [x,y,excess_jumps k n s]
  rw [occ_scale] at f
  linarith only [f,(timer_bounds k s).2,
    mul_le_mul_of_nonneg_left a (show 0 ≤ (gapVal k:ℝ)+2 by positivity)]

noncomputable def excessCap (k : ℕ) : ℝ :=
  (39/40:ℝ)^k * (1000*(k:ℝ)^2 + 90000*k + 4000000)

lemma excess_diff (l : 0 < k) :
    (39/40:ℝ)^k * (((gapVal k:ℝ)+2)*(1+6*k)) ≤ excessCap k - excessCap (k+1) := by
  have a : ((gapVal k:ℝ)+1) ≤ 4*k := by exact_mod_cast gap_line l
  have p := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ (39/40)^k*(1+6*k) by positivity)
  rw [excessCap,excessCap,Nat.cast_succ,pow_succ (39/40:ℝ) k]
  linarith only [p,show (0:ℝ) ≤ (39/40)^k by positivity,
    show (0:ℝ) ≤ k*(39/40)^k by positivity,
    show (0:ℝ) ≤ (k:ℝ)^2*(39/40)^k by positivity]

lemma excess_price (l : 0 < k) (n : ℕ) (s : PairSite) :
    (39/40:ℝ)^k * occupation n (levelAt k) s ≤
      (excessCap k - excessCap (k+1))*(1+occupation n atFold s) := by
  have a := excess_zero_pos n s
  have u : (0:ℝ) ≤ ((k:ℝ)-1)*occupation n atFold s :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast l)) a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (excess_diff l) (by linarith))
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((excess_level l n s).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [u,a]) (by positivity)

lemma excess_weighted (M n : ℕ) (s : PairSite) :
    occupation n (weightedLevels M) s ≤ 4100000*(1+occupation n atFold s) := by
  have r : weightedLevels M = fun u =>
      ∑ i ∈ range M, (39/40:ℝ)^(i+1)*levelAt (i+1) u := rfl
  rw [r,occ_sum n _ (fun i t => (39/40:ℝ)^(i+1)*levelAt (i+1) t)]
  calc
    _ ≤ ∑ i ∈ range M,
        (excessCap (i+1) - excessCap (i+1+1))*(1+occupation n atFold s) := by
      refine sum_le_sum fun i _ => ?_
      rw [occ_scale]
      exact excess_price (Nat.succ_pos i) n s
    _ ≤ _ := by
      rw [← sum_mul,sum_range_sub' (fun i => excessCap (i+1))]
      have a := excess_zero_pos n s
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      exact (sub_le_self _ (by unfold excessCap; positivity)).trans (by norm_num [excessCap])

lemma excess_step (n : ℕ) (s : PairSite) :
    occupation n stepWeight s ≤ occupation n atFold s + 4100000*(1+occupation n atFold s) := by
  let M := s.1+n
  refine le_trans ?_ (add_le_add (le_refl _) (excess_weighted M n s))
  rw [← occ_add]
  exact sum_le_sum fun i hi => compare_levels i s fun u b => step_covered
    (by have := mem_range.mp hi;unfold M;omega)

lemma excess_root (n : ℕ) (s : PairSite) :
    occupation n rootWeight s ≤ 1000000000*(1+rootWeight s+occupation n atFold s) := by
  have t := finite_drift (V:=rootWeight) (f:=fun a => 1/100*rootWeight a)
    (g:=fun a => 2*stepWeight a) n s root_weight_pos root_drift
  rw [occ_scale,occ_scale] at t
  linarith only [t,excess_step n s,root_weight_pos s,excess_zero_pos n s]

lemma excess_large (s : PairSite) :
    2000000000*atFold s ≤ rootWeight s + 2000000000*smallFold (2000000000^2) s := by
  have r := root_weight_pos s
  have d (P : Prop) : bitMark P = if P then 1 else 0 := rfl
  have a₀ : atFold s = bitMark (s.1=0 ∧ s.2 ≠ 0) := rfl
  have b₀ : smallFold (2000000000^2) s =
      bitMark (s.1=0 ∧ s.2 ≠ 0 ∧ s.2.natAbs ≤ 2000000000^2) := rfl
  by_cases a : s.1=0 ∧ s.2 ≠ 0
  · rw [a₀,d,ite_eq_left a,b₀,d]
    by_cases b : s.2.natAbs ≤ 2000000000^2
    · rw [ite_eq_left (And.intro a.1 (And.intro a.2 b))]
      exact le_add_of_nonneg_left r
    rw [ite_eq_right (fun v => b v.2.2),mul_one,mul_zero,add_zero]
    change _ ≤ (9/16:ℝ)^s.1 * Real.sqrt (s.2.natAbs:ℝ)
    rw [a.1,pow_zero,one_mul]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (not_le.mp b).le
  rw [a₀,d,ite_eq_right a,mul_zero]
  exact add_nonneg r (mul_nonneg (by norm_num) (bit_bounds _).1)

/-- The zero-gap cost has no additive dependence on the starting gap. -/
theorem excess_fold :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ s : PairSite,
      occupation n atFold s ≤ C + rootWeight s := by
  obtain ⟨A,a,h⟩ := small_total (2000000000^2)
  refine ⟨1+2*A,by linarith,fun n s => ?_⟩
  have t := occ_mono (f:=fun a => 2000000000 * atFold a)
    (g:=fun a => rootWeight a + 2000000000*smallFold (2000000000^2) a) excess_large n s
  rw [occ_scale,occ_add,occ_scale] at t
  linarith only [t,h n s,excess_root n s]

lemma excess_grows (s : PairSite) :
    Monotone (fun n => afterBits n gapSize s) := by
  intro i j h
  change afterBits i gapSize s ≤ afterBits j gapSize s
  rw [expected_gap,expected_gap]
  exact add_le_add (le_refl _) (occ_le_more (fun _ => (bit_bounds _).1) h s)

noncomputable def excessLimit (s : PairSite) : ℝ := ⨆ n : ℕ, afterBits n gapSize s

theorem excess_law :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : PairSite,
      Tendsto (fun n => afterBits n gapSize s) atTop (𝓝 (excessLimit s)) ∧
      gapSize s ≤ excessLimit s ∧ excessLimit s ≤ gapSize s + (C + rootWeight s) ∧
      ∀ n : ℕ, gapSize s ≤ afterBits n gapSize s ∧
        afterBits n gapSize s ≤ excessLimit s := by
  obtain ⟨C,c,d⟩ := excess_fold
  refine ⟨C,c,fun s => ?_⟩
  have f (n : ℕ) : afterBits n gapSize s ≤ gapSize s + (C+rootWeight s) := by
    rw [expected_gap]
    exact add_le_add (le_refl _) ((occ_mono jump_fold n s).trans (d n s))
  have b : BddAbove (Set.range fun n => afterBits n gapSize s) := by
    refine ⟨gapSize s + (C+rootWeight s),?_⟩
    rintro _ ⟨n,rfl⟩
    exact f n
  have l (n : ℕ) : afterBits n gapSize s ≤ excessLimit s :=
    le_ciSup b n
  have a (n : ℕ) : gapSize s ≤ afterBits n gapSize s := by
    rw [expected_gap]
    exact le_add_of_nonneg_right (occ_pos (fun _ => (bit_bounds _).1) n s)
  exact ⟨tendsto_atTop_ciSup (excess_grows s) b,(a 0).trans (l 0),
    ciSup_le f,fun n => ⟨a n,l n⟩⟩

theorem excess_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ,
      (r:ℝ) ≤ excessLimit (r,0) ∧ excessLimit (r,0) ≤ r + C ∧
      ∀ n : ℕ, (r:ℝ) ≤ afterBits n gapSize (r,0) ∧ afterBits n gapSize (r,0) ≤ r+C := by
  obtain ⟨C,c,d⟩ := excess_law
  refine ⟨C,c,fun r => ?_⟩
  obtain ⟨_,a,b,h⟩ := d (r,0)
  have f : rootWeight (r,0) = 0 := by
    change (9/16:ℝ)^r * Real.sqrt ((0:ℤ).natAbs:ℝ) = 0
    simp
  rw [f,add_zero] at b
  exact ⟨a,b,fun n => ⟨(h n).1,(h n).2.trans b⟩⟩

end CollatzConjecture.Ceiling.PairExcessCapacity
