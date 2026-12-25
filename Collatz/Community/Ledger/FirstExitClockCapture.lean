import Collatz.Community.Ledger.TaoNaturalDensity
import Collatz.Community.Ledger.NeighbourSlopeWalk
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.UniformOddTargetLimits
import Collatz.Community.Ledger.FiniteCeilingMeetings

/-
A clock estimate for the actual paths, with simultaneous capture at all heights.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# An ordinary-clock tail test for a full binary block

The fair split is the one in jtsonis's NeighbourSlopeWalk. The weighted
summability calculation later in this file adapts the resolution change
of TaoNaturalDensity.bad_summable (9e66281331dd, Apache-2.0, see NOTICE).
-/

namespace CollatzConjecture.Ceiling
open TaoDensity NeighbourSlopeWalk Finset
open scoped Classical

lemma odds_count (k x : ℕ) : odds k x = shortcutOddCount k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [odds_succ',shortcutOddCount,ih]
    simp only [Nat.even_iff]
    split <;> omega

lemma odds_le (k x : ℕ) : odds k x ≤ k := by
  rw [odds_count]
  exact shortcutOddCount_le k x

noncomputable def cost (k x : ℕ) : ℝ :=
  (7/6:ℝ)^(odds k x) + (7/6:ℝ)^(k - odds k x)

theorem cost_pair (k x : ℕ) :
    cost (k+1) x + cost (k+1) (x+2^k) = (13/6)*cost k x := by
  have a : odds (k+1) x = odds k x + shortcutStep^[k] x % 2 := rfl
  have b := odds_child k x
  have c := odds_le k x
  have v : k+1-odds k x = k-odds k x+1 := by omega
  have w : k+1-(odds k x+1) = k-odds k x := by omega
  have p : shortcutStep^[k] x % 2 = 0 ∨ shortcutStep^[k] x % 2 = 1 := by omega
  rcases p with p | p
  · have e : odds (k+1) x = odds k x := by omega
    have d : odds (k+1) (x+2^k) = odds k x + 1 := by omega
    simp only [cost,e,d,v,w,pow_succ]
    ring
  · have e : odds (k+1) x = odds k x + 1 := by omega
    have d : odds (k+1) (x+2^k) = odds k x := by omega
    simp only [cost,e,d,v,w,pow_succ]
    ring

theorem cost_sum (k : ℕ) :
    ∑ x ∈ range (2^k), cost k x = 2*(13/6:ℝ)^k := by
  induction k with
  | zero => norm_num [cost,odds]
  | succ k ih =>
    rw [pow_succ 2, mul_two, sum_range_add,← sum_add_distrib]
    simp_rw [show ∀ x, 2^k+x=x+2^k from fun x => add_comm _ _,cost_pair]
    rw [← mul_sum,ih,pow_succ]
    ring

theorem cost_shell (m : ℕ) :
    ∑ x ∈ sh m, cost m x = 2*(13/6:ℝ)^m := by
  rw [sh,sum_Ico_eq_sum_range,pow_succ,mul_two,Nat.add_sub_cancel_left,← cost_sum]
  apply sum_congr rfl
  intro i _
  have g : odds m (i+2^m) = odds m i := by simpa using (iterate_shift m i 1).1
  simp only [cost,add_comm (2^m) i,g]

def Atypical (x : ℕ) : Prop :=
  let m := Nat.log 2 x
  50*odds m x < 23*m ∨ 27*m < 50*odds m x

lemma cost_floor {m w : ℕ} (h : 27*m ≤ 50*w) :
    (543/500:ℝ)^m ≤ (7/6:ℝ)^w := by
  apply le_of_pow_le_pow_left₀ (show (50:ℕ) ≠ 0 by decide) (by positivity)
  rw [← pow_mul,mul_comm m,pow_mul,← pow_mul ((7:ℝ)/6)]
  calc ((543/500:ℝ)^50)^m ≤ ((7/6:ℝ)^27)^m :=
         pow_le_pow_left₀ (by positivity) (by norm_num) _
       _ ≤ _ := by
         rw [← pow_mul]
         exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem atypical_card (m : ℕ) :
    (((sh m).filter Atypical).card : ℝ) ≤ 2 * 2^m * (499/500:ℝ)^m := by
  let S := (sh m).filter Atypical
  have g (x : ℕ) (hx : x ∈ S) : (543/500:ℝ)^m ≤ cost m x := by
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨a1,a2⟩ := mem_Ico.mp a
    unfold Atypical at b
    rw [Nat.log_eq_of_pow_le_of_lt_pow a1 a2] at b
    unfold cost
    rcases b with q | q
    · exact (cost_floor (w:=m-odds m x) (by omega)).trans (le_add_of_nonneg_left (by positivity))
    · exact (cost_floor q.le).trans (le_add_of_nonneg_right (by positivity))
  have p : (S.card:ℝ)*(543/500:ℝ)^m ≤ 2*(13/6:ℝ)^m := by
    rw [← nsmul_eq_mul,← sum_const,← cost_shell]
    exact (sum_le_sum g).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) fun _ _ _ => by unfold cost; positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (543/500:ℝ)^m by positivity)
  refine p.trans ?_
  rw [mul_assoc (2:ℝ) (2^m),mul_assoc (2:ℝ),← mul_pow,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)

theorem atypical_summable : Summable fun n => if Atypical n then H n else 0 := by
  obtain ⟨C, hC, osc⟩ := h_osc
  let r : ℝ := 1999/2000
  have r0 : 0 < r := by dsimp [r]; norm_num
  have r1 : r < 1 := by dsimp [r]; norm_num
  have s6 : Summable fun L : ℕ => 1 / (L : ℝ) ^ 6 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have s0 := summable_geometric_of_lt_one r0.le r1
  refine shell_summable (b := 2) (by norm_num) _ (fun n => by split_ifs <;> [exact H_nonneg n; rfl])
    (fun m => 6 * r ^ m + 12 * C * 1000 ^ 6 * (1 / (m : ℝ) ^ 6))
    ((s0.mul_left 6).add (s6.mul_left _)) fun m hm => ?_
  change ∑ n ∈ sh m, _ ≤ _
  rw [← Finset.sum_filter]
  set a := m / 1000 with ha
  set K := Nat.log 3 (2 ^ m) + 1 with hK
  have p2 : (0 : ℝ) < 2 ^ m := by positivity
  have aK : a + 1 ≤ K := by
    have : 3 ^ a ≤ 2 ^ m := by
      calc 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
        _ = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega
  have K1 : 2 ^ m < 3 ^ K := Nat.lt_pow_succ_log_self (by norm_num) _
  have K2 : (3 : ℝ) ^ K ≤ 3 * 2 ^ m := by
    have : 3 ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := Nat.pow_log_le_self 3 (by positivity)
    rw [hK, pow_succ, mul_comm]
    have : (3 : ℝ) ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := by exact_mod_cast this
    linarith
  set B := (sh m).filter Atypical with hB
  have pt : ∀ b ∈ B, H b ≤ 1 / 2 ^ m * (3 ^ (a + 1) + |h (K + 1) b - h (a + 1) b| +
      if b < 3 ^ K then |h K b - h (a + 1) b| else 0) := by
    intro b hb
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    have b1' : (2 : ℝ) ^ m ≤ b := by exact_mod_cast b1
    have k1 : K ≤ kk b := by
      have := Nat.log_mono_right (b := 3) b1; unfold kk; omega
    have k2 : b < 3 ^ (K + 1) := by rw [pow_succ] at b2 ⊢; omega
    have k3 : kk b ≤ K + 1 := by
      have := Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos m; omega) k2; unfold kk; omega
    have hb0 : b < 3 ^ kk b := Nat.lt_pow_succ_log_self (by norm_num) _
    have key : h (kk b) b ≤ 3 ^ (a + 1) + |h (K + 1) b - h (a + 1) b| +
        if b < 3 ^ K then |h K b - h (a + 1) b| else 0 := by
      have l := h_le (a + 1) b
      rcases (show kk b = K ∨ kk b = K + 1 by omega) with k | k
      · rw [k] at hb0 ⊢; rw [ite_eq_left hb0]
        linarith [le_abs_self (h K b - h (a + 1) b), abs_nonneg (h (K + 1) b - h (a + 1) b)]
      · rw [k]
        have : 0 ≤ if b < 3 ^ K then |h K b - h (a + 1) b| else 0 := by split_ifs <;> positivity
        linarith [le_abs_self (h (K + 1) b - h (a + 1) b)]
    unfold H
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul (one_div_le_one_div_of_le p2 b1') key (h_nonneg _ _) (by positivity)
  refine (Finset.sum_le_sum pt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have o1 : ∑ b ∈ B, |h (K + 1) b - h (a + 1) b| ≤ 3 ^ (K + 1) * (C / ((a + 1 : ℕ) : ℝ) ^ 6) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => abs_nonneg _).trans
      (osc (a + 1) (K + 1) (by omega) (by omega))
    have b2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
    rw [Finset.mem_range]; rw [pow_succ] at b2 ⊢; omega
  have o2 : ∑ b ∈ B, (if b < 3 ^ K then |h K b - h (a + 1) b| else 0) ≤
      3 ^ K * (C / ((a + 1 : ℕ) : ℝ) ^ 6) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => abs_nonneg _).trans
      (osc (a + 1) K (by omega) aK)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have q : C / ((a + 1 : ℕ) : ℝ) ^ 6 ≤ C * 1000 ^ 6 * (1 / (m : ℝ) ^ 6) := by
    have : (m : ℝ) / 1000 ≤ ((a + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : m ≤ (a + 1) * 1000)
    calc C / ((a + 1 : ℕ) : ℝ) ^ 6 ≤ C / ((m : ℝ) / 1000) ^ 6 := by gcongr
      _ = _ := by field_simp
  have c := atypical_card m
  rw [← hB] at c
  have e3 : (3 : ℝ) ^ (a+1) * (499/500:ℝ)^m ≤ 3*r^m := by
    have big : (3:ℝ) ≤ (2003/2000:ℝ)^1000 := by
      have q := one_add_mul_le_pow (show (-2:ℝ) ≤ 3/2000 by norm_num) 500
      have h500 : (7/4:ℝ) ≤ (2003/2000:ℝ)^500 := by
        convert q using 1 <;> norm_num
      rw [show (1000:ℕ) = 500*2 by decide,pow_mul]
      exact (show (3:ℝ) ≤ (7/4:ℝ)^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h500 2)
    have e : (3:ℝ)^a ≤ (2003/2000:ℝ)^m := by
      refine (pow_le_pow_left₀ (by norm_num) big a).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ,mul_comm _ (3:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (499/500:ℝ)^m)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by dsimp [r]; norm_num) m
  have t1 : (B.card:ℝ)*3^(a+1) ≤ 2^m * (6*r^m) := by
    calc (B.card:ℝ)*3^(a+1) ≤ 2*2^m*(499/500:ℝ)^m*3^(a+1) := by gcongr
         _ = 2*2^m * (3^(a+1)*(499/500:ℝ)^m) := by ring
         _ ≤ 2*2^m * (3*r^m) := by gcongr
         _ = _ := by ring
  have t2 : (3 : ℝ) ^ (K + 1) * (C / ((a + 1 : ℕ) : ℝ) ^ 6) + 3 ^ K * (C / ((a + 1 : ℕ) : ℝ) ^ 6) ≤
      2 ^ m * (12 * C * 1000 ^ 6 * (1 / (m : ℝ) ^ 6)) := by
    calc _ = 4 * 3 ^ K * (C / ((a + 1 : ℕ) : ℝ) ^ 6) := by rw [pow_succ]; ring
      _ ≤ 4 * (3 * 2 ^ m) * (C * 1000 ^ 6 * (1 / (m : ℝ) ^ 6)) := by gcongr
      _ = _ := by ring
  rw [one_div, inv_mul_le_iff₀ p2]
  linarith

end CollatzConjecture.Ceiling

/-!
# Ordinary landing clocks on a stopped path

A full binary block starts in [2^m,2^(m+1)). If 46 to 54 percent
of its shortcut departures are odd, its ordinary time lies between
five and eleven times the drop in binary length, for m ≥ 2000.
A partial last block costs a constant depending only on the floor.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity NeighbourSlopeWalk Finset
open scoped Classical

variable {x m Y j : ℕ}

theorem actual_time (x j : ℕ) :
    collatzStep^[j + odds j x] x = T^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [odds_succ',Function.iterate_succ_apply T]
    have h : collatzStep^[1+x%2] x = T x := by
      rcases Nat.even_or_odd x with he | ho
      · rw [Nat.even_iff.mp he]
        simp [T,collatzStep,he]
      · rw [Nat.odd_iff.mp ho]
        have e : Even (3*x+1) := (((by decide : Odd 3).mul ho)).add_one
        simp [T,collatzStep,Nat.not_even_iff_odd.mpr ho,e]
    rw [show j+1+(x%2+odds j (shortcutStep x)) =
      j+odds j (T x)+(1+x%2) by change j+1+(x%2+odds j (T x)) = _; omega,
      Function.iterate_add_apply,h,ih]

lemma block_floor (x m : ℕ) (b : 2^m ≤ x) (t : ℕ) (ht : t ≤ m) :
    2^odds m x ≤ T^[t] x := by
  have h : odds m x ≤ odds t x + (m-t) := by
    have q := shortcutSlope_add t (m-t) x
    rw [Nat.add_sub_of_le ht,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,
      shortcutSlope_eq_three_pow,← pow_add] at q
    have e := (Nat.pow_right_injective (by decide : 2 ≤ 3)) q
    rw [odds_count,odds_count,e]
    exact Nat.add_le_add_left (shortcutOddCount_le ..) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  calc 2^t * 2^odds m x ≤ 2^t * 2^(odds t x+(m-t)) :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
       _ = 2^odds t x * 2^m := by rw [← pow_add,← pow_add]; congr 1; omega
       _ ≤ 3^odds t x * x := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) b
       _ ≤ _ := by
         rw [odds_count,← shortcutSlope_eq_three_pow]
         exact shortcutSlope_mul_le_shortcutIterate _ _

lemma block_bits (m x : ℕ) (hx : x ∈ sh m) :
    19*odds m x < 12*(Nat.log 2 (T^[m] x)+1) ∧
    17*Nat.log 2 (T^[m] x) < 17+27*odds m x := by
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  let w := odds m x
  let y := T^[m] x
  have slope : shortcutSlope m x = 3^w := by rw [shortcutSlope_eq_three_pow,← odds_count]
  have low : 3^w ≤ y := by
    rw [← slope]
    exact le_of_not_gt fun h => a.not_gt (by
      simpa using (shortcutIterate_lt_slope_mul_iff m x 1).mp (by rw [mul_one]; exact h))
  have hi : y < 2*3^w := by
    rw [mul_comm,← slope]
    exact (shortcutIterate_lt_slope_mul_iff ..).mpr (by rwa [← pow_succ])
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) low
  let l := Nat.log 2 y
  have l1 : 2^l ≤ y := Nat.pow_log_le_self _ y0.ne'
  have l2 : y < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  constructor
  · have p : 2^(19*w) < 2^(12*(l+1)) :=
      calc 2^(19*w) ≤ (3^12)^w := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
           _ = (3^w)^12 := by rw [← pow_mul,mul_comm 12,pow_mul]
           _ < (2^(l+1))^12 := Nat.pow_lt_pow_left (low.trans_lt l2) (by decide)
           _ = _ := by rw [← pow_mul,mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp p
  · have p : 2^(17*l) < 2^(17+27*w) :=
      calc 2^(17*l) = (2^l)^17 := by rw [mul_comm,pow_mul]
           _ < (2*3^w)^17 := Nat.pow_lt_pow_left (l1.trans_lt hi) (by decide)
           _ = 2^17*(3^17)^w := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm w]
           _ ≤ 2^17*(2^27)^w := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
           _ = _ := by rw [pow_add,pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp p

lemma good_block (x : ℕ) (hx : 2000 ≤ Nat.log 2 x) (g : ¬ Atypical x) :
    let m := Nat.log 2 x
    let l := Nat.log 2 (T^[m] x)
    5*m ≤ m + odds m x + 5*l ∧ m + odds m x + 11*l ≤ 11*m := by
  let m := Nat.log 2 x
  have h : 2000 ≤ m := hx
  have px : x ≠ 0 := by intro c; subst x; simp at hx
  have q := block_bits m x (mem_Ico.mpr
    ⟨Nat.pow_log_le_self _ px,Nat.lt_pow_succ_log_self (by decide) _⟩)
  change ¬ (50*odds m x < 23*m ∨ 27*m < 50*odds m x) at g
  dsimp only
  unfold m at *
  omega

def ClockClear (Y x t : ℕ) : Prop :=
  ∀ i < t, Y < T^[i] x ∧ ¬ Atypical (T^[i] x)

theorem clock_landing (hy : 2000 ≤ Nat.log 2 Y) (x t : ℕ) (hc : ClockClear Y x t)
    (ht : T^[t] x ≤ Y) :
    ∃ k : ℕ, collatzStep^[k] x = T^[t] x ∧ k ≤ 11*Nat.log 2 x ∧
        5*Nat.log 2 x ≤ k + 15*Nat.log 2 Y := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    by_cases hz : t = 0
    · subst t
      have h := Nat.log_mono_right (b:=2) (show x ≤ Y from ht)
      exact ⟨0,rfl,Nat.zero_le _,by omega⟩
    obtain ⟨a,b⟩ : Y < x ∧ ¬ Atypical x := hc 0 (by omega)
    have h := good_block x (hy.trans (Nat.log_mono_right a.le)) b
    dsimp only at h
    let m := Nat.log 2 x
    have mx : 2000 ≤ m := hy.trans (Nat.log_mono_right a.le)
    rcases le_or_gt t m with e | e
    · have hsmall := (block_floor x m (Nat.pow_log_le_self _ (by omega)) t e).trans ht
      have lm := Nat.le_log_of_pow_le (by decide : 1 < 2) hsmall
      change ¬ (50*odds m x < 23*m ∨ 27*m < 50*odds m x) at b
      have ho := odds_le t x
      exact ⟨t+odds t x,actual_time x t,by omega,by omega⟩
    · have q : ClockClear Y (T^[m] x) (t-m) := by
        intro i hi
        rw [← Function.iterate_add_apply]
        exact hc _ (by omega)
      have qe : T^[t-m] (T^[m] x) = T^[t] x := by
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel e.le]
      obtain ⟨k,hk,h1,h2⟩ := ih (t-m) (by omega) _ q (qe.le.trans ht)
      exact ⟨k+(m+odds m x),by rw [Function.iterate_add_apply,actual_time,hk,qe],
        by unfold m at *; omega,by unfold m at *; omega⟩

end CollatzConjecture.Ceiling

/-!
# Common clock bands for almost all odd rows

The shell summation adapts jtsonis, TaoNaturalDensity.unit_rare
(9e66281331dd). The allowed clock constants include the first odd move.
-/

namespace CollatzConjecture.Ceiling
open TaoDensity NeighbourSlopeWalk Finset
open scoped Classical

variable {N Y C x : ℕ}

def Hazard (x : ℕ) : Prop := Bad x ∨ Atypical x

theorem hazard_summable : Summable fun n => if Hazard n then H n else 0 := by
  apply Summable.of_nonneg_of_le _ _ (bad_summable.add atypical_summable)
  · intro n
    split <;> [exact H_nonneg n; exact le_rfl]
  · intro n
    have := H_nonneg n
    by_cases h : Bad n <;> by_cases q : Atypical n <;> simp [Hazard,h,q,this]

/-- All starts prime to `3`, uniformly in the sample size. -/
theorem hazard_rare (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ TripOf Hazard Y x).card : ℝ) ≤ ε * n := by
  obtain ⟨Y0, h⟩ := stopped_shell_rare Hazard (fun _ h => Or.inl h) hazard_summable (ε / 2) (by positivity)
  refine ⟨Y0, fun Y hY n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have sub : ((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ TripOf Hazard Y x) ⊆
      (Finset.range (Nat.log 2 n + 1)).biUnion fun m => (sh m).filter fun x => ¬ 3 ∣ x ∧ TripOf Hazard Y x := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right a2)), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩, b⟩⟩
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c' : (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ TripOf Hazard Y x).card : ℝ) ≤
      ∑ m ∈ Finset.range (Nat.log 2 n + 1), ε / 2 * 2 ^ m :=
    le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun m _ => h Y hY m)
  refine c'.trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ]
  nlinarith


def Band (Y N C x : ℕ) : Prop :=
  ∃ k : ℕ, collatzStep^[k] x ≤ Y ∧ k ≤ 11 * Nat.log 2 N + C ∧
    5 * Nat.log 2 N ≤ k + C

theorem unit_clock (hY : 2^2000 ≤ Y) (hx : ¬ TripOf Hazard Y x) :
    ∃ k : ℕ, collatzStep^[k] x ≤ Y ∧ k ≤ 11*Nat.log 2 x ∧
        5*Nat.log 2 x ≤ k + 15*Nat.log 2 Y := by
  have hex : ∃ t, T^[t] x ≤ Y := by
    by_contra! h
    obtain ⟨t,hb,_⟩ := path_bound (Nat.one_le_two_pow.trans hY) x h
    exact hx ⟨t,Or.inl hb,fun j _ => h j⟩
  let t := Nat.find hex
  have ht : T^[t] x ≤ Y := Nat.find_spec hex
  have hc : ClockClear Y x t := by
    have a : ∀ i < t, Y < T^[i] x := fun i hi => lt_of_not_ge (Nat.find_min hex hi)
    exact fun i hi => ⟨a i hi,fun h => hx ⟨i,Or.inr h,fun j hj => a j (by omega)⟩⟩
  have bits (w : ℕ) (h : 2^w ≤ Y) : w ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by decide) h
  obtain ⟨k,e,p,q⟩ := clock_landing (bits 2000 hY) x t hc ht
  exact ⟨k,e.le.trans ht,p,q⟩

theorem log_lift (x n a : ℕ) (h : x < 2^a*n) :
    Nat.log 2 x ≤ a + Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have p := Nat.pow_log_le_self 2 hx.ne'
  have r : 2^Nat.log 2 x < 2^(a+(Nat.log 2 n+1)) := by
    rw [pow_add]
    exact (p.trans_lt h).trans (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide) _) (Nat.two_pow_pos a))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp r
  omega

theorem log_double (x n : ℕ) (h : x ≤ 2*n) :
    Nat.log 2 x ≤ 1 + Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have p := Nat.pow_log_le_self 2 hx.ne'
  have r : 2^Nat.log 2 x < 2^(1+(Nat.log 2 n+1)) := by
    rw [pow_add,pow_one]
    exact (p.trans h).trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide) _) (by decide))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp r
  omega

theorem odd_band {a : ℕ} (hY : 2^2000 ≤ Y) (h : Odd x) (hx : x ≤ N)
    (lo : N < 2^a*x) (safe : ¬ TripOf Hazard Y (T x)) :
    Band Y N (13 + 5*a + 15*Nat.log 2 Y) x := by
  have p := T_odd h
  have l := log_lift N (T x) a
    (lo.trans_le (Nat.mul_le_mul_left _ (by omega)))
  have u := log_double (T x) N (by omega)
  obtain ⟨k,b,r,s⟩ := unit_clock hY safe
  have eq : collatzStep^[2] x = T x := by
    have e : Even (3*x+1) := (((by decide : Odd 3).mul h)).add_one
    simp [T,collatzStep,Nat.not_even_iff_odd.mpr h,e]
  exact ⟨k+2,by rw [Function.iterate_add_apply,eq];exact b,by omega,by omega⟩

noncomputable def slowRows (Y N C : ℕ) :=
  (Icc 1 N).filter (fun x => Odd x ∧ ¬ Band Y N C x)

theorem odd_clocks (ε : ℝ) (he : 0 < ε) : ∃ Y₀, ∀ Y ≥ Y₀, ∃ C, ∀ N,
    ((slowRows Y N C).card : ℝ) ≤ ε*N := by
  obtain ⟨B,h⟩ := hazard_rare (ε/4) (by positivity)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (2/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨max B (2^2000),fun Y hY => ⟨13+5*a+15*Nat.log 2 Y,fun N => ?_⟩⟩
  let S := (Icc 1 (2*N)).filter (fun x => ¬3 ∣ x ∧ TripOf Hazard Y x)
  have sub : slowRows Y N (13+5*a+15*Nat.log 2 Y) ⊆
      (Icc 1 (N/2^a)) ∪ (S.image fun y => (2*y-1)/3) := by
    intro x hx
    obtain ⟨m,o,q⟩ := mem_filter.mp hx
    obtain ⟨xm,xN⟩ := mem_Icc.mp m
    by_cases c : 2^a*x ≤ N
    · exact mem_union_left _ (mem_Icc.mpr
        ⟨xm,(Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr (by rwa [mul_comm])⟩)
    have e := T_odd o
    have bad : TripOf Hazard Y (T x) := by
      by_contra p
      exact q (odd_band ((le_max_right ..).trans hY) o xN (lt_of_not_ge c) p)
    exact mem_union_right _ (mem_image.mpr ⟨T x,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,bad⟩,by omega⟩)
  have cc := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le))
  have ub : ((Icc 1 (N/2^a)).card : ℝ) ≤ ε/2*N := by
    simp only [Nat.card_Icc,Nat.add_sub_cancel]
    have div : ((N/2^a:ℕ):ℝ)*2^a ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N (2^a)
    have t : 2 ≤ ε*2^a := by rw [mul_comm];exact ((div_lt_iff₀ he).mp ha).le
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^a)
    exact div.trans (by nlinarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) N)])
  have hS : (S.card:ℝ) ≤ ε/4*((2*N:ℕ):ℝ) := h Y ((le_max_left ..).trans hY) (2*N)
  refine (le_trans (by exact_mod_cast cc) (add_le_add ub hS)).trans ?_
  push_cast
  linarith

end CollatzConjecture.Ceiling

/-!
# Capturing a real first exit in a common ordinary clock band

The clocks accumulated on the two paths into the low set need not
coincide. A finite list of low-to-low comparisons adds a bounded
overhead, and the final tail is shared without any bound on its length.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H J C B Y a b x y z u v k : ℕ}

theorem Returns.all_low (hr : Returns Y H) (l : Low H Y x)
    (q : collatzStep^[k] x ≤ Y) : Visible k H x := by
  obtain ⟨s,hs,i,rfl,hi⟩ := l
  intro j hj
  rcases le_or_gt j i with h | h
  · exact hi j h
  have e := hr _ hs (k-i) (by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ k)])
    (j-i) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel h.le] at e

def Link (B a b : ℕ) : Prop :=
  ∃ i ≤ B, ∃ j ≤ B, Visible i B a ∧ Visible j B b ∧ collatzStep^[i] a = collatzStep^[j] b

theorem Link.mono (h : Link B a b) (p : B ≤ H) : Link H a b := by
  obtain ⟨i,hi,j,hj,u,v,e⟩ := h
  exact ⟨i,hi.trans p,j,hj.trans p,
    fun t ht => (u t ht).trans p,fun t ht => (v t ht).trans p,e⟩

theorem finite_links (Y : ℕ) :
    ∃ B, ∀ a ≤ Y, ∀ b ≤ Y, Same a b → Link B a b := by
  have ex (a b : ℕ) : ∃ K, Same a b → Link K a b := by
    by_cases h : Same a b
    · obtain ⟨H,z,⟨i,hi,u⟩,j,hj,v⟩ := h
      exact ⟨H+i+j,fun _ => ⟨i,by omega,j,by omega,fun t ht => (u t ht).trans (by omega),
        fun t ht => (v t ht).trans (by omega),hi.trans hj.symm⟩⟩
    exact ⟨0,fun c => (h c).elim⟩
  choose f h using ex
  let S := range (Y+1)
  exact ⟨S.sup (fun a => S.sup (f a)), fun a ha b hb q => (h a b q).mono
    ((le_sup (s:=S) (f:=f a) (mem_range.mpr (by omega))).trans
      (le_sup (s:=S) (f:=fun a => S.sup (f a)) (mem_range.mpr (by omega))))⟩

lemma Visible.append (u : Visible a H x) (v : Visible b H (collatzStep^[a] x)) :
    Visible (b+a) H x := by
  intro i hi
  rcases le_or_gt i a with c | c
  · exact u i c
  have h := v (i-a) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel c.le] at h

lemma Visible.mono (u : Visible a B x) (h : B ≤ H) : Visible a H x :=
  fun i hi => (u i hi).trans h

lemma Visible.edge (u : Visible a H x) : Inside H x (collatzStep^[a] x) := ⟨a,rfl,u⟩

lemma log_price (h : 0 < N) : 7 * (Nat.log 2 N : ℝ) ≤ (523/50:ℝ)*Real.log N := by
  have a : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self _ h.ne'
  have b := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at b
  have p := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))
  linarith

lemma not_stays_exit (hx : x ≤ H) (p : ¬ Stays H x) : ∃ z, Exit H x z := by
  unfold Stays at p
  push Not at p
  obtain ⟨i,q⟩ := p
  obtain ⟨z,f,_⟩ := early_exit (k:=i) hx (fun v => q.not_ge (v i le_rfl))
  exact ⟨z,f⟩

lemma timed_visit {i l t : ℕ} (h : Visible i H x)
    (m : l ≤ i)
    (upper : (i-l:ℕ) ≤ 7*Nat.log 2 N) (hn : 0 < N)
    (time : ∃ u, t = u + l ∧ collatzStep^[u] (collatzStep^[i] x) = z ∧
                  Visible u H (collatzStep^[i] x)) : Visits N H t z x := by
  obtain ⟨u,rfl,e,v⟩ := time
  have age : ((i-l:ℕ):ℝ) ≤ 7 * (Nat.log 2 N : ℝ) := by exact_mod_cast upper
  refine ⟨i-l,age.trans (log_price hn),?_,?_⟩
  · rw [show u+l+(i-l) = u+i by omega,Function.iterate_add_apply,e]
  · rw [show u+l+(i-l) = u+i by omega]
    exact h.append v

theorem paired_visits (hr : Returns Y H)
    (links : ∀ a ≤ Y, ∀ b ≤ Y, Same a b → Link B a b)
    (hn : 0 < N) (hH : B ≤ H) (lg : 2*C+B ≤ Nat.log 2 N)
    (j : Join H x y) (q : ¬ Stays H x)
    (ax : Low H Y x) (ay : Low H Y y) (kx : Band Y N C x) (ky : Band Y N C y) :
    ∃ t z : ℕ, H < collatzStep z ∧ Visits N H t z x ∧ Visits N H t z y := by
  obtain ⟨i,hix,iu,il⟩ := kx
  obtain ⟨k,hky,ku,kl⟩ := ky
  have ix := hr.all_low ax hix
  have iy := hr.all_low ay hky
  have s := ((joins ix.edge).same.symm.trans j.same).trans (joins iy.edge).same
  obtain ⟨p,hp,r,hr',v,w,e⟩ := links _ hix _ hky s
  have cx := ix.append (v.mono hH)
  have cy := iy.append (w.mono hH)
  have eq : collatzStep^[p+i] x = collatzStep^[r+k] y := by
    rw [Function.iterate_add_apply,Function.iterate_add_apply collatzStep r k,e]
  obtain ⟨z,hz⟩ := not_stays_exit (ix 0 (Nat.zero_le _)) q
  obtain ⟨u,eu,vu⟩ := hz.forces cx.edge
  let l := min (p+i) (r+k)
  refine ⟨u+l,z,hz.2,timed_visit cx (min_le_left ..) (by omega) hn
    ⟨u,rfl,eu,vu⟩,timed_visit cy (min_le_right ..) (by omega) hn ⟨u,rfl,?_,?_⟩⟩
  · rwa [← eq]
  · rw [← eq]
    exact vu

end CollatzConjecture.Ceiling

/-!
# The clock window captures the full first-exit statistic up to o(N²)

For the same odd sample as the ledger's shortExitPairs, dropping the
clock condition changes o(N²) ordered pairs. The error bound includes
all pairs that differ at even one ceiling H ≥ N.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

variable {N H J B C Y x y : ℕ}

def OpenMatch (H x y : ℕ) : Prop := Join H x y ∧ ¬ Stays H x

def Predicted (N J H x y : ℕ) : Prop :=
  Same x y ∧ ¬ Bounded x ∧ max (peak N J x) (peak N J y) ≤ H

def Sample (N x y : ℕ) : Prop := x ∈ Ico 1 N ∧ y ∈ Ico 1 N ∧ Odd x ∧ Odd y

theorem short_open (h : (x,y) ∈ shortExitPairs N H) : Sample N x y ∧ OpenMatch H x y := by
  obtain ⟨m,a,b,t,z,hz,⟨i,_,e,v⟩,j,_,f,w⟩ := mem_filter.mp h
  obtain ⟨p,q⟩ := mem_product.mp m
  refine ⟨⟨p,q,a,b⟩,⟨z,⟨t+i,e,v⟩,t+j,f,w⟩,fun s => ?_⟩
  have g := s (t+i+1)
  rw [Function.iterate_succ_apply',e] at g
  exact hz.not_ge g

theorem capture_pair (hr : Returns Y H) (q : Resolved Y H)
    (links : ∀ a ≤ Y, ∀ b ≤ Y, Same a b → Link B a b)
    (hH : N ≤ H) (hB : B ≤ N) (lg : 2*C+B ≤ Nat.log 2 N)
    (m : Sample N x y) (ok : ¬ Mismatch N J x y)
    (vx : Visible J H x → Low H Y x) (vy : Visible J H y → Low H Y y)
    (kx : Band Y N C x) (ky : Band Y N C y) :
    (OpenMatch H x y ↔ Predicted N J H x y) ∧
    ((x,y) ∈ shortExitPairs N H ↔ OpenMatch H x y) := by
  obtain ⟨mx,my,ox,oy⟩ := m
  have rel : Join H x y ↔ Same x y ∧ max (peak N J x) (peak N J y) ≤ H := by
    by_contra b
    exact ok ⟨H,hH,b⟩
  have a (h : Join H x y) := vx ((peak_le hH).mp ((max_le_iff.mp (rel.mp h).2).1))
  have b (h : Join H x y) := vy ((peak_le hH).mp ((max_le_iff.mp (rel.mp h).2).2))
  refine ⟨⟨fun ⟨j,o⟩ => ⟨j.same,mt ((a j).stays q).mpr o,(rel.mp j).2⟩,?_⟩,
    ⟨fun u => (short_open u).2,?_⟩⟩
  · rintro ⟨s,o,u⟩
    exact ⟨rel.mpr ⟨s,u⟩,fun g => o ⟨H,g⟩⟩
  · rintro ⟨j,o⟩
    have hn := (mem_Ico.mp mx).1.trans_lt (mem_Ico.mp mx).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mx,my⟩,ox,oy,
      paired_visits hr links (by omega) (hB.trans hH) lg j o (a j) (b j) kx ky⟩

lemma sample_bounds (h : x ∈ Ico 1 N) : x ∈ Icc 1 N := by
  obtain ⟨p,q⟩ := mem_Ico.mp h
  exact mem_Icc.mpr ⟨p,q.le⟩

theorem simultaneous_capture (ε : ℝ) (he : 0 < ε) : ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ M : ℕ,
    ∀ N ≥ M, ∃ E : Finset (ℕ × ℕ), (E.card : ℝ) ≤ ε*(N:ℝ)^2 ∧
    ∀ x y, Sample N x y → (x,y) ∉ E → ∀ H ≥ N,
      (OpenMatch H x y ↔ Predicted N J H x y) ∧
      ((x,y) ∈ shortExitPairs N H ↔ OpenMatch H x y) := by
  let δ := ε/5
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,Y₁,s⟩ := delayed_descent δ hd
  obtain ⟨Y₂,p⟩ := odd_clocks δ hd
  let Y := max Y₁ Y₂
  obtain ⟨C,c⟩ := p Y (le_max_right ..)
  obtain ⟨D,r⟩ := finite_returns Y
  obtain ⟨F,u⟩ := finite_decisions Y
  obtain ⟨B,h⟩ := finite_links Y
  obtain ⟨J₁,g⟩ := matrix_filtration δ hd
  refine ⟨max J₁ (2*R),fun J hJ => ?_⟩
  obtain ⟨A,z⟩ := g J (by omega)
  refine ⟨max (max A B) (max D (max F (2^(2*C+B)))),fun N hN => ?_⟩
  let I := Icc 1 N
  let U := I.filter fun x => ¬ Descent 2 R Y x
  let W := U ∪ slowRows Y N C
  have wc : (W.card:ℝ) ≤ δ*N+δ*N := by
    have a : (U.card:ℝ) ≤ δ*N := s Y (le_max_left ..) N
    exact (Nat.cast_le.mpr (card_union_le ..)).trans (by push_cast; exact add_le_add a (c N))
  let E := mistakes N J ∪ W ×ˢ I ∪ I ×ˢ W
  have ec : E.card ≤ (mistakes N J).card + W.card*N + N*W.card := by
    have v := card_union_le (mistakes N J) (W ×ˢ I)
    have w := card_union_le (mistakes N J ∪ W ×ˢ I) (I ×ˢ W)
    have ic : I.card = N := by simp [I,Nat.card_Icc]
    rw [card_product,ic] at v w
    exact w.trans (Nat.add_le_add_right v _)
  have size : (E.card:ℝ) ≤ ε*(N:ℝ)^2 := by
    calc _ ≤ ((mistakes N J).card:ℝ) + W.card*(N:ℝ) + (N:ℝ)*W.card := by exact_mod_cast ec
         _ ≤ δ*(N:ℝ)^2+(δ*N+δ*N)*N+(N:ℝ)*(δ*N+δ*N) := add_le_add
              (add_le_add (z N (by omega)) (mul_le_mul_of_nonneg_right wc (Nat.cast_nonneg _)))
              (mul_le_mul_of_nonneg_left wc (Nat.cast_nonneg _))
         _ = _ := by dsimp [δ];ring
  refine ⟨E,size,fun x y m outside H hH => ?_⟩
  obtain ⟨mx,my,ox,oy⟩ := m
  have a := sample_bounds mx
  have b := sample_bounds my
  have ok : ¬ Mismatch N J x y := fun v => outside (mem_union_left _
    (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,v⟩)))
  have ax : x ∉ W := fun v => outside (mem_union_left _
    (mem_union_right _ (mem_product.mpr ⟨v,b⟩)))
  have ay : y ∉ W := fun v => outside (mem_union_right _ (mem_product.mpr ⟨a,v⟩))
  have row (x : ℕ) (g : x ∈ I) (o : Odd x) (w : x ∉ W) :
      (Visible J H x → Low H Y x) ∧ Band Y N C x := by
    have hv : Descent 2 R Y x := by
      by_contra v
      exact w (mem_union_left _ (mem_filter.mpr ⟨g,v⟩))
    refine ⟨hv.small (by omega),?_⟩
    by_contra v
    exact w (mem_union_right _ (mem_filter.mpr ⟨g,o,v⟩))
  obtain ⟨ax',kx⟩ := row x a ox ax
  obtain ⟨ay',ky⟩ := row y b oy ay
  obtain ⟨p₁,p₂,p₃⟩ := u H (by omega)
  have lg : 2*C+B ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  exact capture_pair (r H (by omega)) ⟨p₁,p₂,p₃⟩ h hH (by omega) lg
    ⟨mx,my,ox,oy⟩ ok ax' ay' kx ky

noncomputable def missed (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico 1 N) ×ˢ (Ico 1 N)).filter fun p => Odd p.1 ∧ Odd p.2 ∧
    ∃ H ≥ N, OpenMatch H p.1 p.2 ∧ p ∉ shortExitPairs N H

/-- The ceiling can even be chosen adversarially and separately per pair. -/
theorem missed_small (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, ∀ N ≥ M,
    ((missed N).card : ℝ) ≤ ε*(N:ℝ)^2 := by
  obtain ⟨J,h⟩ := simultaneous_capture ε he
  obtain ⟨M,q⟩ := h J le_rfl
  refine ⟨M,fun N hN => ?_⟩
  obtain ⟨E,e,u⟩ := q N hN
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans e
  rintro ⟨x,y⟩ v
  obtain ⟨a,b,c,H,hH,f,t⟩ := mem_filter.mp v
  obtain ⟨m,n⟩ := mem_product.mp a
  by_contra p
  exact t ((u x y ⟨m,n,b,c⟩ p H hH).2.mpr f)

end CollatzConjecture.Ceiling
