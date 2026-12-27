import Collatz.Community.Ledger.HarmonicParity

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
# Cancellation above the drift height in the parity test

For Anton Shakov n-fe070cfb23 and Jack Richardson n-a380d79ad8
section 2. Uses the trit and density theorems by jtsonis based
on work of Lech Mazur, ProgressionErasure and HarmonicParity.

Write lambda=log(4/3)/2. At every shortcut date r and every
integer L>0 with log L >= lambda*r, sum chi(T^r x)/x over
each interval [2^i L, Q(i)), with Q(i) chosen arbitrarily
between 2^i L and 2^(i+1) L. The sum of the ABSOLUTE values
of these sums over any number of shells is O(sqrt(r+1)).
See parity_dyadic_windows. No convergence hypothesis is used.

* brook_rule. Apply one shortcut step and erase the single
  trit condition on the odd image. The error is uniformly
  O(1/log^2 L) on every shell, at every reading date.
* brook_barrier. The absolute value on [L,N) is bounded by
  C*(r+1)/(log L - lambda*r)^2 when N<=2L and log L>lambda*r.
  The two successor gaps are at least the old gap plus or
  minus half log 3. Use a second-difference bound.
* parity_window, brook_cut, brook_band. One can stop the
  original sum at the integer cut x^2 * 3^r <= 4^r. Both
  normalized scores retain the same liminf tests and bands.
  See parity_window_test and parity_window_cesaro. The
  required sublinear bound on this lower part remains open.
-/

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

/-- The contribution to the parity sum from one interval. -/
noncomputable def brookBand (r L N : ℕ) :=
  ∑ x ∈ Ico L N, pondBit r x/(x:ℝ)

lemma brook_size (r : ℕ) (u : 0 < L) (_v : L ≤ N) :
    |brookBand r L N| ≤ ↑(N-L)/(L:ℝ) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/(L:ℝ)) fun x h => ?_).trans_eq ?_
  · rw [abs_div,abs_of_nonneg (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
    exact div_le_div₀ zero_le_one (pond_bit_bound ..) (by positivity)
      (by exact_mod_cast (mem_Ico.mp h).1)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div]

lemma brook_cap (r : ℕ) (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) :
    |brookBand r L N| ≤ 1 :=
  (brook_size r u v).trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast (show N-L ≤ L by omega)))

noncomputable def brookHigh (r i : ℕ) := pondBit r (3*i+2)/((2*i+1:ℕ):ℝ)

noncomputable def brookPaid (r i : ℕ) :=
  (3/2:ℝ)*(pondBit r (3*i+2)/((3*i+2:ℕ):ℝ))

lemma brook_split (r : ℕ) (w : L ≤ N) :
    brookBand (r+1) (2*L) (2*N) =
      brookBand r L N / 2 + ∑ i ∈ Ico L N, brookHigh r i := by
  have a (k : ℕ) : ∑ x ∈ range (2*k), pondBit (r+1) x/(x:ℝ) =
      (∑ i ∈ range k, pondBit r i/(i:ℝ))/2 + ∑ i ∈ range k, brookHigh r i := by
    rw [sum_two_mul,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h : T (2*i+1) = 3*i+2 := by have := T_odd (odd_two_mul_add_one i);omega
    rw [← pond_step,← pond_step,T_even,h,brookHigh]
    push_cast
    ring
  rw [brookBand,sum_Ico_eq_sub _ (Nat.mul_le_mul_left 2 w),a,a,brookBand,
    sum_Ico_eq_sub _ w,sum_Ico_eq_sub _ w]
  ring

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

lemma brook_loss (r : ℕ) (u : 0 < L) (v : L ≤ i) :
    |brookHigh r i-brookPaid r i| ≤ 1/(L:ℝ)^2 := by
  let q := pondBit r (3*i+2)
  have f : brookHigh r i-brookPaid r i =
      q/((2*(i:ℝ)+1)*(6*i+4)) := by
    unfold brookHigh brookPaid q
    push_cast
    field_simp
    ring
  rw [f,abs_div,abs_of_pos (by positivity : 0 < (2*(i:ℝ)+1)*(6*i+4))]
  rw [sq]
  have z : (L:ℝ) ≤ i := by exact_mod_cast v
  exact div_le_div₀ zero_le_one (pond_bit_bound ..) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

lemma brook_fee (r : ℕ) (u : 0 < L) (_v : L ≤ N) (z : N ≤ 2*L) :
    |(∑ i ∈ Ico L N, brookHigh r i) - ∑ i ∈ Ico L N, brookPaid r i| ≤ 1/(L:ℝ) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => 1/(L:ℝ)^2)
    fun i m => brook_loss r u (mem_Ico.mp m).1).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div,sq,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
    (by exact_mod_cast (show N-L ≤ L by omega))) (by positivity)

lemma brook_paid (r : ℕ) (v : L ≤ N) :
    (∑ i ∈ Ico L N, brookPaid r i) - brookBand r (3*L) (3*N)/2 =
    3/2 * ∑ x ∈ Ico (3*L) (3*N), elmMask (3^1) 2 x * pondBit r x/(x:ℝ) := by
  have a (k : ℕ) :
      ∑ i ∈ range k, brookPaid r i =
        3/2 * ∑ x ∈ range (3*k), elmMask (3^1) 2 x * pondBit r x/(x:ℝ) +
        (∑ x ∈ range (3*k), pondBit r x/(x:ℝ))/2 := by
    rw [sum_three_mul,sum_three_mul,sum_div,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e : (3*i+2)%3=2 := by omega
    have d : (3*i+1)%3≠2 := by omega
    have b : (3*i)%3≠2 := by omega
    simp only [elmMask,pow_one,e,ite_eq_right d,ite_eq_right b,brookPaid]
    push_cast
    ring
  rw [sum_Ico_eq_sub _ v,brookBand,sum_Ico_eq_sub _ (Nat.mul_le_mul_left 3 v),
    sum_Ico_eq_sub _ (Nat.mul_le_mul_left 3 v),a,a]
  ring

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

lemma brook_abel (hc : 0 < C) (a : PondEstimate D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (l : L ≤ N) (z : N ≤ 16*L) (r : ℕ) :
    |3/2 * ∑ x ∈ Ico L N, elmMask (3^1) 2 x * pondBit r x/(x:ℝ)| ≤ 9 * elmRate 6 C t := by
  have b (x : ℕ) (g : L ≤ x) :
      |pondMask 1 2 (pondBit r) x| ≤ elmRate 6 C t/3*x := by
    have d := a _ 1 2 x u (by simpa using v) (by decide) (w.trans g) _ (pond_bit_bound r) (pond_read ..)
    rw [pow_one] at d
    linarith only [d]
  have k := elm_abel_bound (div_nonneg (elm_nn 6 hc.le t) (by norm_num : (0:ℝ) ≤ 3))
    (lt_of_lt_of_le (by positivity) w) l z b
  have q (x : ℕ) : pondMask 1 2 (pondBit r) (x+1)-pondMask 1 2 (pondBit r) x =
      elmMask (3^1) 2 x * pondBit r x := by rw [pondMask,pondMask,sum_range_succ,add_sub_cancel_left]
  simp_rw [q] at k
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith only [k,elm_nn 6 hc.le t]

theorem brook_even (hc : 0 < C) (a : PondEstimate D C)
    (u : 0 < t) (v : D ≤ t) (w : 16^t ≤ L) (l : L ≤ N) (z : N ≤ 2*L) (r : ℕ) :
    |brookBand (r+1) (2*L) (2*N) - (brookBand r L N + brookBand r (3*L) (3*N))/2| ≤
      1/L + 9 * elmRate 6 C t := by
  have h := brook_abel hc a u v (by omega : 16^t ≤ 3*L) (by omega : 3*L ≤ 3*N) (by omega) r
  rw [← brook_paid r l] at h
  have b := brook_fee r (lt_of_lt_of_le (by positivity) w) l z
  rw [brook_split r l,abs_le]
  rw [abs_le] at h b
  constructor <;> linarith only [h.1,h.2,b.1,b.2]

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

def brookHalf (i : ℕ) := (i+1)/2

lemma brook_half (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) :
    0 < brookHalf L ∧ brookHalf L ≤ L ∧ L ≤ 2*brookHalf L ∧
    brookHalf L ≤ brookHalf N ∧ brookHalf N ≤ 2*brookHalf L := by
  unfold brookHalf
  omega

lemma brook_edge (r : ℕ) (u : 0 < L) :
    |brookBand r L (2*brookHalf L)| ≤ 1/(L:ℝ) := by
  unfold brookHalf
  exact (brook_size r u (by omega : L ≤ 2*((L+1)/2))).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast (show 2*((L+1)/2)-L ≤ 1 by omega))
      (by positivity))

lemma brook_round (r : ℕ) (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) :
    |brookBand r L N - brookBand r (2*brookHalf L) (2*brookHalf N)| ≤ 2/(L:ℝ) := by
  have g : brookBand r L N - brookBand r (2*brookHalf L) (2*brookHalf N) =
      brookBand r L (2*brookHalf L) - brookBand r N (2*brookHalf N) := by
    obtain ⟨_,_,a,b,_⟩ := brook_half u v z
    have d : N ≤ 2*brookHalf N := by unfold brookHalf;omega
    unfold brookBand
    rw [sum_Ico_eq_sub _ v,sum_Ico_eq_sub _ (Nat.mul_le_mul_left 2 b),
      sum_Ico_eq_sub _ a,sum_Ico_eq_sub _ d]
    ring
  rw [g]
  exact (abs_sub _ _).trans ((add_le_add (brook_edge r u)
    ((brook_edge r (u.trans_le v)).trans (one_div_le_one_div_of_le
      (by positivity : 0 < (L:ℝ)) (by exact_mod_cast v)))).trans_eq (by ring))

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}
lemma brook_weighted (C : ℝ) :
    Summable (fun n : ℕ => (n:ℝ)^2 * elmRate 6 C n) := by
  have g : Summable (fun n : ℕ => (n:ℝ)^2 * (1/2:ℝ)^n) := by
    exact summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have f := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left C
  refine (f.add (g.mul_left 15)).congr fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl|u
  · simp [elmRate]
  unfold elmRate
  field_simp

lemma brook_sq (t : ℕ) : (t:ℝ)^2 ≤ 16^t := by
  have g : t^2 ≤ 16^t := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le 2).trans ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by decide) t
  exact_mod_cast g



lemma brook_cost (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, (t:ℝ)^2*elmRate 6 C t ≤ B := by
  let f (i : ℕ) := (i:ℝ)^2*elmRate 6 C i
  have g : Summable f := brook_weighted C
  have h (i : ℕ) : 0 ≤ f i := mul_nonneg (by positivity) (elm_nn 6 hc i)
  refine ⟨∑' i, f i,tsum_nonneg h,fun t => ?_⟩
  simpa only [sum_singleton] using g.sum_le_tsum {t} (fun _ _ => h _)

lemma brook_log (u : 0 < L) (v : L ≤ 2*H) (d : H < 16^(t+1)) :
    0 ≤ Real.log L ∧ Real.log L ≤ 4*((t:ℝ)+2) := by
  have l : L ≤ 16^(t+2) := by rw [pow_succ];omega
  have b : Real.log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  refine ⟨Real.log_nonneg (by exact_mod_cast u),?_⟩
  have z := Real.log_le_log (by positivity : 0 < (L:ℝ))
    (show (L:ℝ) ≤ 16^(t+2) by exact_mod_cast l)
  rw [Real.log_pow] at z
  push_cast at z
  exact z.trans ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (t:ℝ)+2)).trans_eq (mul_comm ..))

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

noncomputable def brookError (r L N : ℕ) :=
  brookBand (r+1) L N -
    (brookBand r (brookHalf L) (brookHalf N) + brookBand r (3*brookHalf L) (3*brookHalf N))/2

lemma brook_broad (r : ℕ) (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) :
    |brookError r L N| ≤ 2 := by
  obtain ⟨i,_,_,j,k⟩ := brook_half u v z
  have a := abs_le.mp (brook_cap (r+1) u v z)
  have b := abs_le.mp (brook_cap r i j k)
  have c := abs_le.mp (brook_cap r (by omega : 0 < 3*brookHalf L)
    (Nat.mul_le_mul_left 3 j) (by omega))
  unfold brookError
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

lemma brook_fine (hc : 0 < C) (a : PondEstimate D C)
    (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) (r : ℕ)
    (m : 0 < t) (w : D ≤ t) (f : 16^t ≤ brookHalf L) :
    |brookError r L N| ≤ 3/(brookHalf L:ℝ) + 9 * elmRate 6 C t := by
  obtain ⟨i,e,_,j,k⟩ := brook_half u v z
  have b := abs_le.mp (brook_even hc a m w f j k r)
  have c := abs_le.mp ((brook_round (r+1) u v z).trans (div_le_div_of_nonneg_left
    (by norm_num) (by positivity : 0 < (brookHalf L:ℝ)) (by exact_mod_cast e)))
  unfold brookError
  rw [abs_le]
  simp only [div_eq_mul_inv] at b c ⊢
  constructor <;> linarith only [b.1,b.2,c.1,c.2]

def BrookRule (C : ℝ) :=
  ∀ r L N : ℕ, 0 < L → L ≤ N → N ≤ 2*L →
    Real.log L ^ 2 * |brookError r L N| ≤ C

/-- Uniform in the reading date. The two rescaled intervals are
chosen using upward rounding at both boundaries. -/
theorem brook_rule : ∃ c : ℝ, 0 ≤ c ∧ BrookRule c := by
  obtain ⟨D,C,d,hc,a⟩ := pond_estimate
  obtain ⟨B,hb,b⟩ := brook_cost hc.le
  refine ⟨max ((4*((D:ℝ)+2))^2*2) (144*(3+9*B)),by positivity,?_⟩
  intro r L N u v z
  let t := Nat.log 16 (brookHalf L)
  obtain ⟨i,_,e,_,_⟩ := brook_half u v z
  obtain ⟨g,f⟩ := brook_log u e (Nat.lt_pow_succ_log_self (by decide : 1 < 16) (brookHalf L) :
    brookHalf L < 16^(t+1))
  have k : 16^t ≤ brookHalf L := Nat.pow_log_le_self _ i.ne'
  rcases le_total t D with w|w
  · have s : Real.log L ≤ 4*((D:ℝ)+2) := by
      linarith only [f,show (t:ℝ) ≤ D by exact_mod_cast w]
    exact le_max_of_le_left (mul_le_mul (pow_le_pow_left₀ g s 2) (brook_broad r u v z)
      (abs_nonneg _) (sq_nonneg _))
  have o : 0 < t := by omega
  have q : Real.log L ≤ 12*(t:ℝ) := by
    linarith only [f,show (1:ℝ) ≤ t by exact_mod_cast o]
  have h : (t:ℝ)^2 ≤ brookHalf L := (brook_sq t).trans (by exact_mod_cast k)
  have y := mul_le_mul (pow_le_pow_left₀ g q 2) (brook_fine hc a u v z r o w k)
    (abs_nonneg _) (sq_nonneg _)
  have j := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(brookHalf L:ℝ))
  rw [mul_one_div,mul_one_div,div_self (by positivity)] at j
  apply le_max_of_le_right
  simp only [div_eq_mul_inv] at y j
  linarith only [y,j,b t]

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

variable {X Y Z : ℝ}

lemma brook_second (u : 10 ≤ X) (v : 0 ≤ Y) (w : Y ≤ 1) :
    (1/(X-Y)^2+1/(X+Y)^2)/2 ≤ 1/X^2 + 12/X^4 := by
  have p : 0 < X := by linarith
  have q : 0 < X-Y := by linarith
  have h : Y^2 ≤ 1 := by simpa using pow_le_pow_left₀ v w 2
  have a : X^2/2 ≤ X^2-Y^2 := by nlinarith
  have b : 0 < X^2-Y^2 := lt_of_lt_of_le (by positivity) a
  have l : (1/(X-Y)^2+1/(X+Y)^2)/2 =
      1/X^2+(3*X^2*Y^2-Y^4)/(X^2*(X^2-Y^2)^2) := by
    field_simp
    ring
  rw [l]
  refine add_le_add le_rfl ?_
  have t : 3*X^2*Y^2-Y^4 ≤ 3*X^2 :=
    (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right (by positivity) h)
  refine (div_le_div₀ (by positivity) t (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) (sq_nonneg _))).trans_eq ?_
  field_simp
  ring

lemma brook_balance (u : 10 ≤ X) (v : 0 ≤ Y) (w : Y ≤ 1)
    (s : 0 ≤ Z) (t : 24*Z ≤ X^2) (k : 0 ≤ C) :
    C/(2*X^2) + (C*Z/(X-Y)^2 + C*Z/(X+Y)^2)/2 ≤ C*(Z+1)/X^2 := by
  have p : 0 < X := by linarith
  have g := mul_le_mul_of_nonneg_left (brook_second u v w) (mul_nonneg k s)
  have f : C*Z*(12/X^4) ≤ C/(2*X^2) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left t k]
  calc
    _ = C/(2*X^2) + C*Z*((1/(X-Y)^2+1/(X+Y)^2)/2) := by ring
    _ ≤ C/(2*X^2) + C*Z*(1/X^2 + 12/X^4) := add_le_add le_rfl g
    _ = C/(2*X^2) + (C*Z*(1/X^2) + C*Z*(12/X^4)) := by ring
    _ ≤ C/(2*X^2) + (C*Z*(1/X^2) + C/(2*X^2)) :=
      add_le_add le_rfl (add_le_add le_rfl f)
    _ = _ := by field_simp;ring

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

/-- Height in natural logarithms relative to the drift line. -/
noncomputable def brookLag (r L : ℕ) := Real.log L - scale*r

lemma brook_scale : scale = Real.log 2 - Real.log 3 / 2 := by
  rw [scale,Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2*2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  ring

lemma brook_three : 0 ≤ Real.log 3/2 ∧ Real.log 3/2 ≤ 1 := by
  constructor
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

lemma brook_shift (r : ℕ) (u : 0 < L) :
    brookLag (r+1) L - Real.log 3/2 ≤ brookLag r (brookHalf L) ∧
    brookLag (r+1) L + Real.log 3/2 ≤ brookLag r (3*brookHalf L) := by
  obtain ⟨i,_,e,_,_⟩ := brook_half u le_rfl (by omega)
  have f := Real.log_le_log (by positivity : 0 < (L:ℝ))
    (show (L:ℝ) ≤ 2*brookHalf L by exact_mod_cast e)
  rw [Real.log_mul (by norm_num) (by positivity)] at f
  unfold brookLag
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),brook_scale]
  constructor <;> linarith only [f]

lemma brook_base (u : 0 < L) (v : L ≤ N) :
    brookLag 0 L ^ 2 * |brookBand 0 L N| ≤ 12 := by
  have t := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (L:ℝ)))
  rw [Real.log_sqrt (by positivity)] at t
  have y : Real.log L ≤ 2 * Real.sqrt L := by linarith only [t]
  have z : Real.log L ^ 2 ≤ 4 * L := by
    refine (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast u)) y 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
  have e := pond_short u v (pond_bit_bound 0) (pond_flip 0)
  rw [brookLag,Nat.cast_zero,mul_zero,sub_zero]
  refine (mul_le_mul z e (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  norm_num

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

def BrookBound (C : ℝ) (r : ℕ) :=
  ∀ L N : ℕ, 0 < L → L ≤ N → N ≤ 2*L → 0 < brookLag r L →
    |brookBand r L N| ≤ C*((r:ℝ)+1)/(brookLag r L)^2

lemma brook_local (k : 2*c ≤ C) (h : BrookRule c)
    (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) (d : 0 < brookLag (r+1) L) :
    |brookError r L N| ≤ C/(2*(brookLag (r+1) L)^2) := by
  have t : brookLag (r+1) L ≤ Real.log L :=
    sub_le_self _ (mul_nonneg scale_pos.le (Nat.cast_nonneg _))
  have a := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le t 2)
    (abs_nonneg _)).trans (h r L N u v z)
  rw [le_div_iff₀ (by positivity)]
  linarith only [a,k]

lemma brook_next (h : BrookBound C r) (k : 0 ≤ C)
    (u : 0 < L) (v : L ≤ N) (z : N ≤ 2*L) (d : 10 ≤ brookLag (r+1) L)
    (e : 24*((r:ℝ)+1) ≤ brookLag (r+1) L ^ 2)
    (b : |brookError r L N| ≤ C/(2*brookLag (r+1) L ^ 2)) :
    |brookBand (r+1) L N| ≤ C*((r:ℝ)+1+1)/brookLag (r+1) L ^ 2 := by
  obtain ⟨i,_,_,j,m⟩ := brook_half u v z
  obtain ⟨l₁,l₂⟩ := brook_shift r u
  obtain ⟨p,q⟩ := brook_three
  have w₁ : 0 < brookLag (r+1) L - Real.log 3/2 := by linarith only [d,q]
  have w₂ : 0 < brookLag (r+1) L + Real.log 3/2 := by linarith only [d,p]
  have h₁ := (h _ _ i j m (w₁.trans_le l₁)).trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (pow_le_pow_left₀ w₁.le l₁ 2))
  have h₂ := (h _ _ (by omega : 0 < 3*brookHalf L) (Nat.mul_le_mul_left 3 j)
    (by omega) (w₂.trans_le l₂)).trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) (pow_le_pow_left₀ w₂.le l₂ 2))
  refine le_trans ?_ (brook_balance d p q (by positivity) e k)
  rw [abs_le] at b h₁ h₂ ⊢
  unfold brookError at b
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,b.1,b.2]

theorem brook_induct (g : BrookRule c) (k : 2*c ≤ C) (w : 100 ≤ C) :
    ∀ r, BrookBound C r := by
  have t : 0 ≤ C := by linarith
  intro r
  induction r with
  | zero =>
    intro L N u v _ d
    rw [le_div_iff₀ (by positivity),Nat.cast_zero,zero_add,mul_one,mul_comm]
    exact (brook_base u v).trans (by linarith)
  | succ r h =>
    intro L N u v z d
    rw [Nat.cast_add_one]
    rcases le_total (brookLag (r+1) L ^ 2) (C*((r:ℝ)+1+1)) with a|a
    · exact (brook_cap _ u v z).trans ((one_le_div (by positivity)).mpr a)
    have l := (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (r:ℝ)+1+1)).trans a
    have e : 10 ≤ brookLag (r+1) L := by nlinarith only [d,l,Nat.cast_nonneg (α:=ℝ) r]
    have o : 24*((r:ℝ)+1) ≤ brookLag (r+1) L ^ 2 := by
      linarith only [l,Nat.cast_nonneg (α:=ℝ) r]
    exact brook_next h t u v z e o (brook_local k g u v z d)

/-- Above the drift line, a single absolute constant works
on every subinterval of a dyadic shell for every reading date. -/
theorem brook_barrier : ∃ C : ℝ, 100 ≤ C ∧ ∀ r, BrookBound C r := by
  obtain ⟨c,_,g⟩ := brook_rule
  exact ⟨max 100 (2*c),le_max_left ..,brook_induct g (le_max_right ..) (le_max_left ..)⟩

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

def brookRoot (r : ℕ) := (r+1).sqrt+1

lemma brook_root (r : ℕ) :
    0 < brookRoot r ∧ (r:ℝ)+1 ≤ (brookRoot r:ℝ)^2 ∧
    brookRoot r ≤ Real.sqrt ((r:ℝ)+1)+1 := by
  unfold brookRoot
  refine ⟨by omega,by exact_mod_cast (Nat.lt_succ_sqrt' (r+1)).le,?_⟩
  push_cast
  exact add_le_add ((Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast Nat.sqrt_le' (r+1))) le_rfl

lemma brook_inverse (p : 0 ≤ c) (u : 0 < i) :
    c/(i:ℝ)^2 ≤ 2*c/i-2*c/((i+1:ℕ):ℝ) := by
  push_cast
  have v : (1:ℝ) ≤ i := by exact_mod_cast u
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left v p]

lemma brook_sum (p : 0 ≤ C) (h : ∀ i, f i ≤ 1)
    (a : ∀ i, 0 < i → f i ≤ 4*C*((r:ℝ)+1)/(i:ℝ)^2) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ (1+8*C)*brookRoot r := by
  let k := brookRoot r
  let c := 4*C*((r:ℝ)+1)
  let F (i : ℕ) := 2*c/i
  obtain ⟨u,v,_⟩ := brook_root r
  have b (j : ℕ) : ∑ i ∈ range j, f i ≤ (j:ℝ) :=
    (sum_le_sum (g:=fun _ => 1) fun _ _ => h _).trans_eq (by simp)
  have e : 0 ≤ c := by unfold c;positivity
  rcases le_total n k with z|z
  · have l : (n:ℝ) ≤ brookRoot r := by exact_mod_cast z
    exact (b n).trans (l.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have d : ∑ i ∈ Ico k n, f i ≤ F k := by
    refine (sum_le_sum (g:=fun i => F i - F (i+1)) fun i m => ?_).trans ?_
    · have l := u.trans_le (mem_Ico.mp m).1
      exact (a i l).trans (brook_inverse e l)
    have w := sum_Ico_sub F z
    rw [sum_sub_distrib] at w ⊢
    linarith only [w,show 0 ≤ F n by unfold F;positivity]
  have g : F k ≤ 8*C*brookRoot r := by
    unfold F c k
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left v p]
  rw [← sum_range_add_sum_Ico f z]
  exact (add_le_add (b k) (d.trans g)).trans_eq (by unfold k;ring)

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

lemma brook_gap (g : 0 ≤ brookLag r L) (u : 0 < L) (i : ℕ) :
    (i:ℝ)/2 ≤ brookLag r (2^i*L) := by
  unfold brookLag at *
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  linarith only [g,mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
    (Nat.cast_nonneg (α:=ℝ) i)]

lemma brook_dyadic (g : 0 ≤ brookLag r L) (u : 0 < L) (k : 0 ≤ C)
    (h : BrookBound C r) (n : ℕ) (Q : ℕ → ℕ)
    (a : ∀ i, 2^i*L ≤ Q i) (b : ∀ i, Q i ≤ 2*(2^i*L)) :
    ∑ i ∈ range n, |brookBand r (2^i*L) (Q i)| ≤ (1+8*C)*brookRoot r := by
  refine brook_sum k (fun i => brook_cap r (by positivity) (a i) (b i)) (fun i v => ?_) n
  have t := brook_gap g u i
  have d : 0 < (i:ℝ)/2 := by positivity
  refine (h _ _ (by positivity) (a i) (b i) (d.trans_le t)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ d.le t 2)).trans_eq ?_
  ring

/-- Summing absolute values. In each shell one may choose the right
endpoint independently and after inspecting all the parities. -/
theorem parity_dyadic_windows :
    ∃ c : ℝ, 0 < c ∧ ∀ r L : ℕ, 0 < L → scale*r ≤ Real.log L →
      ∀ n : ℕ, ∀ Q : ℕ → ℕ, (∀ i, 2^i*L ≤ Q i) → (∀ i, Q i ≤ 2*(2^i*L)) →
      ∑ i ∈ range n, |brookBand r (2^i*L) (Q i)| ≤ c*brookRoot r := by
  obtain ⟨C,p,h⟩ := brook_barrier
  have k : 0 ≤ C := by linarith
  exact ⟨1+8*C,by positivity,fun r _ u w => brook_dyadic (sub_nonneg.mpr w) u k (h r)⟩

lemma brook_consecutive (r L n : ℕ) :
    ∑ i ∈ range n, brookBand r (2^i*L) (2*(2^i*L)) = brookBand r L (2^n*L) := by
  let f (k : ℕ) := ∑ x ∈ range (2^k*L), pondBit r x/(x:ℝ)
  have e (i : ℕ) : brookBand r (2^i*L) (2*(2^i*L)) = f (i+1)-f i := by
    rw [brookBand,sum_Ico_eq_sub _ (show 2^i*L ≤ 2*(2^i*L) by omega)]
    unfold f
    rw [pow_succ',mul_assoc]
  simp_rw [e]
  rw [sum_range_sub f,brookBand,sum_Ico_eq_sub _ (Nat.le_mul_of_pos_left L (by positivity : 0 < 2^n))]
  unfold f
  simp only [pow_zero,one_mul]

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

/-- The first omitted integer. This uses only integer arithmetic. -/
def brookHeight (r : ℕ) := (4^r/3^r).sqrt+1

lemma brook_positive (r : ℕ) : 0 < brookHeight r := Nat.succ_pos _

lemma brook_cut (r x : ℕ) : x < brookHeight r ↔ x^2 * 3^r ≤ 4^r := by
  rw [brookHeight,Nat.lt_succ_iff,← Nat.le_div_iff_mul_le (by positivity : 0 < 3^r)]
  constructor
  · intro l
    exact (Nat.pow_le_pow_left l 2).trans (Nat.sqrt_le' _)
  intro w
  by_contra! h
  exact (Nat.lt_succ_sqrt' _).not_ge ((Nat.pow_le_pow_left (show (4^r/3^r).sqrt+1 ≤ x from h) 2).trans w)

lemma brook_above (r : ℕ) : scale*r ≤ Real.log (brookHeight r) := by
  have p := brook_positive r
  have q : 4^r ≤ (brookHeight r)^2*3^r :=
    (lt_of_not_ge (mt (brook_cut r (brookHeight r)).mpr (lt_irrefl _))).le
  have f := Real.log_le_log (by positivity : 0 < (4:ℝ)^r)
    (show (4:ℝ)^r ≤ (brookHeight r:ℝ)^2*3^r by exact_mod_cast q)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at f
  push_cast at f
  rw [scale,Real.log_div (by norm_num) (by norm_num)]
  linarith only [f]

noncomputable def brookP (r : ℕ) := brookBand r 1 (brookHeight r)

noncomputable def brookScore (r : ℕ) := brookP r/(r:ℝ)

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

lemma brook_range (r : ℕ) (u : 0 < L) (v : L ≤ N) :
    (∑ x ∈ range N, pondBit r x/(x:ℝ)) =
      brookBand r 1 L + brookBand r L N := by
  rw [brookBand,brookBand,sum_Ico_eq_sub _ (show 1 ≤ L from u),sum_Ico_eq_sub _ v]
  simp

/-- All starts above the drift height cost only square-root order.
This estimate also permits deleting any smaller tail. -/
theorem parity_window :
    ∃ C : ℝ, 0 < C ∧ ∀ r L : ℕ, 0 < L → scale*r ≤ Real.log L →
      |pondP r - brookBand r 1 L| ≤ C*brookRoot r := by
  obtain ⟨c,p,g⟩ := parity_dyadic_windows
  refine ⟨3+c,by positivity,fun r L u h => ?_⟩
  let N := 2^(r+1)*L
  have f : 2^r < N := by unfold N;rw [pow_succ];nlinarith [Nat.le_mul_of_pos_right (2^r*2) u,show 0 < 2^r by positivity]
  have z : L ≤ N := Nat.le_mul_of_pos_left L (by positivity)
  have w := pond_long f
  rw [brook_range r u z,abs_sub_comm] at w
  have a : |brookBand r L N| ≤ c*brookRoot r := by
    unfold N
    rw [← brook_consecutive]
    exact (abs_sum_le_sum_abs ..).trans
      (g r L u h _ (fun i => 2*(2^i*L)) (fun _ => by omega) (fun _ => le_rfl))
  have b : (1:ℝ) ≤ brookRoot r := by exact_mod_cast (brook_root r).1
  rw [abs_le] at a w ⊢
  constructor <;> linarith only [a.1,a.2,b,w.1,w.2]

lemma brook_small (p : 0 ≤ C) (h : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, C * brookRoot r < ε * r := by
  have t : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (g:=fun n : ℕ => (n:ℝ)+1) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_gt_atTop (4*C/ε)),eventually_gt_atTop 0] with r a u
  let s := Real.sqrt ((r:ℝ)+1)
  have v : (1:ℝ) ≤ r := by exact_mod_cast u
  have b : s*s = r+1 := Real.mul_self_sqrt (by positivity)
  have l : 1 ≤ s := by nlinarith only [b,v,show 0 ≤ s from Real.sqrt_nonneg _]
  have j : C*brookRoot r ≤ C*(s+s) :=
    mul_le_mul_of_nonneg_left ((brook_root r).2.2.trans (add_le_add le_rfl l)) p
  have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp a) (by linarith : 0 < s)
  change 4*C*s < s*ε*s at z
  linarith only [j,z,congrArg (fun x => ε*x) b,mul_le_mul_of_nonneg_left v h.le]

end CollatzConjecture.Ceiling.ParityDriftWindow

namespace CollatzConjecture.Ceiling.ParityDriftWindow
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {c d₁ d₂ : ℝ}

noncomputable def brookMean (n : ℕ) :=
  (∑ i ∈ range n, brookP (i+1))/(n:ℝ)^2

lemma brook_joint :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, |pondP r - brookP r| ≤ C*brookRoot r ∧
      |(∑ i ∈ range r, pondP (i+1)) - ∑ i ∈ range r, brookP (i+1)| ≤ r*(C*brookRoot r) := by
  obtain ⟨C,p,g⟩ := parity_window
  have a (r : ℕ) : |pondP r - brookP r| ≤ C*brookRoot r := g r _ (brook_positive r) (brook_above r)
  refine ⟨C,p,fun r => ⟨a r,?_⟩⟩
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _ => C*brookRoot r) fun i h => (a (i+1)).trans ?_).trans_eq ?_
  · have b : brookRoot (i+1) ≤ brookRoot r :=
      Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.add_le_add_right (mem_range.mp h) 1)) 1
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) p.le
  rw [sum_const,card_range,nsmul_eq_mul]

lemma brook_near (e : 0 < ε) :
    ∀ᶠ r in atTop, |pondScore r - brookScore r| < ε ∧ |pondMean r - brookMean r| < ε := by
  obtain ⟨C,p,h⟩ := brook_joint
  filter_upwards [brook_small p.le e,eventually_gt_atTop 0] with r u v
  obtain ⟨a,b⟩ := h r
  constructor
  · rw [pondScore,brookScore,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (r:ℝ))]
    exact (div_lt_iff₀ (by positivity)).mpr (a.trans_lt u)
  rw [pondMean,brookMean,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (r:ℝ)^2)]
  exact (div_lt_iff₀ (by positivity)).mpr (b.trans_lt ((mul_lt_mul_of_pos_left u
    (by positivity : 0 < (r:ℝ))).trans_eq (by ring)))

variable {ρ : ℝ}

theorem brook_band (p : Tendsto basinOneFraction atTop (𝓝 ρ)) (h : 0 < ε) :
    ∀ᶠ r in atTop, (9/35*scale*(1-ρ)-ε < brookScore r ∧ brookScore r < scale*(1-ρ)+ε) ∧
      (9/70*scale*(1-ρ)-ε < brookMean r ∧ brookMean r < scale*(1-ρ)/2+ε) := by
  have e := half_pos h
  filter_upwards [pond_band p e,pond_mean_band p e,brook_near e] with r a b d
  obtain ⟨l,u⟩ := abs_lt.mp d.1
  obtain ⟨t,v⟩ := abs_lt.mp d.2
  exact ⟨⟨by linarith only [a.1,u],by linarith only [a.2,l]⟩,
    ⟨by linarith only [b.1,v],by linarith only [b.2,t]⟩⟩

lemma brook_compare (g : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, |F r - f r| < ε)
    (w : (Tendsto F atTop (𝓝 0) ↔ ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1))
    (h : (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, F r < ε) →
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, f r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto f atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) := by
  have a : Tendsto f atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, f r < ε :=
    fun l _ e A => ((eventually_ge_atTop A).and (l.eventually (gt_mem_nhds e))).exists
  have b : (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, f r < ε) →
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
    intro l
    apply h
    intro ε e A
    obtain ⟨B,t⟩ := eventually_atTop.mp (g _ (half_pos e))
    obtain ⟨r,m,u⟩ := l _ (half_pos e) (max A B)
    obtain ⟨v,q⟩ := max_le_iff.mp m
    exact ⟨r,v,by linarith only [u,(abs_lt.mp (t r q)).2]⟩
  have c : (∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) →
      Tendsto f atTop (𝓝 0) := by
    intro p
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [g _ (half_pos e),Metric.tendsto_nhds.mp (w.mpr p) _ (half_pos e)] with r l u
    rw [Real.dist_eq,sub_zero,abs_lt] at u ⊢
    rw [abs_lt] at l
    constructor <;> linarith only [l.1,l.2,u.1,u.2]
  exact ⟨⟨b,a ∘ c⟩,⟨b ∘ a,c⟩⟩

theorem parity_window_test :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, brookScore r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto brookScore atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :=
  brook_compare (fun _ e => (brook_near e).mono fun _ v => v.1)
    harmonic_parity_test.2 harmonic_parity_test.1.mp

theorem parity_window_cesaro :
    ((∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, brookMean r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) ∧
    (Tendsto brookMean atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1) :=
  brook_compare (fun _ e => (brook_near e).mono fun _ v => v.2)
    harmonic_parity_cesaro.2 harmonic_parity_cesaro.1.mp

end CollatzConjecture.Ceiling.ParityDriftWindow
