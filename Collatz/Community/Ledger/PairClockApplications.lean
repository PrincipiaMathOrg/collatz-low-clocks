import Collatz.Community.Ledger.PairClockTail
import Mathlib.Data.Nat.Log
import Collatz.Community.Ledger.ShortcutBasics
/-!
# Actual residual owners and the critical binary columns

Applications of PairClockTail to n-9349b539da and the ordered-pair comparison
in n-a089edc3e5. Each original missing-owner fraction tends to zero even on
moving blocks of a fixed arithmetic progression. The same upper bound holds
for both directed errors. At their aligned clocks the physical nonmeeting
counts coincide exactly, with a square-root lower bound. Neither the vanishing
fraction nor this lower bound gives the sharper directed estimate needed
by the binary-column criterion.
-/

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset Filter Topology
open scoped Classical

/-- Bad fraction on the progression of length N starting at b with stride a. -/
def miss (bad : ℕ → Prop) (a b N : ℕ) : ℝ :=
  (((range N).filter fun i => bad (a*i+b)).card : ℝ) / N

theorem miss_nonneg (bad : ℕ → Prop) (a b N : ℕ) : 0 ≤ miss bad a b N := by
  unfold miss
  positivity

/-- The count on a progression is bounded by that of any containing interval
    with the same left endpoint. -/
theorem miss_subwindow (bad : ℕ → Prop) (a s N M : ℕ) (ha : 0 < a) (hM : a*N ≤ M) :
    miss bad a s N * N ≤ miss bad 1 s M * M := by
  by_cases hN : N = 0
  · rw [hN, Nat.cast_zero, mul_zero]
    exact mul_nonneg (miss_nonneg _ _ _ _) (Nat.cast_nonneg _)
  have hp := (Nat.mul_pos ha (Nat.pos_of_ne_zero hN)).trans_le hM
  unfold miss
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun i => a*i)
  · intro i hi
    obtain ⟨hi', hbad⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    exact ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hi') ha).trans_le hM),
      by simpa only [one_mul] using hbad⟩
  · exact fun _ _ _ _ e => Nat.mul_left_cancel ha e

/-- Finite bound retaining the exact cost of enlarging to a dyadic interval. -/
theorem miss_dyadic_bound (bad : ℕ → Prop) (C : ℝ) (a s N t : ℕ)
    (ha : 0 < a) (hbox : a*N ≤ 2^t)
    (h : miss bad 1 s (2^t) * Real.sqrt t ≤ C) :
    miss bad a s N * Real.sqrt t * N ≤ C * (2:ℝ)^t := by
  calc
    _ = miss bad a s N * N * Real.sqrt t := by ring
    _ ≤ miss bad 1 s (2^t) * ((2^t : ℕ) : ℝ) * Real.sqrt t :=
      mul_le_mul_of_nonneg_right (miss_subwindow bad a s N (2^t) ha hbox)
        (Real.sqrt_nonneg _)
    _ = miss bad 1 s (2^t) * Real.sqrt t * (2:ℝ)^t := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- No upper bound on the left endpoint is needed. -/
theorem windows_log_bound (bad : ℕ → Prop) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ (t s : ℕ), 1 ≤ t → miss bad 1 s (2^t) * Real.sqrt t ≤ C)
    (a : ℕ) (ha : 0 < a) (s N : ℕ) (hN : 0 < N) :
    miss bad a s N * Real.sqrt (↑(Nat.log 2 (a*N) + 1) : ℝ) ≤ 2 * a * C := by
  let t := Nat.log 2 (a*N) + 1
  have hbox : a*N ≤ 2^t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a*N)).le
  have hsize : (2:ℝ)^t ≤ (a:ℝ)*N*2 := by
    have hs : (2:ℕ)^t ≤ a*N*2 := by
      unfold t
      rw [pow_succ]
      exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.mul_pos ha hN).ne')
    exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
  exact (miss_dyadic_bound bad C a s N t ha hbox (h t s (Nat.succ_pos _))).trans
    ((mul_le_mul_of_nonneg_left hsize hc).trans_eq (by ring))

theorem windows_zero (bad : ℕ → Prop) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ (t s : ℕ), 1 ≤ t → miss bad 1 s (2^t) * Real.sqrt t ≤ C)
    (a : ℕ) (ha : 0 < a) (b : ℕ → ℕ) :
    Tendsto (fun N => miss bad a (b N) N) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (a:ℝ) * C / ε)^2)
  refine eventually_atTop.mpr ⟨2^k, ?_⟩
  intro N hN
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hk' : k ≤ Nat.log 2 (a*N) := Nat.le_log_of_pow_le (by decide)
    (hN.trans (Nat.le_mul_of_pos_left N ha))
  have hs : (k:ℝ) ≤ ↑(Nat.log 2 (a*N) + 1) := Nat.cast_le.mpr (Nat.le_succ_of_le hk')
  have hlarge := (div_lt_iff₀ hε).mp (Real.lt_sqrt_of_sq_lt (hk.trans_le hs))
  rw [mul_comm _ ε] at hlarge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (miss_nonneg _ _ _ _)]
  exact lt_of_mul_lt_mul_right
    ((windows_log_bound bad C hc h a ha (b N) N hp).trans_lt hlarge)
    (Real.sqrt_nonneg _)

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail

private theorem stride (r i : ℕ) {k b x m y : ℕ}
    (hr : x = r + b * i) (hb : 2 ^ k ∣ b)
    (hs : shortcutSlope k r * (b / 2 ^ k) = m)
    (hy : shortcutStep^[k] r = y) :
    shortcutStep^[k] x = m * i + y := by
  rw [hr, shortcutIterate_add_mul_of_dvd hb, hs, hy, Nat.add_comm]

theorem start82 (i : ℕ) :
    shortcutStep^[5] (82 + 288*i) = 243*i + 71 ∧
    shortcutStep^[5] (9*(82 + 288*i) - 1) = 2187*i + 623 := by
  constructor
  · exact stride 82 i (b := 288) rfl (by decide) (by decide) (by decide)
  · exact stride 737 i (b := 2592) (by omega) (by decide) (by decide) (by decide)

theorem start244 (i : ℕ) :
    shortcutStep^[5] (244 + 288*i) = 27*i + 23 ∧
    shortcutStep^[5] (9*(244 + 288*i) - 1) = 2187*i + 1853 := by
  constructor
  · exact stride 244 i (b := 288) rfl (by decide) (by decide) (by decide)
  · exact stride 2195 i (b := 2592) (by omega) (by decide) (by decide) (by decide)

theorem start91 (i : ℕ) :
    shortcutStep^[4] (91 + 144*i) = 243*i + 155 ∧
    shortcutStep^[4] (9*(91 + 144*i) - 1) = 729*i + 461 := by
  constructor
  · exact stride 91 i (b := 144) rfl (by decide) (by decide) (by decide)
  · exact stride 818 i (b := 1296) (by omega) (by decide) (by decide) (by decide)

theorem startColumns (i : ℕ) :
    shortcutStep^[3] (8*i + 5) = 3*i + 2 ∧
    shortcutStep^[3] (8*i + 6) = 9*i + 8 := by
  constructor
  · exact stride 5 i (b := 8) (Nat.add_comm _ _) (by decide) (by decide) (by decide)
  · exact stride 6 i (b := 8) (Nat.add_comm _ _) (by decide) (by decide) (by decide)

theorem startAdjacent (i : ℕ) :
    shortcutStep^[1] (2*i) = i ∧
    shortcutStep^[1] (2*i + 1) = 3*i + 2 :=
  ⟨shortcutStep_two_mul i, shortcutStep_two_mul_add_one i⟩


end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset Filter Topology Function AffinePairAbsorptionKernel OriginalPaidRayResidual
open scoped Classical

/-- A failure is impossible on every cylinder absorbed by the indicated clock.
The starting integer of the kernel has odd stride in the parameter. -/
def Avoids (x : State) (bad : ℕ → Prop) : Prop :=
  ∃ a b : ℤ, Odd a ∧ ∀ (i t : ℕ), run x.1 x.2 (a*i+b) t = (0,0) → ¬bad i

theorem Avoids.mono {x : State} {bad worse : ℕ → Prop} (h : Avoids x worse)
    (f : ∀ i, bad i → worse i) : Avoids x bad := by
  obtain ⟨a,b,ha,he⟩ := h
  exact ⟨a,b,ha,fun i t hit u => he i t hit (f i u)⟩

theorem Avoids.dyadic {x : State} {bad : ℕ → Prop} (h : Avoids x bad) (t s : ℕ) :
    miss bad 1 s (2^t) ≤ surv t x := by
  obtain ⟨a,b,ha,he⟩ := h
  have H := Cylinders.count t x a (a*s+b) ha
  simp only [Cylinders.live,sum_boole] at H
  unfold miss
  push_cast
  rw [div_le_iff₀ (by positivity),mul_comm (surv t x),← H]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,fun hit => he _ t ?_ hb⟩
  push_cast
  rw [show a*(1*(j:ℤ)+s)+b = a*j+(a*s+b) by ring]
  exact hit

/-- A fixed positive stride with an arbitrary, possibly moving, initial point. -/
theorem Avoids.zero {x : State} {bad : ℕ → Prop} (h : Avoids x bad)
    (a : ℕ) (ha : 0 < a) (b : ℕ → ℕ) :
    Tendsto (fun N => miss bad a (b N) N) atTop (𝓝 0) := by
  have he : 0 ≤ energy x := Real.sqrt_nonneg _
  exact windows_zero bad (scale * (1 + level x + energy x))
    (mul_nonneg (zero_le_one.trans scale_one) (by positivity))
    (fun t s ht => (mul_le_mul_of_nonneg_right (h.dyadic t s) (Real.sqrt_nonneg _)).trans
      (basic_bound x t ht)) a ha b

/-- Literal missing owners on the three branches of OriginalPaidRayResidual.ResidualMixed. -/
def missing (r m i : ℕ) := ¬ Merged (r + m*i)

private theorem on_ray (r m c a b e : ℕ) (D : ℤ) (ha : Odd (a:ℤ))
    (hl : ∀ i, shortcutStep^[c] (r+m*i) = a*i+b)
    (hr : ∀ i, ((shortcutStep^[c] (9*(r+m*i)-1) : ℕ) : ℤ) -
      3^e * ((a*i+b : ℕ) : ℤ) = D) : Avoids (e,D) (missing r m) := by
  refine ⟨a,b,ha,?_⟩
  intro i t ht hm
  apply hm
  apply merged_of_run (e:=(e:ℤ)) (D:=D) (c:=c) (k:=t)
  · rw [hl]
    exact hr i
  · rw [hl]
    push_cast
    exact ht

theorem ray82 : Avoids (2,-16) (missing 82 288) := by
  apply on_ray 82 288 5 243 71 2 (-16) (by decide) (fun i => (start82 i).1)
  intro i
  rw [(start82 i).2]
  push_cast
  ring

theorem ray244 : Avoids (4,-10) (missing 244 288) := by
  apply on_ray 244 288 5 27 23 4 (-10) (by decide) (fun i => (start244 i).1)
  intro i
  rw [(start244 i).2]
  push_cast
  ring

theorem ray91 : Avoids (1,-4) (missing 91 144) := by
  apply on_ray 91 144 4 243 155 1 (-4) (by decide) (fun i => (start91 i).1)
  intro i
  rw [(start91 i).2]
  push_cast
  ring

theorem residual_zero (a : ℕ) (ha : 0 < a) (b : ℕ → ℕ) :
    Tendsto (fun N => miss (missing 244 288) a (b N) N) atTop (𝓝 0) ∧
    Tendsto (fun N => miss (missing 91 144) a (b N) N) atTop (𝓝 0) ∧
    Tendsto (fun N => miss (missing 82 288) a (b N) N) atTop (𝓝 0) :=
  ⟨ray244.zero a ha b,ray91.zero a ha b,ray82.zero a ha b⟩

/-- Directed error in the actual basin of 1. -/
def viol (m r s i : ℕ) := ReachesOne (m*i+r) ∧ ¬ ReachesOne (m*i+s)

private theorem on_columns (m r s c a b : ℕ) (ha : Odd (a:ℤ))
    (hl : ∀ i, shortcutStep^[c] (m*i+r) = a*i+b)
    (hr : ∀ i, shortcutStep^[c] (m*i+s) = 3*(a*i+b)+2) :
    Avoids (1,2) (viol m r s) := by
  refine ⟨a,b,ha,?_⟩
  intro i t ht h
  have hv : Inv 1 2 ((a*i+b:ℕ):ℤ) ((3*(a*i+b)+2:ℕ):ℤ) := by
    change ((3*(a*i+b)+2:ℕ):ℤ) - 3^1 * ((a*i+b:ℕ):ℤ) = 2
    push_cast
    ring
  have hh : shortcutStep^[t] (a*i+b) = shortcutStep^[t] (3*(a*i+b)+2) := by
    have hh0 : run 1 2 ((a*i+b:ℕ):ℤ) t = (0,0) := by push_cast; exact ht
    have he := arms_eq_of_run hv hh0
    rw [cast_iterate,cast_iterate] at he
    exact_mod_cast he
  apply h.2
  rw [reachesOne_shortcutIterate (t+c),iterate_add_apply,hr,← hh,← hl,
    ← iterate_add_apply,← reachesOne_shortcutIterate]
  exact h.1

theorem adjacent : Avoids (1,2) (viol 2 0 1) := by
  apply on_columns 2 0 1 1 1 0 (by decide)
  · intro i
    simpa using (startAdjacent i).1
  · intro i
    simpa using (startAdjacent i).2

theorem columns : Avoids (1,2) (viol 8 5 6) := by
  apply on_columns 8 5 6 3 3 2 (by decide) (fun i => (startColumns i).1)
  intro i
  rw [(startColumns i).2]
  ring

/-- At either choice of columns even the same unlabelled survival bound applies. -/
theorem joint_viol (t s : ℕ) :
    max (miss (viol 2 0 1) 1 s (2^t)) (miss (viol 8 5 6) 1 s (2^t)) ≤ surv t (1,2) :=
  max_le (adjacent.dyadic t s) (columns.dyadic t s)

theorem viol_zero (a : ℕ) (ha : 0 < a) (b : ℕ → ℕ) :
    Tendsto (fun N => miss (viol 2 0 1) a (b N) N) atTop (𝓝 0) ∧
    Tendsto (fun N => miss (viol 8 5 6) a (b N) N) atTop (𝓝 0) :=
  ⟨adjacent.zero a ha b,columns.zero a ha b⟩

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail

/-- On the input scale the total additive correction is less than a dyadic block. -/
private theorem slope_upper (t x : ℕ) :
    2^t * shortcutStep^[t] x < shortcutSlope t x * (x + 2^t) := by
  induction t generalizing x with
  | zero => simp [shortcutSlope]
  | succ t ih =>
    let c : ℕ := if Even x then 1 else 3
    have step : 2*(shortcutStep x + 2^t) ≤ c*(x + 2^(t+1)) := by
      unfold c
      rw [pow_succ]
      by_cases he : Even x
      · rw [ite_eq_left he,shortcutStep_of_even he]
        omega
      · rw [ite_eq_right he,shortcutStep_of_not_even he]
        have := Nat.two_pow_pos t
        omega
    calc
      _ = 2 * (2^t * shortcutStep^[t] (shortcutStep x)) := by
        rw [pow_succ',Function.iterate_succ_apply,Nat.mul_assoc]
      _ < 2 * (shortcutSlope t (shortcutStep x) * (shortcutStep x + 2^t)) :=
        Nat.mul_lt_mul_of_pos_left (ih _) (by decide)
      _ = shortcutSlope t (shortcutStep x) * (2*(shortcutStep x + 2^t)) := by ring
      _ ≤ shortcutSlope t (shortcutStep x) * (c*(x + 2^(t+1))) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [shortcutSlope]; unfold c; ring

private theorem slope_meeting (t x y : ℕ) (he : shortcutStep^[t] x = shortcutStep^[t] y) :
    3^shortcutOddCount t x * x < 3^shortcutOddCount t y * (y + 2^t) := by
  have h := shortcutSlope_mul_le_shortcutIterate t x
  rw [he] at h
  simpa only [shortcutSlope_eq_three_pow] using lt_of_le_of_lt h (slope_upper t y)

theorem physical_slope (t x : ℕ) (hx : 2^t ≤ x)
    (he : shortcutStep^[t] x = shortcutStep^[t] (3*x+2)) :
    shortcutOddCount t x = shortcutOddCount t (3*x+2)+1 := by
  have low : shortcutOddCount t (3*x+2) < shortcutOddCount t x := by
    by_contra! h
    exact (slope_meeting _ _ _ he.symm).not_ge
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (by omega))
  have high : shortcutOddCount t x < shortcutOddCount t (3*x+2)+2 := by
    by_contra! h
    have := Nat.two_pow_pos t
    apply (slope_meeting _ _ _ he).not_ge
    calc
      _ ≤ 3^shortcutOddCount t (3*x+2) * (9*x) := Nat.mul_le_mul_left _ (by omega)
      _ = 3^(shortcutOddCount t (3*x+2)+2) * x := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  omega


end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
open AffinePairAbsorptionKernel

private theorem grade_parity {e D X Y : ℤ} (h : Inv e D X Y) :
    Even D ↔ (Even X ↔ Even Y) := by
  have h3 (k : ℕ) : ¬ Even ((3:ℤ)^k) :=
    Int.not_even_iff_odd.mpr (Odd.pow ⟨1, by norm_num⟩)
  cases e <;> simp only [AffinePairAbsorptionKernel.Inv] at h <;> subst D <;>
    simp only [Int.even_sub,Int.even_mul,h3,false_or] <;> exact iff_comm

private theorem grade_step {e D X Y : ℤ} (h : Inv e D X Y) :
    (step e D X).1 = e + Y%2 - X%2 := by
  have par := grade_parity h
  simp only [Int.even_iff] at par
  rcases e with (_ | k) | (_ | k) <;>
    simp only [step, Int.even_iff] <;> split_ifs <;>
      simp only [Int.ofNat_eq_natCast, Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;> omega

/-- The signed grade records the exact difference in odd counts after
a common number of shortcut steps. -/
theorem run_grade (t : ℕ) (e D : ℤ) (x y : ℕ) (h : Inv e D (x:ℤ) (y:ℤ)) :
    (run e D (x:ℤ) t).1 =
      e + (shortcutOddCount t y:ℤ) - (shortcutOddCount t x:ℤ) := by
  induction t generalizing e D x y with
  | zero => simp [run,shortcutOddCount]
  | succ t ih =>
    have next := inv_step h
    rw [cast_shortcut,cast_shortcut] at next
    rw [run,cast_shortcut,ih _ _ _ _ next,grade_step h,
      shortcutOddCount_succ_mod,shortcutOddCount_succ_mod]
    push_cast
    omega

/-- A meeting of the actual arms x and 3x+2 with equal accumulated
grades is exactly a visit to the absorbing state. -/
theorem run_grade_zero (t x : ℕ)
    (he : shortcutStep^[t] x = shortcutStep^[t] (3*x+2))
    (hg : shortcutOddCount t x = shortcutOddCount t (3*x+2)+1) :
    run 1 2 (x:ℤ) t = (0,0) := by
  have h : Inv 1 2 (x:ℤ) ((3*x+2:ℕ):ℤ) := by
    change ((3*x+2:ℕ):ℤ) - 3^1*(x:ℤ) = 2
    push_cast
    ring
  have grade := run_grade t _ _ _ _ h
  rw [hg] at grade
  have zero : (run 1 2 (x:ℤ) t).1 = 0 := by omega
  have both := inv_run t h
  rw [zero,cast_iterate,cast_iterate,he] at both
  apply Prod.ext zero
  symm
  change 0 = (run 1 2 (x:ℤ) t).2
  simpa [AffinePairAbsorptionKernel.Inv] using both

end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset Function AffinePairAbsorptionKernel
open scoped Classical

/-- Above the dyadic scale, a numerical collision in this pair is a collision
of the two affine columns. No exceptional residues are lost. -/
theorem physical_iff (t x : ℕ) (hx : 2^t ≤ x) :
    shortcutStep^[t] x = shortcutStep^[t] (3*x+2) ↔ run 1 2 (x:ℤ) t = (0,0) := by
  refine ⟨fun he => run_grade_zero t x he (physical_slope t x hx he),?_⟩
  intro hr
  have hi : Inv 1 2 (x:ℤ) ((3*x+2:ℕ):ℤ) := by
    change ((3*x+2:ℕ):ℤ) - 3^1 * (x:ℤ) = 2
    push_cast
    ring
  have he := arms_eq_of_run hi hr
  rw [cast_iterate,cast_iterate] at he
  exact_mod_cast he

def separated (m r s k i : ℕ) : Prop :=
  shortcutStep^[k] (m*i+r) ≠ shortcutStep^[k] (m*i+s)

theorem physical_count (t n m r s c a b : ℕ) (hn : 2^t ≤ n) (ha : Odd (a:ℤ))
    (hl : ∀ i, shortcutStep^[c] (m*i+r) = a*i+b)
    (hr : ∀ i, shortcutStep^[c] (m*i+s) = 3*(a*i+b)+2) :
    miss (separated m r s (t+c)) 1 n (2^t) = surv t (1,2) := by
  have hv : a ≠ 0 := by rintro rfl; simp at ha
  have hh (i : ℕ) :
      separated m r s (t+c) (1*i+n) ↔
      run 1 2 ((a:ℤ)*i+((a:ℤ)*n+b)) t ≠ (0,0) := by
    have hw := Nat.le_mul_of_pos_left (1*i+n) (show 0<a by omega)
    unfold separated
    rw [iterate_add_apply,iterate_add_apply,hl,hr]
    have hp := physical_iff t (a*(1*i+n)+b) (by omega)
    push_cast at hp
    rw [show (a:ℤ)*(1*i+n)+b = (a:ℤ)*i+((a:ℤ)*n+b) by ring] at hp
    exact not_congr hp
  have H := Cylinders.count t (1,2) a ((a:ℤ)*n+b) ha
  simp only [Cylinders.live,sum_boole] at H
  unfold miss
  simp only [hh,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_eq_iff (by positivity : (2:ℝ)^t ≠ 0)).mpr
  rw [mul_comm (surv t (1,2))]
  exact H

/-- The two predictor pairs have exactly the same number of physical
nonmeetings on every full dyadic interval above the scale. -/
theorem same_survival (t n : ℕ) (hn : 2^t ≤ n) :
    miss (separated 2 0 1 (t+1)) 1 n (2^t) = surv t (1,2) ∧
    miss (separated 8 5 6 (t+3)) 1 n (2^t) = surv t (1,2) := by
  constructor
  · apply physical_count t n 2 0 1 1 1 0 hn (by decide)
    · intro i; simpa using (startAdjacent i).1
    intro i; simpa using (startAdjacent i).2
  apply physical_count t n 8 5 6 3 3 2 hn (by decide) (fun i => (startColumns i).1)
  intro i
  rw [(startColumns i).2]
  ring

theorem separation_floor (t n : ℕ) (ht : 1 ≤ t) (hn : 2^t ≤ n) :
    1 / (2 * Real.sqrt t) ≤
      min (miss (separated 2 0 1 (t+1)) 1 n (2^t))
          (miss (separated 8 5 6 (t+3)) 1 n (2^t)) := by
  rw [(same_survival t n hn).1,(same_survival t n hn).2,min_self]
  exact surv_lower _ (by decide) _ ht

end
end CollatzConjecture.PairClockTail
