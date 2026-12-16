import Collatz.Community.Ledger.WideAll
import Collatz.Community.Ledger.RiseFlexDensity

/-!
# The near-full depth comparison for the 1.35 M excess cap

The gap between 0.999999 M and 0.999996 M pays for the ninth power
of 3M+1, leaving a factor of at least 3^35 for the numerical comparison.
-/

namespace CollatzConjecture.WideFraction
open Real

private theorem scale {M l : ℕ} (large : 100000000 ≤ M)
    (deep : 999999*M ≤ 1000000*l) :
    (3:ℝ)^35 * ((3*(M:ℝ)+1)^9 * (3:ℝ)^(0.999996*(M:ℝ))) ≤ (3:ℝ)^l := by
  have hm : 100000000 ≤ (M:ℝ) := by exact_mod_cast large
  have dd : 999999*(M:ℝ) ≤ 1000000*(l:ℝ) := by exact_mod_cast deep
  have log3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
  -- Bound log(3M+1) by its tangent in the argument at 3^18.
  have tangent := log_le_sub_one_of_pos
    (show 0 < (3*(M:ℝ)+1) / 3^18 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at tangent
  norm_num at tangent
  have room : 9 * ((3*(M:ℝ)+1) / 3^18 - 1) ≤
      (0.000003*(M:ℝ) - 197) * log 3 := by
    apply le_trans _ (le_mul_of_one_le_right (by linarith only [hm]) log3)
    linarith only [hm]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_rpow (by norm_num), log_pow]
  push_cast
  linarith only [tangent, room, mul_le_mul_of_nonneg_right dd (by linarith only [log3] : 0 ≤ log 3)]

private theorem combine {x y t : ℝ} (pos : 0 < t) (early : x ≤ y)
    (late : 3^35 * y ≤ t * 3^16) :
    (32/5308443^2:ℝ)*(t*3^16) + 5*x + 100*y < 0.00005*t := by
  linarith only [pos, early, late]

theorem fraction {N d : ℕ} (large : 100000000 ≤ N+5) (hd : 11 ≤ d) (hn : d ≤ N)
    (deep : 999999*(N+5) ≤ 1000000*(d+5)) :
    (32/5308443^2:ℝ)*3^(d+5) + 5*(3:ℝ)^((0.964:ℝ)*((N+5:ℕ):ℝ)) +
      100*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.999996*((N+5:ℕ):ℝ)) <
        (0.00005:ℝ)*3^(d-11) := by
  have late := scale large deep
  have eq : (3:ℝ)^(d+5) = 3^(d-11)*3^16 := by
    rw [← pow_add, show d-11+16 = d+5 by omega]
  rw [eq] at late ⊢
  rw [mul_assoc (100:ℝ)]
  refine combine (by positivity) ?_ late
  have hm : 11 ≤ ((N+5:ℕ):ℝ) := by
    exact_mod_cast (hd.trans hn).trans (Nat.le_add_right N 5)
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (mul_le_mul_of_nonneg_right (by norm_num : (0.964:ℝ) ≤ 0.999996)
      (Nat.cast_nonneg (N+5)))).trans ?_
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [hm]))

#print axioms fraction
end CollatzConjecture.WideFraction

/-!
# Occupied residue classes through excess 1.35 M

Choose a single paid witness per class. Project those with excess at most
M directly. Each remaining witness gives a distinct supported lift.
-/

namespace CollatzConjecture.WideCells
open Function Finset

def Pay (N k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ 10000*shortcutOddCount j y ≤ 10000*q+13500*(N+5)

def Occupied (N d a : ℕ) : Prop := ∃ k, k % 3^d = a ∧ Pay N k

theorem split {N k : ℕ} (pay : Pay N k) :
    RiseProjection.AnyHeight N k ∨ WideData.Supported 1.35 (N+5) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := pay
  rcases le_or_gt (shortcutOddCount j y) (q+(N+5)) with low | high
  · exact .inl ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,low⟩
  obtain ⟨height,hu,lt⟩ := RiseCount.data fit
  refine .inr ⟨hu,lt,972*k+67,mq,q,j,y,height,by omega,rise,by omega,hit,by omega,?_⟩
  have excess : 20*(shortcutOddCount j y-q) ≤ 27*(N+5) := by omega
  have cast : 20*((shortcutOddCount j y-q:ℕ):ℝ) ≤ 27*((N+5:ℕ):ℝ) := by exact_mod_cast excess
  linarith only [cast]

-- The lower depth cutoff is needed only for the subsequent density estimate.
set_option linter.unusedVariables false in
theorem by_lifts {N d : ℕ} {U : Finset ℕ} (hm : 16 ≤ N+5) (hd : 11 ≤ d) (hn : d ≤ N)
    (paid : ∀ a ∈ U, Occupied N d a)
    (bound : ∀ W : Finset ℕ, (∀ u ∈ W, WideData.Supported 1.35 (N+5) u) →
      (W.card:ℝ) ≤ 100*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.999996*((N+5:ℕ):ℝ))) :
    (U.card:ℝ) ≤ (32/5308443^2:ℝ)*3^(d+5) +
      5*(3:ℝ)^((0.964:ℝ)*((N+5:ℕ):ℝ)) +
      100*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.999996*((N+5:ℕ):ℝ)) := by
  classical
  unfold Occupied at paid
  choose! k addr ok using paid
  have inj : Set.InjOn k (↑U) := by
    intro a ha b hb eq
    rw [← addr a ha, ← addr b hb, eq]
  let K := U.image k
  have distinct : Set.InjOn (fun x => x % 3^d) (↑K) := by
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    change k a % 3^d = k b % 3^d at eq
    rw [addr a ha, addr b hb] at eq
    exact congrArg k eq
  have chosen : ∀ x ∈ K, Pay N x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ok a ha
  have low := RiseFlexSmall.sharp (K := K.filter (RiseProjection.AnyHeight N)) hm hn
    (distinct.mono fun _ h => (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  let T := K.filter fun x => ¬ RiseProjection.AnyHeight N x
  have unique : Set.InjOn (RiseCount.number N) (↑T) := by
    intro x hx y hy eq
    exact RiseCount.number_inj (chosen x (mem_filter.mp hx).1).1
      (chosen y (mem_filter.mp hy).1).1 eq
  have high := bound (T.image (RiseCount.number N)) (by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨mem,neg⟩ := mem_filter.mp hx
    exact (split (chosen x mem)).resolve_left neg)
  rw [card_image_of_injOn unique] at high
  have both := add_le_add low high
  unfold T at both
  rw [← Nat.cast_add, card_filter_add_card_filter_not] at both
  rw [← card_image_of_injOn inj]
  exact both

#print axioms split
#print axioms by_lifts
end CollatzConjecture.WideCells

/-!
# At most one in 20000 addresses at almost full depth

The cap covers every clock and any height on the prescribed rise.
The estimate also holds after restricting to a particular cylinder.
-/
namespace CollatzConjecture.WideFinal

theorem near_full {N d : ℕ} {U : Finset ℕ} (large : 100000000 ≤ N+5) (hd : 11 ≤ d)
    (hn : d ≤ N) (paid : ∀ a ∈ U, WideCells.Occupied N d a)
    (deep : 999999*(N+5) ≤ 1000000*(d+5)) :
    (U.card:ℝ) < (0.00005:ℝ)*3^(d-11) :=
  (WideCells.by_lifts (by omega) hd hn paid (fun _ h => WideAll.at_135 h)).trans_lt
    (WideFraction.fraction large hd hn deep)

#print axioms near_full
end CollatzConjecture.WideFinal

/-!
# A moving excess cap approaching the critical value

The loss in the exponent of the uniform estimate supplies thirteen
powers of 3M+1. Nine absorb the prefactor, leaving four powers of
saving for excess strictly above M. The occupied-address estimate
retains a separate contribution from contacts through excess M.
-/
namespace CollatzConjecture.MovingCap
open CrossLog CrossPlan WideData Real Filter Finset
open scoped Topology

noncomputable def cap (M : ℕ) : ℝ :=
  critical - √(5200 * log (3*(M:ℝ)+1) / ((M:ℝ)*log 3))

variable {M N d u k : ℕ} {U : Finset ℕ}

theorem critical_gt : 1.354 < critical := by
  have bounds : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := CrossNumerics.lam_bounds
  have hp : 0 < beta := by unfold beta; linarith only [bounds.1]
  rw [critical, lt_div_iff₀ (by positivity)]
  unfold beta
  linarith only [bounds.2]

private theorem log3 : 0 < log 3 := log_pos (by norm_num)

private theorem loss_pos (hm : 1 ≤ M) :
    0 < 5200 * log (3*(M:ℝ)+1) / ((M:ℝ)*log 3) := by
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have lp := log_pos (show (1:ℝ) < 3*M+1 by linarith)
  have := log3
  positivity

theorem below (hm : 1 ≤ M) : cap M < critical :=
  sub_lt_self _ (Real.sqrt_pos.2 (loss_pos hm))

theorem limit : Tendsto cap atTop (𝓝 critical) := by
  have n := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h₁ : Tendsto (fun M : ℕ => log (M:ℝ) / M) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n
  have h₂ : Tendsto (fun M : ℕ => log 4 / (M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop n
  have h : Tendsto (fun M : ℕ => log (3*(M:ℝ)+1) / M) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h₂.add h₁) ?_ ?_
    · exact Eventually.of_forall fun M => div_nonneg (log_nonneg (by simp)) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with M hm
      have m : (1:ℝ) ≤ M := by exact_mod_cast hm
      change log (3*(M:ℝ)+1) / M ≤ log 4 / (M:ℝ) + log (M:ℝ) / M
      rw [← add_div, ← log_mul (by norm_num) (by linarith)]
      exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)
  have h' : Tendsto (fun M : ℕ => 5200 * log (3*(M:ℝ)+1) / ((M:ℝ)*log 3))
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,← mul_div_assoc,div_div] using
      (h.const_mul 5200).div_const (log 3)
  unfold cap
  simpa only [Real.sqrt_zero,sub_zero] using
    (tendsto_const_nhds (x := critical)).sub h'.sqrt

theorem eventually_above_135 : ∀ᶠ M : ℕ in atTop, 1.35 < cap M :=
  limit.eventually (lt_mem_nhds (by linarith only [critical_gt]))

private theorem power (hm : 1 ≤ M) :
    (3:ℝ)^((1-(critical-cap M)^2/400)*(M:ℝ)) * (3*(M:ℝ)+1)^13 = (3:ℝ)^M := by
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have hp := log3
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity),log_rpow (by norm_num),log_pow,log_pow,
    cap,sub_sub_cancel,Real.sq_sqrt (loss_pos hm).le]
  push_cast
  field_simp
  ring

/-- A power saving for the number of distinct supported lifts at excess above M. -/
theorem high (hm : 1 ≤ M) (all : ∀ u ∈ U, Supported (cap M) M u) :
    (U.card:ℝ) ≤ 100*(3:ℝ)^M/(3*(M:ℝ)+1)^4 := by
  rcases U.eq_empty_or_nonempty with empty | ⟨u,hu⟩
  · rw [empty,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨_,_,m,mq,q,j,y,_,_,_,_,_,excess,le⟩ := all u hu
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have lo : 1 < cap M := by
    apply lt_of_mul_lt_mul_right _ mp.le
    rw [one_mul]
    exact lt_of_lt_of_le (by exact_mod_cast excess) le
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (WideAll.uniform lo (below hm) all)
    (show 0 ≤ (3*(M:ℝ)+1)^4 by positivity)).trans_eq ?_
  conv_rhs => rw [← power hm]
  ring

private theorem loss (large : 100000000 ≤ M) : (critical-cap M)^2 ≤ 0.01 := by
  have m : 100000000 ≤ (M:ℝ) := by exact_mod_cast large
  have mp : (0:ℝ) < M := by linarith
  have hp := log3
  have tangent := log_le_sub_one_of_pos (show 0 < (3*(M:ℝ)+1) / 3^18 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at tangent
  push_cast at tangent
  rw [cap,sub_sub_cancel,Real.sq_sqrt (loss_pos (by omega : 1 ≤ M)).le,
    div_le_iff₀ (by positivity)]
  have lower := mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ log 3 by linarith only [log_three_gt_d9]) mp.le
  linarith only [m, tangent, lower, log_three_lt_d9]

theorem above (large : 100000000 ≤ M) : 1.25 < cap M := by
  have h : critical-cap M ≤ 0.1 := by nlinarith only [loss large]
  linarith only [critical_gt,h]

theorem above_135 (large : 10000000000 ≤ M) : 1.35 < cap M := by
  have m : 10000000000 ≤ (M:ℝ) := by exact_mod_cast large
  have mp : (0:ℝ) < M := by linarith
  have hp := log3
  have h : (critical-cap M)^2 ≤ 0.000016 := by
    have tangent := log_le_sub_one_of_pos (show 0 < (3*(M:ℝ)+1) / 3^22 by positivity)
    rw [log_div (by positivity) (by positivity),log_pow] at tangent
    push_cast at tangent
    rw [cap,sub_sub_cancel,Real.sq_sqrt (loss_pos (by omega : 1 ≤ M)).le,
      div_le_iff₀ (by positivity)]
    have lower := mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ log 3 by linarith only [log_three_gt_d9]) mp.le
    linarith only [m, tangent, lower, log_three_lt_d9]
  have le : critical-cap M ≤ 0.004 := by nlinarith only [h]
  linarith only [critical_gt,le]

private theorem low_power (large : 100000000 ≤ M) :
    (3:ℝ)^((0.964:ℝ)*M) ≤ (3:ℝ)^M/(3*(M:ℝ)+1)^4 := by
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans ?_ (power (by omega : 1 ≤ M)).le
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)))
    (pow_le_pow_right₀ (by simp) (by decide)) (by positivity) (by positivity)
  linarith only [loss large]

/-! ## Occupied addresses at the moving cap -/

def Pay (N k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧
    ((shortcutOddCount j y-q:ℕ):ℝ) ≤ cap (N+5)*((N+5:ℕ):ℝ)

def Occupied (N d a : ℕ) : Prop := ∃ k, k % 3^d = a ∧ Pay N k

theorem split (pay : Pay N k) :
    RiseProjection.AnyHeight N k ∨ Supported (cap (N+5)) (N+5) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,hq,rise,pos,cash,hit,ct⟩ := pay
  rcases le_or_gt (shortcutOddCount j y) (q+(N+5)) with low | high
  · exact .inl ⟨fit,q,mq,j,y,hq,rise,pos,cash,hit,low⟩
  obtain ⟨height,hu,lt⟩ := RiseCount.data fit
  exact .inr ⟨hu,lt,972*k+67,mq,q,j,y,height,by omega,rise,by omega,hit,by omega,ct⟩

/-- The first summand is the contribution from the estimate for excess ≤ N+5. -/
theorem cells (large : 100000000 ≤ N+5) (hn : d ≤ N)
    (paid : ∀ a ∈ U, Occupied N d a) :
    (U.card:ℝ) ≤ (32/5308443^2:ℝ)*3^(d+5) +
      105*(3:ℝ)^(N+5)/(3*((N+5:ℕ):ℝ)+1)^4 := by
  classical
  unfold Occupied at paid
  choose! k addr ok using paid
  have inj : Set.InjOn k (↑U) := by
    intro a ha b hb eq
    rw [← addr a ha, ← addr b hb, eq]
  let K := U.image k
  have distinct : Set.InjOn (fun x => x % 3^d) (↑K) := by
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    change k a % 3^d = k b % 3^d at eq
    rw [addr a ha, addr b hb] at eq
    exact congrArg k eq
  have chosen : ∀ x ∈ K, Pay N x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ok a ha
  have low := RiseFlexSmall.sharp (K := K.filter (RiseProjection.AnyHeight N))
    (by omega) hn (distinct.mono fun _ h => (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  let T := K.filter fun x => ¬ RiseProjection.AnyHeight N x
  have unique : Set.InjOn (RiseCount.number N) (↑T) := by
    intro x hx y hy eq
    exact RiseCount.number_inj (chosen x (mem_filter.mp hx).1).1
      (chosen y (mem_filter.mp hy).1).1 eq
  have upper := high (U := T.image (RiseCount.number N)) (by omega : 1 ≤ N+5) (by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨mem,neg⟩ := mem_filter.mp hx
    exact (split (chosen x mem)).resolve_left neg)
  rw [card_image_of_injOn unique] at upper
  have both := add_le_add low upper
  unfold T at both
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at both
  rw [← card_image_of_injOn inj]
  refine both.trans ?_
  calc
    _ ≤ (32/5308443^2:ℝ)*3^(d+5) + 5*((3:ℝ)^(N+5)/(3*((N+5:ℕ):ℝ)+1)^4) +
        100*(3:ℝ)^(N+5)/(3*((N+5:ℕ):ℝ)+1)^4 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (low_power large) (by norm_num)))
        le_rfl
    _ = _ := by ring

/-- Up to two base-three logarithms of missing digits are allowed. -/
theorem near_full (large : 100000000 ≤ N+5) (hd : 11 ≤ d) (hn : d ≤ N)
    (deep : 3^(N-d) ≤ (N+5)^2) (paid : ∀ a ∈ U, Occupied N d a) :
    (U.card:ℝ) < (0.00005:ℝ)*3^(d-11) := by
  have hm : 100000000 ≤ ((N+5:ℕ):ℝ) := by exact_mod_cast large
  have depth : (3:ℝ)^(N-d) ≤ ((N+5:ℕ):ℝ)^2 := by exact_mod_cast deep
  have bound : (10:ℝ)^16*3^(N-d) ≤ (3*((N+5:ℕ):ℝ)+1)^4 := by
    calc
      _ ≤ ((N+5:ℕ):ℝ)^2*((N+5:ℕ):ℝ)^2 := by
        have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100000000) hm 2
        exact mul_le_mul (by linarith only [sq]) depth (by positivity) (by positivity)
      _ = ((N+5:ℕ):ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hm]) _
  have err : 105*(3:ℝ)^(N+5)/(3*((N+5:ℕ):ℝ)+1)^4 ≤ (105/10^16:ℝ)*3^(d+5) := by
    rw [div_le_iff₀ (by positivity),show (3:ℝ)^(N+5) = 3^(d+5)*3^(N-d) by
      rw [← pow_add,show d+5+(N-d) = N+5 by omega]]
    linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ (3:ℝ)^(d+5) by positivity)]
  have total := (cells large hn paid).trans (add_le_add le_rfl err)
  rw [show (3:ℝ)^(d+5) = 3^(d-11)*3^16 by
    rw [← pow_add,show d-11+16 = d+5 by omega]] at total
  linarith only [total,show 0 < (3:ℝ)^(d-11) by positivity]

#print axioms limit
#print axioms above_135
#print axioms high
#print axioms cells
#print axioms near_full
end CollatzConjecture.MovingCap
