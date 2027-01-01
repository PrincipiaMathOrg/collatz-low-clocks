import Collatz.Community.Ledger.PairClockApplications
import Collatz.Community.Ledger.PairClockVariance
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Frozen pairs at the physical clock

Part lean-73deb1eea8e2. We use the actual affine kernel, signed grade
and physical-clock counting from PairClockTail, PairClockApplications and
PairClockVariance. The Wallis constant is for the embedded walk. In physical
time our proof gives two bounds with matching dependence on U. No sharp
physical constant or individual orbit assertion follows.

Besides the return and holding equations, subexponential gives a uniform
count of offsets with small expected absolute grade already at the physical
date t. This is finite and requires no asymptotic mixing hypothesis.
-/

namespace CollatzConjecture.PairClockTail
open Finset
open scoped Classical

private theorem blocks_miss (bad : ℕ → Prop) (L n : ℕ) (hL : 0 < L) (q : ℝ)
    (h : ∀ s ≥ n, miss bad 1 s L = q) (m : ℕ) (hm : 0 < m) :
    miss bad 1 n (m*L) = q := by
  have block (s : ℕ) (hs : n ≤ s) :
      (∑ j ∈ range L, if bad (j+s) then (1:ℝ) else 0) = q * L := by
    have H := h s hs
    simp only [miss, one_mul] at H
    rw [sum_boole]
    exact (div_eq_iff (by positivity : (L:ℝ) ≠ 0)).mp H
  have total (r : ℕ) :
      (∑ j ∈ range (r*L), if bad (j+n) then (1:ℝ) else 0) = q * (↑(r*L) : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp only [show ∀ j, r*L+j+n = j+(r*L+n) by intro j; omega]
      rw [block _ (by omega), Nat.cast_add, mul_add]
  have H := total m
  rw [sum_boole] at H
  simp only [miss, one_mul]
  exact (div_eq_iff (by positivity : (↑(m*L):ℝ) ≠ 0)).mpr H

/-- Any positive number of consecutive blocks gives the same physical miss rate. -/
theorem physical_blocks (t n m : ℕ) (hn : 2^t ≤ n) (hm : 0 < m) :
    miss (separated 8 5 6 (t+3)) 1 n (m * 2^t) = surv t (1,2) :=
  blocks_miss _ _ _ (by positivity) _ (fun s hs => (same_survival t s (hn.trans hs)).2) m hm

/-- The full octave at clock k contains eight complete blocks at clock k-3. -/
theorem physical_octave (k : ℕ) (hk : 3 ≤ k) :
    miss (separated 8 5 6 k) 1 (2^k) (2^k) = surv (k-3) (1,2) := by
  have h := physical_blocks (k-3) (2^k) 8
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 3)) (by decide)
  rw [show 8 * 2^(k-3) = 2^k by rw [show 8 = 2^3 by decide, ← pow_add,
    Nat.add_sub_of_le hk], Nat.sub_add_cancel hk] at h
  exact h

/-- With the original physical clock and the whole octave, the scaled
nonmeeting rate is bounded away from zero and from infinity. -/
theorem physical_octave_sharp :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ k : ℕ, 4 ≤ k →
      c₁ ≤ Real.sqrt k * miss (separated 8 5 6 k) 1 (2^k) (2^k) ∧
      Real.sqrt k * miss (separated 8 5 6 k) 1 (2^k) (2^k) ≤ c₂ := by
  obtain ⟨c₁,c₂,h₁,h₂,h⟩ := sharp (1,2) (by decide)
  refine ⟨c₁,2*c₂,h₁,by linarith,fun k hk => ?_⟩
  rw [physical_octave k (by omega)]
  let t := k-3
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : 0 < Real.sqrt t := by positivity
  have htk : Real.sqrt t ≤ Real.sqrt k :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hkt : Real.sqrt k ≤ 2 * Real.sqrt t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show k ≤ 4 * t by unfold t; omega)
  obtain ⟨hl,hu⟩ := h t ht
  have hs : 0 ≤ surv t (1,2) := le_trans (by positivity) hl
  constructor
  · rw [mul_comm]
    exact ((div_le_iff₀ ht').mp hl).trans (mul_le_mul_of_nonneg_left htk hs)
  · calc
      _ ≤ (2 * Real.sqrt t) * surv t (1,2) := mul_le_mul_of_nonneg_right hkt hs
      _ = 2 * (surv t (1,2) * Real.sqrt t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ ht').mp hu) (by norm_num)

end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail.Radial
open Filter
open scoped Topology
noncomputable section

private theorem wallis_exact (n : ℕ) :
    (2*(n:ℝ)+1) * walk (2*n) 1 ^ 2 = (Real.Wallis.W n)⁻¹ := by
  have choose : ((2*n).factorial : ℝ) =
      2^(2*n) * walk (2*n) 1 * n.factorial * n.factorial := by
    rw [central]
    have c := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n=n by omega] at c
    exact_mod_cast c.symm
  have fact : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [Real.Wallis.W_eq_factorial_ratio,inv_div,eq_div_iff (by positivity),
    choose,show 4*n=2*n*2 by omega,pow_mul]
  ring

private theorem central_asymptotic :
    Tendsto (fun n : ℕ => Real.sqrt (2*n+1) * walk (2*n) 1)
      atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
  have h := (Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ Real.pi_div_two_pos.ne').sqrt
  rw [inv_div] at h
  refine h.congr (fun n => ?_)
  rw [←wallis_exact,Real.sqrt_mul (by positivity),Real.sqrt_sq (nonneg _ _)]

private theorem scale_shift (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ) / (n+c))) atTop (𝓝 1) := by
  have big : Tendsto (fun n : ℕ => (n:ℝ)+c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h := ((tendsto_const_nhds (x := c)).div_atTop big).const_sub 1
  rw [sub_zero] at h
  have h' := h.sqrt
  rw [Real.sqrt_one] at h'
  refine h'.congr (fun n => ?_)
  congr 1
  field_simp
  ring

private theorem one_asymptotic :
    Tendsto (fun t : ℕ => Real.sqrt t * walk t 1)
      atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
  have dec : Antitone (fun u => walk u 1) := antitone_nat_of_succ_le (fun u => decreasing u 1)
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have low := (scale_shift 3 (by norm_num)).mul
    (central_asymptotic.comp ((tendsto_add_atTop_nat 1).comp half))
  rw [one_mul] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low (central_asymptotic.comp half) ?_ ?_
  · intro n
    dsimp only [Function.comp_def]
    have le : 2*(((n/2+1 : ℕ) : ℝ))+1 ≤ (n:ℝ)+3 := by
      exact_mod_cast (show 2*(n/2+1)+1 ≤ n+3 by omega)
    have copy : Real.sqrt (n/(n+3:ℝ)) * Real.sqrt (n+3) = Real.sqrt n := by
      rw [Real.sqrt_div (Nat.cast_nonneg n),div_mul_cancel₀ _ (by positivity)]
    rw [←mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le)
      (Real.sqrt_nonneg _)).trans_eq copy) (dec (by omega)) (nonneg _ _) (by positivity)
  · intro n
    dsimp only [Function.comp_def]
    have le : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    exact mul_le_mul (Real.sqrt_le_sqrt le) (dec (by omega)) (nonneg _ _) (by positivity)

/-- Exact diffusive tail constant for every fixed starting height. -/
theorem walk_limit (m : ℕ) : Tendsto (fun t : ℕ => Real.sqrt t * walk t m) atTop
    (𝓝 (Real.sqrt (2 / Real.pi) * m)) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [floor_zero]
  | one => simpa using one_asymptotic
  | more n before after =>
    have shifted := (scale_shift 1 (by norm_num)).mul (after.comp (tendsto_add_atTop_nat 1))
    rw [one_mul] at shifted
    have eq : Tendsto (fun t : ℕ => Real.sqrt t * walk (t+1) (n+1)) atTop
        (𝓝 (Real.sqrt (2 / Real.pi) * ((n+1:ℕ):ℝ))) := by
      refine shifted.congr (fun t => ?_)
      dsimp only [Function.comp_def]
      rw [Nat.cast_add,Nat.cast_one,Real.sqrt_div (Nat.cast_nonneg t),←mul_assoc,
        div_mul_cancel₀ _ (by positivity)]
    have h := (eq.const_mul 2).sub before
    rw [show 2*(Real.sqrt (2 / Real.pi) * ((n+1:ℕ):ℝ)) -
        Real.sqrt (2 / Real.pi) * n = Real.sqrt (2 / Real.pi) * ((n+2:ℕ):ℝ) by push_cast; ring] at h
    refine h.congr (fun t => ?_)
    rw [walk]
    ring

end
end CollatzConjecture.PairClockTail.Radial

namespace CollatzConjecture.PairClockTail
open Filter Topology
noncomputable section

/-- Expected number of clocks used up to and including the first mismatch,
truncated to the first n clocks. The mismatch is observed when D is odd. -/
def holding : ℕ → State → ℝ
  | 0, _ => 0
  | n+1, x => if Even x.2 then 1 + (holding n (left x) + holding n (right x)) / 2 else 1

def frozenOrder (x : State) : ℕ := ((3:ℕ)^level x - 1).factorization 2

private def ticks (s : ℕ) (d : ℤ) : ℕ :=
  if (2:ℤ)^s ∣ d then s+2 else d.natAbs.factorization 2 + 1

private theorem val_dvd {d : ℤ} (hd : d ≠ 0) (j : ℕ) :
    (2:ℤ)^j ∣ d ↔ j ≤ d.natAbs.factorization 2 := by
  rw [←Nat.prime_two.pow_dvd_iff_le_factorization (by omega : d.natAbs ≠ 0), ←Int.natCast_dvd]
  push_cast
  rfl

private theorem ticks_le (s : ℕ) (d : ℤ) : ticks s d ≤ s+2 := by
  unfold ticks
  split
  · exact le_rfl
  · rename_i h
    have hd : d ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    rw [val_dvd hd] at h
    omega

private theorem ticks_odd_quotient {s j : ℕ} {d p : ℤ} (hj : j ≤ s)
    (e : 2*d = 2^j*p) (hp : ¬Even p) : ticks s d = j := by
  have lo : ¬(2:ℤ)^(j+1) ∣ 2*d := by
    rw [e, pow_succ, mul_dvd_mul_iff_left (by positivity), ← even_iff_two_dvd]
    exact hp
  have nz : 2*d ≠ 0 := by intro z; rw [z] at lo; exact lo (dvd_zero _)
  have hd : d ≠ 0 := by omega
  have hi : (2:ℤ)^j ∣ 2*d := ⟨p,e⟩
  rw [val_dvd nz] at hi lo
  have v : (2*d).natAbs.factorization 2 = 1 + d.natAbs.factorization 2 := by
    rw [Int.natAbs_mul, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply]
    exact congrArg (· + d.natAbs.factorization 2) Nat.prime_two.factorization_self
  rw [ticks, ite_eq_right (mt (val_dvd hd s).mp (by omega))]
  omega

private theorem ticks_top {s : ℕ} {d p : ℤ} (e : 2*d = 2^s*p) :
    ticks s d = if Even p then s+2 else s := by
  split
  · rename_i h
    have hd : (2:ℤ)^s ∣ d := by
      rw [← mul_dvd_mul_iff_left (show (2:ℤ) ≠ 0 by decide), e, mul_comm 2,
        mul_dvd_mul_iff_left (by positivity), ← even_iff_two_dvd]
      exact h
    exact ite_eq_left hd
  · exact ticks_odd_quotient le_rfl e (by assumption)

private theorem ticks_even {s : ℕ} {D H L R : ℤ}
    (ld : 2*L = D) (rd : 2*R = 3*D+H)
    (hi : (2:ℤ)^s ∣ H) (lo : ¬ (2:ℤ)^(s+1) ∣ H) :
    ticks s L + ticks s R + 2 = 2 * ticks s D := by
  by_cases hs : (2:ℤ)^s ∣ D
  · obtain ⟨p,hp⟩ := hs
    obtain ⟨q,hq⟩ := hi
    have odd : ¬Even q := by
      rw [hq, pow_succ, mul_dvd_mul_iff_left (by positivity), ← even_iff_two_dvd] at lo
      exact lo
    have rr : 2*R = 2^s*(3*p+q) := by rw [rd,hp,hq]; ring
    rw [ticks_top (ld.trans hp), ticks_top rr, ticks, ite_eq_left (show (2:ℤ)^s ∣ D from ⟨p,hp⟩)]
    simp only [Int.even_add, Int.even_mul, show ¬Even (3:ℤ) by decide, odd, false_or, iff_false]
    split_ifs <;> omega
  · have nz : D ≠ 0 := by rintro rfl; exact hs (dvd_zero _)
    let j := D.natAbs.factorization 2
    have hj : j < s := lt_of_not_ge (mt (val_dvd nz s).mpr hs)
    obtain ⟨p,hp⟩ := (val_dvd nz j).mpr le_rfl
    have odd : ¬Even p := by
      have lo : ¬(2:ℤ)^(j+1) ∣ D := mt (val_dvd nz _).mp (Nat.not_succ_le_self j)
      rw [hp, pow_succ, mul_dvd_mul_iff_left (by positivity), ← even_iff_two_dvd] at lo
      exact lo
    obtain ⟨q,hq⟩ := dvd_trans (pow_dvd_pow (2:ℤ) hj) hi
    have rr : 2*R = 2^j*(3*p+2*q) := by rw [rd,hp,hq,pow_succ]; ring
    have odd' : ¬Even (3*p+2*q) := by simp [Int.even_add, Int.even_mul, odd]; decide
    rw [ticks_odd_quotient hj.le (ld.trans hp) odd, ticks_odd_quotient hj.le rr odd',
      ticks, ite_eq_right hs]
    unfold j
    omega

private theorem order_spec (x : State) (hx : 0 < level x) (j : ℕ) :
    (2:ℤ)^j ∣ 3^level x - 1 ↔ j ≤ frozenOrder x := by
  have gt : 1 < (3:ℕ)^level x := Nat.one_lt_pow hx.ne' (by decide)
  rw [frozenOrder, ← Nat.prime_two.pow_dvd_iff_le_factorization
      (by omega : (3:ℕ)^level x - 1 ≠ 0), ← Int.natCast_dvd_natCast, Int.natCast_sub gt.le]
  push_cast
  rfl

private theorem even_gap (x : State) : (2:ℤ) ∣ 3^level x - 1 := by
  rw [← even_iff_two_dvd, Int.even_sub]
  have h3 := Odd.pow (show Odd (3:ℤ) by decide) (n:=level x)
  simp [Int.not_even_iff_odd.mpr h3]

private theorem ticks_kernel (x : State) (hx : 0 < level x) (he : Even x.2) :
    ticks (frozenOrder x) (left x).2 + ticks (frozenOrder x) (right x).2 + 2 =
      2 * ticks (frozenOrder x) x.2 := by
  have hi := (order_spec x hx (frozenOrder x)).mpr le_rfl
  have lo := mt (order_spec x hx (frozenOrder x+1)).mp (Nat.not_succ_le_self _)
  have even := even_gap x
  have ez : Even (0:ℤ) := by decide
  have no : ¬Even (1:ℤ) := by decide
  rcases x with ⟨e|e,D⟩
  · change (2:ℤ) ∣ 3^e - 1 at even
    refine ticks_even (H := -(3^e-1)) ?_ ?_ (dvd_neg.mpr hi) (mt dvd_neg.mp lo)
    all_goals simp only [left,right,AffinePairAbsorptionKernel.step,he,ez,no,↓reduceIte]
    all_goals simp only [Int.even_iff] at he; omega
  · change (2:ℤ) ∣ 3^(e+1) - 1 at even
    refine ticks_even (H := 3^(e+1)-1) ?_ ?_ hi lo
    all_goals simp only [left,right,AffinePairAbsorptionKernel.step,he,ez,no,↓reduceIte]
    all_goals simp only [Int.even_iff] at he; omega

/-- Frozen grade holding time, including the terminal mismatch. -/
def frozenMean (x : State) : ℝ := ticks (frozenOrder x) x.2

theorem frozenMean_eq (x : State) :
    frozenMean x = if (2:ℤ)^frozenOrder x ∣ x.2 then (frozenOrder x : ℝ) + 2
      else (x.2.natAbs.factorization 2 : ℝ) + 1 := by
  unfold frozenMean ticks
  split <;> push_cast <;> rfl

theorem frozenMean_even (x : State) (hx : 0 < level x) (he : Even x.2) :
    frozenMean x = 1 + (frozenMean (left x) + frozenMean (right x)) / 2 := by
  obtain ⟨hl,hr⟩ := level_even x he
  have eq : (ticks (frozenOrder x) (left x).2 : ℝ) + ticks (frozenOrder x) (right x).2 + 2 =
      2 * ticks (frozenOrder x) x.2 := by
    exact_mod_cast ticks_kernel x hx he
  have l : frozenOrder (left x) = frozenOrder x := by rw [frozenOrder,hl]; rfl
  have r : frozenOrder (right x) = frozenOrder x := by rw [frozenOrder,hr]; rfl
  simp only [frozenMean,l,r]
  linarith

theorem frozenMean_odd (x : State) (hx : 0 < level x) (ho : ¬Even x.2) :
    frozenMean x = 1 := by
  have pos : 1 ≤ frozenOrder x := (order_spec x hx 1).mp (by simpa using even_gap x)
  have nd : ¬ (2:ℤ) ∣ x.2 := mt even_iff_two_dvd.mpr ho
  have nz : x.2 ≠ 0 := by intro z; rw [z] at nd; exact nd (dvd_zero _)
  have nv : ¬1 ≤ x.2.natAbs.factorization 2 := mt (val_dvd nz 1).mpr (by simpa using nd)
  have no : ¬ (2:ℤ)^frozenOrder x ∣ x.2 := mt (val_dvd nz _).mp (by omega)
  rw [frozenMean_eq, ite_eq_right no, show x.2.natAbs.factorization 2 = 0 by omega]
  norm_num

def frozenRatio (x : State) : ℝ := 1 - 1 / ((frozenOrder x : ℝ) + 2)

private theorem ratio_bound (x : State) : 0 ≤ frozenRatio x ∧ frozenRatio x < 1 := by
  unfold frozenRatio
  constructor
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) (frozenOrder x)]
  · exact sub_lt_self _ (by positivity)

private theorem ratio_step (x : State) :
    frozenMean x - 1 ≤ frozenRatio x * frozenMean x := by
  have h : frozenMean x ≤ (frozenOrder x : ℝ) + 2 := by
    unfold frozenMean
    exact_mod_cast ticks_le (frozenOrder x) x.2
  rw [frozenRatio, sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by positivity), one_mul]
  exact h

theorem holding_error (x : State) (hx : 0 < level x) (n : ℕ) :
    0 ≤ frozenMean x - holding n x ∧
    frozenMean x - holding n x ≤ frozenRatio x ^ n * frozenMean x := by
  have nn (y : State) : 0 ≤ frozenMean y := Nat.cast_nonneg _
  induction n generalizing x with
  | zero => simp [holding,nn]
  | succ n ih =>
    rw [holding]
    split
    · rename_i he
      obtain ⟨hl,hr⟩ := level_even x he
      obtain ⟨al,bl⟩ := ih (left x) (by omega)
      obtain ⟨ar,br⟩ := ih (right x) (by omega)
      have l : frozenRatio (left x) = frozenRatio x := by simp only [frozenRatio,frozenOrder,hl]
      have r : frozenRatio (right x) = frozenRatio x := by simp only [frozenRatio,frozenOrder,hr]
      rw [l] at bl
      rw [r] at br
      have m := frozenMean_even x hx he
      constructor
      · linarith only [m,al,ar]
      · have w := mul_le_mul_of_nonneg_left (ratio_step x) (pow_nonneg (ratio_bound x).1 n)
        rw [pow_succ]
        have e := congrArg (fun z => frozenRatio x^n * z) m
        linarith only [w,m,e,bl,br]
    · rename_i ho
      rw [frozenMean_odd x hx ho, sub_self, mul_one]
      exact ⟨le_rfl,pow_nonneg (ratio_bound x).1 _⟩

theorem holding_limit (x : State) (hx : 0 < level x) :
    Tendsto (fun n => holding n x) atTop (𝓝 (frozenMean x)) := by
  obtain ⟨h₀,h₁⟩ := ratio_bound x
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const (frozenMean x)
  rw [zero_mul] at hp
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n => frozenMean x - holding n x) tendsto_const_nhds hp
    (fun n => (holding_error x hx n).1) (fun n => (holding_error x hx n).2)
  simpa using (tendsto_const_nhds (x := frozenMean x)).sub h

end
end CollatzConjecture.PairClockTail

/-!
# The harmonic potential is the limiting expected absolute grade

The increment at each physical clock is exactly the probability of
departing from zero grade. The wallet bounds their total expectation.
No independence between the two parity streams is assumed.
-/
namespace CollatzConjecture.PairClockTail.Frozen
noncomputable section
open Filter Topology

def H (x : State) : ℝ := level x
def jump (x : State) : ℝ := if level x = 0 ∧ ¬Even x.2 then 1 else 0
def height (t : ℕ) (x : State) := kmean H t x
def U (x : State) := ⨆ t, height t x
def u (D : ℤ) := U (0,D)

theorem height_step (x : State) :
    (H (left x) + H (right x)) / 2 = H x + jump x := by
  unfold H jump
  by_cases h : Even x.2
  · rw [(level_even x h).1, (level_even x h).2]
    simp only [h,not_true_eq_false,and_false,↓reduceIte]
    ring
  rcases level_odd x h with ⟨a,b⟩|⟨a,b⟩|⟨c,a,b⟩
  · rw [a,← b]
    simp only [show level (right x) + 1 ≠ 0 by omega,false_and,↓reduceIte,Nat.cast_add,Nat.cast_one]
    ring
  · rw [a,← b]
    simp only [show level (left x) + 1 ≠ 0 by omega,false_and,↓reduceIte,Nat.cast_add,Nat.cast_one]
    ring
  · norm_num [h,c,a,b]

theorem height_succ (t : ℕ) (x : State) :
    height (t+1) x = (height t (left x)+height t (right x))/2 := rfl

theorem height_gain (t : ℕ) (x : State) :
    height (t+1) x = height t x + kmean jump t x := by
  induction t generalizing x with
  | zero => exact height_step x
  | succ t ih =>
    rw [height_succ, ih, ih, height_succ t, kmean]
    ring

theorem height_mono (x : State) : Monotone (fun n => height n x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [height_gain]
  apply le_add_of_nonneg_right
  induction n generalizing x with
  | zero => simp only [kmean,jump]; split <;> norm_num
  | succ n ih => rw [kmean]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem bound (t : ℕ) (x : State) : height t x ≤ H x + wallet x := by
  induction t generalizing x with
  | zero => exact le_add_of_nonneg_right (wallet_nonneg _)
  | succ t ih =>
    have cost : jump x ≤ if level x = 0 then returnU x else 0 := by
      by_cases hx : x = (0,0)
      · subst x
        norm_num [jump,level,returnU]
      have he : 0 ≤ energy x := Real.sqrt_nonneg _
      by_cases g : level x = 0 <;> simp [jump,g,returnU,hx]
      split <;> linarith
    rw [height_succ]
    linarith only [cost, wallet_returns.2.2.2.2 x, height_step x, ih (left x), ih (right x)]

theorem height_limit (x : State) : Tendsto (fun t => height t x) atTop (𝓝 (U x)) :=
  tendsto_atTop_ciSup (height_mono x) (show BddAbove (Set.range (fun t => height t x)) from
    ⟨H x + wallet x,by rintro _ ⟨t,rfl⟩; exact bound t x⟩)

theorem height_le (t : ℕ) (x : State) : height t x ≤ U x :=
  ge_of_tendsto (height_limit x) ((eventually_ge_atTop t).mono fun _ h => height_mono x h)

theorem U_bounds (x : State) : H x ≤ U x ∧ U x ≤ H x + wallet x :=
  ⟨height_le 0 x,le_of_tendsto (height_limit x) (Eventually.of_forall fun t => bound t x)⟩

theorem U_zero : U (0,0) = 0 := by
  have h := U_bounds (0,0)
  rw [wallet_origin,add_zero] at h
  exact h.2.antisymm h.1

theorem harmonic (x : State) : U x = (U (left x)+U (right x))/2 :=
  tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (height_limit x))
    (((height_limit (left x)).add (height_limit (right x))).div_const 2)

theorem excursions (x : State) :
    HasSum (fun n => kmean jump n x) (U x - H x) := by
  have h : ∀ t, (∑ n ∈ Finset.range t, kmean jump n x) = height t x - H x := by
    intro t
    induction t with
    | zero => change _ = H x - H x; simp
    | succ t ih => rw [Finset.sum_range_succ, ih,height_gain]; ring
  have ht := (height_limit x).sub_const (H x)
  refine (hasSum_iff_tendsto_nat_of_nonneg (f := fun n => kmean jump n x) ?_ _).mpr ?_
  · intro n
    have ha := height_mono x (Nat.le_succ n)
    simp only [height_gain] at ha
    linarith
  simpa only [h] using ht

theorem u_even (D : ℤ) (h : Even D) :
    u D = (u (D/2) + u (3*D/2))/2 := by
  have eq := harmonic (0,D)
  simpa [u,left,right,AffinePairAbsorptionKernel.step,h] using eq

/-- The stopped expectation of u on first reaching grade zero, with zero
reward if no return has occurred by the specified physical horizon. -/
def landing : ℕ → State → ℝ
  | 0, x => if level x = 0 then u x.2 else 0
  | n+1, x => if level x = 0 then u x.2 else
      (landing n (left x) + landing n (right x))/2

theorem landing_zero (t : ℕ) (x : State) (h : level x = 0) :
    landing t x = U x := by
  rcases x with ⟨e,D⟩
  simp [level] at h
  subst e
  cases t <;> simp [landing,level,u]

theorem residual_step (x : State) (h : level x ≠ 0) :
    U x - H x = ((U (left x)-H (left x)) + (U (right x)-H (right x)))/2 := by
  have s := height_step x
  simp only [jump,h,false_and,↓reduceIte] at s
  linarith only [s,harmonic x]

theorem landing_error (t : ℕ) (x : State) :
    0 ≤ U x - H x - landing t x ∧
    U x - H x - landing t x ≤ kmean wallet t x := by
  induction t generalizing x with
  | zero =>
    by_cases h : level x = 0
    · rw [landing_zero _ _ h,H,h,Nat.cast_zero,sub_zero,sub_self,kmean]
      exact ⟨le_rfl,wallet_nonneg _⟩
    rw [landing,ite_eq_right h,sub_zero,kmean]
    exact ⟨sub_nonneg.mpr (U_bounds x).1,by linarith only [(U_bounds x).2]⟩
  | succ t ih =>
    have hl := ih (left x)
    have hr := ih (right x)
    rw [kmean]
    by_cases h : level x = 0
    · rw [landing_zero _ _ h,H,h,Nat.cast_zero,sub_zero,sub_self]
      exact ⟨le_rfl,div_nonneg (add_nonneg (hl.1.trans hl.2) (hr.1.trans hr.2)) (by norm_num)⟩
    rw [landing,ite_eq_right h,residual_step x h]
    constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

theorem wallet_upper (x : State) :
    wallet x ≤ (stake + 780000) * surv 0 x + 100 * energy x := by
  by_cases hx : x = (0,0)
  · subst x
    rw [wallet_origin]
    exact add_nonneg (mul_nonneg (add_nonneg stake_pos.le (by norm_num))
      (surv_probability _ _).1) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have he : 0 ≤ energy x := Real.sqrt_nonneg _
  have hq : Q x ≤ energy x :=
    mul_le_of_le_one_left he (pow_le_one₀ (by norm_num) (by norm_num))
  have hr : reserve x ≤ 7800 :=
    (reserve_bounds x).2.trans (sub_le_self _ (by positivity))
  rw [surv,ite_eq_right hx,wallet,capital]
  linarith only [hq,hr,mul_nonneg stake_pos.le (bonus_nonneg x)]

theorem wallet_estimate (t : ℕ) (x : State) :
    kmean wallet t x ≤ (stake + 780000) * surv t x + 100 * kmean energy t x := by
  induction t generalizing x with
  | zero => exact wallet_upper _
  | succ t ih =>
    rw [kmean,surv,kmean]
    linarith only [ih (left x),ih (right x)]

theorem energy_late (s t : ℕ) (x : State) :
    kmean energy (s+t) x ≤ 100/3 * surv t x + (97/100:ℝ)^s * kmean energy t x := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = (0,0)
    · subst x
      have a : kmean energy s (0,0) = 0 := by
        induction s with
        | zero => simp [kmean,energy]
        | succ s ih =>
          rw [kmean,show left (0,0) = (0,0) by decide,show right (0,0) = (0,0) by decide,ih]
          ring
      simp [a,surv,kmean,energy]
    rw [Nat.add_zero,surv,ite_eq_right h,kmean]
    linarith only [kmean_energy s x,show (0:ℝ) ≤ (97/100:ℝ)^s by positivity]
  | succ t ih =>
    rw [←Nat.add_assoc,kmean,surv,kmean]
    linarith only [ih (left x),ih (right x)]

theorem survival_vanishes (x : State) : Tendsto (fun t => surv t x) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => Real.sqrt t) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=scale*(1+level x+energy x))).div_atTop ht)
    (Eventually.of_forall fun n => (surv_probability n x).1) ?_
  filter_upwards [eventually_ge_atTop 1] with t h
  exact (le_div_iff₀ (by positivity)).mpr (basic_bound x t h)

theorem energy_vanishes (x : State) :
    Tendsto (fun t => kmean energy t x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
  have g := tendsto_atTop_mono (g:=fun n : ℕ => n - n/2) (by intro n; omega) h
  have l := ((survival_vanishes x).comp h).const_mul (100/3:ℝ)
  have r := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(97/100:ℝ))
    (by norm_num) (by norm_num)).comp g).mul_const (100/3+energy x)
  have hi := l.add r
  simp only [mul_zero,zero_mul,add_zero,Function.comp_def] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi ?_ ?_
  · intro n
    change 0 ≤ kmean energy n x
    clear hi l r
    induction n generalizing x with
    | zero => exact Real.sqrt_nonneg _
    | succ n ih =>
      rw [kmean]
      exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)
  intro n
  have b := energy_late (n-n/2) (n/2) x
  rw [Nat.sub_add_cancel (by omega)] at b
  refine b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hv : 0 ≤ energy x := Real.sqrt_nonneg _
  have hp : (0:ℝ) ≤ (97/100:ℝ)^(n/2) := by positivity
  have p := pow_le_one₀ (n:=n/2) (by norm_num : (0:ℝ) ≤ 97/100)
    (by norm_num : (97/100:ℝ) ≤ 1)
  linarith only [kmean_energy (n/2) x,mul_le_of_le_one_left hv p,hp]

theorem landing_limit (x : State) :
    Tendsto (fun t => landing t x) atTop (𝓝 (U x - H x)) := by
  have l := ((survival_vanishes x).const_mul (stake + 780000)).add
    ((energy_vanishes x).const_mul 100)
  simp only [mul_zero,add_zero] at l
  have h := (tendsto_const_nhds (x:=U x-H x)).sub l
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    linarith only [(landing_error n x).2,wallet_estimate n x]
  intro n
  exact sub_nonneg.mp (landing_error n x).1

/-- At odd lag, pay one departure, then collect u on the following
return to zero grade. The expected return reward is a real limit. -/
theorem u_odd (D : ℤ) (h : ¬Even D) :
    Tendsto (fun t => 1 + (landing t (left (0,D)) + landing t (right (0,D)))/2)
      atTop (𝓝 (u D)) := by
  have l := (((landing_limit (left (0,D))).add
    (landing_limit (right (0,D)))).div_const 2).const_add 1
  have s := height_step (0,D)
  have z : H (0,D) = 0 := by simp [H,level]
  rw [z, show jump (0,D)=1 by simp [jump,level,h]] at s
  convert l using 2
  unfold u
  linarith only [s,harmonic (0,D)]

end
end CollatzConjecture.PairClockTail.Frozen

/-!
# Averaging the affine kernel over a complete dyadic interval of offsets

An odd affine parametrization of the offset remains odd affine after
splitting its parameter by parity and taking one step.  Thus the grade,
averaged over a full dyadic interval at the physical clock, follows a
lazy symmetric walk.  A quartic minorant controls its first absolute moment.
-/

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset

private theorem half_lift (e b : ℤ) (B : State → State) (hB : B = left ∨ B = right) :
    ∃ k : ℤ, Odd k ∧ ∀ z : ℤ, B (e,b + 2*z) =
      ((B (e,b)).1, (B (e,b)).2 + k*z) := by
  have ev (z : ℤ) : Even (b+2*z) ↔ Even b := by rw [Int.even_iff,Int.even_iff]; omega
  rcases hB with rfl | rfl <;> by_cases h : Even b <;>
    rcases e with (_ | i) | (_ | i) <;>
    first
    | refine ⟨1, by decide, fun z => ?_⟩
      simp [left,right,AffinePairAbsorptionKernel.step,ev,h]; omega
    | refine ⟨3, by decide, fun z => ?_⟩
      simp [left,right,AffinePairAbsorptionKernel.step,ev,h]; omega

private theorem grade_edges (w : ℤ → ℝ) (e b : ℤ) :
    w (left (e,b)).1 + w (right (e,b)).1 =
      if Even b then 2*w e else w (e+1)+w (e-1) := by
  by_cases h : Even b
  · cases e <;> simp [left,right,AffinePairAbsorptionKernel.step,h,two_mul]
  obtain ⟨hl,hr⟩ := kGrade_step (e,b)
  simp only [kGrade,kMove,h,ite_false] at hl hr
  have leq : (left (e,b)).1 = e+1 := by exact_mod_cast hl
  have req : (right (e,b)).1 = e-1 := by exact_mod_cast hr
  rw [ite_eq_right h, leq, req]

private theorem range_split (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

/-- The lazy symmetric walk keeps its grade with probability 1/2. -/
def lagWalk (f : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, e => f e
  | t+1, e => (2*lagWalk f t e + lagWalk f t (e+1) + lagWalk f t (e-1))/4

theorem dyadic_lag_walk (f : ℤ → ℝ) (t : ℕ) (e a b : ℤ) (ha : Odd a) :
    ∑ i ∈ range (2^t), kmean (fun x => f x.1) t (e,b+a*i) =
      2^t * lagWalk f t e := by
  induction t generalizing e a b with
  | zero => simp [kmean,lagWalk]
  | succ t ih =>
    have child (d : ℤ) (B : State → State) (hB : B = left ∨ B = right) :
        ∑ i ∈ range (2^t), kmean (fun x => f x.1) t (B (e,d+2*(a*i))) =
          2^t * lagWalk f t (B (e,d)).1 := by
      obtain ⟨k,hk,heq⟩ := half_lift e d B hB
      simp_rw [heq, ← mul_assoc k a]
      exact ih _ _ _ (hk.mul ha)
    have pair (d : ℤ) :
        ∑ i ∈ range (2^t), kmean (fun x => f x.1) (t+1) (e,d+2*(a*i)) =
          2^t * (if Even d then 2*lagWalk f t e
            else lagWalk f t (e+1) + lagWalk f t (e-1)) / 2 := by
      simp only [kmean, div_eq_mul_inv]
      rw [← sum_mul, sum_add_distrib, child d left (Or.inl rfl), child d right (Or.inr rfl),
          ← mul_add, grade_edges]
    have alt : Even (b+a) ↔ ¬ Even b := by
      rw [Int.even_iff,Int.even_iff]
      rw [Int.odd_iff] at ha
      omega
    have ae (i : ℕ) : b+a*↑(2*i) = b+2*(a*i) := by push_cast; ring
    have ao (i : ℕ) : b+a*↑(2*i+1) = b+a+2*(a*i) := by push_cast; ring
    rw [pow_succ' (2 : ℕ), range_split]
    simp_rw [ae,ao]
    rw [pair, pair, lagWalk, pow_succ]
    by_cases hb : Even b <;> simp [alt,hb] <;> ring

/-- Evaluate a quartic lower envelope with the second and fourth moments
of the lazy walk. At time zero the gap is |e| (|e| - s)² (|e| + 2s). -/
private theorem lag_quartic (s : ℝ) (hs : 0 ≤ s) (t : ℕ) (e : ℤ) :
    3*s^2*((e:ℝ)^2+t/2) - ((e:ℝ)^4 + 3*t*(e:ℝ)^2 + 3*(t:ℝ)^2/4 - t/4)
      ≤ 2*s^3 * lagWalk (fun z => (z.natAbs : ℝ)) t e := by
  induction t generalizing e with
  | zero =>
    simp only [lagWalk, Nat.cast_zero]
    have sq : (e.natAbs:ℝ)^2 = (e:ℝ)^2 := by
      simp
    have fourth : (e.natAbs:ℝ)^4 = (e:ℝ)^4 := by
      rw [show (4:ℕ) = 2*2 by rfl, pow_mul, sq, pow_mul]
    rw [← sq, ← fourth]
    have hn : 0 ≤ (e.natAbs:ℝ) * ((e.natAbs:ℝ)-s)^2 * ((e.natAbs:ℝ)+2*s) := by positivity
    linarith only [hn]
  | succ t ih =>
    have hl := ih (e+1)
    have hr := ih (e-1)
    rw [lagWalk]
    push_cast at hl hr ⊢
    linarith only [hl,hr,ih e]

theorem lagWalk_abs_lower (t : ℕ) :
    3 * Real.sqrt t / 8 ≤ lagWalk (fun z => (z.natAbs : ℝ)) t 0 := by
  by_cases ht : t = 0
  · simp [ht,lagWalk]
  let s := Real.sqrt t
  have hp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have sq : s^2 = t := Real.sq_sqrt (by positivity)
  have h := lag_quartic s hp.le t 0
  rw [Int.cast_zero, ← sq] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*s^3 by positivity)
  change 2*s^3 * (3*s/8) ≤ _
  linarith only [h, sq_nonneg s]

/-- The complete dyadic sum of the expected absolute grade at grade-zero
starts grows at least as fast as the number of offsets times √t. -/
theorem dyadic_lag_lower (t : ℕ) :
    (2:ℝ)^t * Real.sqrt t / 4 ≤
      ∑ D ∈ range (2^t), kmean (fun x => (level x : ℝ)) t (0,(D:ℤ)) := by
  have hw := dyadic_lag_walk (fun z => (z.natAbs : ℝ)) t 0 1 0 (by decide)
  simp only [one_mul,zero_add] at hw
  unfold level
  rw [hw]
  have h := mul_le_mul_of_nonneg_left (lagWalk_abs_lower t) (show (0:ℝ) ≤ 2^t by positivity)
  linarith only [h, show 0 ≤ (2:ℝ)^t * Real.sqrt t by positivity]


/-- Generating function for the number of disagreements in the first t steps. -/
def moveGen (z : ℝ) : ℕ → State → ℝ
  | 0, _ => 1
  | t+1, x => (if Even x.2 then 1 else z) *
      ((moveGen z t (left x) + moveGen z t (right x))/2)

/-- Averaging the move generating function over any odd affine dyadic
interval gives the unnormalized binomial generating function. -/
theorem dyadic_moveGen (z : ℝ) (t : ℕ) (e a b : ℤ) (ha : Odd a) :
    ∑ i ∈ range (2^t), moveGen z t (e,b+a*i) = (1+z)^t := by
  induction t generalizing e a b with
  | zero => simp [moveGen]
  | succ t ih =>
    have child (d : ℤ) (B : State → State) (hB : B = left ∨ B = right) :
        ∑ i ∈ range (2^t), moveGen z t (B (e,d+2*(a*i))) = (1+z)^t := by
      obtain ⟨k,hk,heq⟩ := half_lift e d B hB
      simp_rw [heq, ← mul_assoc k a]
      exact ih _ _ _ (hk.mul ha)
    have pair (d : ℤ) :
        ∑ i ∈ range (2^t), moveGen z (t+1) (e,d+2*(a*i)) =
          (if Even d then 1 else z) * (1+z)^t := by
      have par (u : ℤ) : Even (d+2*u) ↔ Even d := by rw [Int.even_iff,Int.even_iff]; omega
      simp only [moveGen, par, div_eq_mul_inv]
      rw [← mul_sum, ← sum_mul, sum_add_distrib, child d left (Or.inl rfl),
          child d right (Or.inr rfl)]
      ring
    have alt : Even (b+a) ↔ ¬Even b := by
      rw [Int.even_iff,Int.even_iff]
      rw [Int.odd_iff] at ha
      omega
    have ae (i : ℕ) : b+a*↑(2*i) = b+2*(a*i) := by push_cast; ring
    have ao (i : ℕ) : b+a*↑(2*i+1) = b+a+2*(a*i) := by push_cast; ring
    rw [pow_succ' (2 : ℕ), range_split]
    simp_rw [ae,ao]
    rw [pair, pair, pow_succ]
    by_cases hb : Even b <;> simp [alt,hb] <;> ring

theorem moveGen_nonneg (z : ℝ) (hz : 0 ≤ z) (t : ℕ) (x : State) :
    0 ≤ moveGen z t x := by
  induction t generalizing x with
  | zero => simp [moveGen]
  | succ t ih =>
    rw [moveGen]
    exact mul_nonneg (by split <;> positivity)
      (div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num))

private theorem lag_exp_midpoint (a b : ℝ) :
    Real.exp ((a+b)/2) ≤ (Real.exp a + Real.exp b)/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, ← Real.exp_add, show (a+b)/2 + (a+b)/2 = a+b by ring, Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp a - Real.exp b)]

/-- At each fixed initial state, variance is the expected number of moves. -/
theorem moveGen_jensen (z : ℝ) (hz : 0 < z) (t : ℕ) (x : State) :
    Real.exp (kVar t x * Real.log z) ≤ moveGen z t x := by
  induction t generalizing x with
  | zero => simp [moveGen,kVar_zero]
  | succ t ih =>
    have id : Real.exp (kMove x * Real.log z) = if Even x.2 then 1 else z := by
      unfold kMove
      split <;> simp [Real.exp_log hz]
    rw [moveGen, kVar_next, add_mul, Real.exp_add, id, mul_comm _ (if Even x.2 then 1 else z),
      div_mul_eq_mul_div, add_mul]
    apply mul_le_mul_of_nonneg_left _ (by split <;> positivity)
    exact (lag_exp_midpoint _ _).trans
      (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num))

theorem moveGen_lower (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) (t : ℕ) (x : State)
    (r : ℕ) (hr : kVar t x ≤ r) : z^r ≤ moveGen z t x := by
  have hl : Real.log z ≤ 0 := Real.log_nonpos hz.le hu
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hr hl)
  rw [Real.exp_nat_mul, Real.exp_log hz] at h
  exact h.trans (moveGen_jensen z hz t x)

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail.Frozen
open Filter Topology Finset
noncomputable section

def c₀ := Real.sqrt (2/Real.pi)

theorem c₀_pos : 0 < c₀ := Real.sqrt_pos.2 (div_pos (by norm_num) Real.pi_pos)

private theorem reflected (s : ℕ) (x : State) :
    Tendsto (fun t : ℕ => kmean (fun y => Real.sqrt t * Radial.walk t (level y)) s x)
      atTop (𝓝 (c₀ * height s x)) := by
  induction s generalizing x with
  | zero => exact Radial.walk_limit (level x)
  | succ s ih =>
    rw [height_succ,mul_div_assoc',mul_add]
    exact ((ih _).add (ih _)).div_const _

private theorem reflected_le (t s : ℕ) (x : State) :
    kmean (fun y => Real.sqrt t * Radial.walk t (level y)) s x ≤
      Real.sqrt t * surv (t+s) x := by
  induction s generalizing x with
  | zero => exact mul_le_mul_of_nonneg_left (Radial.dominates t x).1 (Real.sqrt_nonneg _)
  | succ s ih =>
    rw [kmean,←Nat.add_assoc,surv]
    linarith only [ih (left x),ih (right x)]

/-- Reflection after any fixed prefix upgrades the coefficient from the
starting height to the full expected excursion potential. -/
theorem lower (x : State) (r : ℝ) (hr : r < c₀ * U x) :
    ∀ᶠ t : ℕ in atTop, r < Real.sqrt t * surv t x := by
  obtain ⟨s,hs⟩ := (((height_limit x).const_mul c₀).eventually (lt_mem_nhds hr)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((reflected s x).eventually (lt_mem_nhds hs))
  filter_upwards [eventually_ge_atTop (N+s)] with t ht
  obtain ⟨n,rfl⟩ : ∃ n, t = n+s := ⟨t-s,by omega⟩
  exact ((show r < _ from hN n (by omega)).trans_le (reflected_le n s x)).trans_le
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_add_right n s)))
     (surv_probability _ _).1)

private theorem live_upper (t s : ℕ) (ht : 1 ≤ t) (x : State) :
    Real.sqrt t * surv (t+s) x ≤
      scale * (surv s x + height s x + kmean energy s x) := by
  induction s generalizing x with
  | zero =>
    by_cases hx : x=(0,0)
    · subst x
      have z : surv t (0,0) = 0 := by
        clear ht
        induction t with
        | zero => simp [surv]
        | succ n ih =>
          rw [surv,show left (0,0) = (0,0) by decide,show right (0,0) = (0,0) by decide,ih]
          ring
      simp [z,surv,height,kmean,H,level,energy]
    rw [Nat.add_zero,show surv 0 x = 1 by rw [surv,ite_eq_right hx],mul_comm]
    exact basic_bound x t ht
  | succ s ih =>
    rw [←Nat.add_assoc,surv,surv,height_succ,kmean]
    linarith only [ih (left x),ih (right x)]

set_option maxRecDepth 4000 in
/-- The same U controls the upper coefficient. No mixing assumption. -/
theorem upper (x : State) (r : ℝ) (hr : scale * U x < r) :
    ∀ᶠ t : ℕ in atTop, Real.sqrt t * surv t x < r := by
  have l := (((survival_vanishes x).add (height_limit x)).add (energy_vanishes x)).const_mul scale
  rw [zero_add, add_zero] at l
  have hh := (l.eventually (gt_mem_nhds hr)).exists
  let s := hh.choose
  have hs := hh.choose_spec
  let b := scale * (surv s x + height s x + kmean energy s x)
  have gap : 0 < r-b := sub_pos.mpr hs
  have a := (survival_vanishes x).const_mul (Real.sqrt s)
  rw [mul_zero] at a
  filter_upwards [eventually_ge_atTop (s+1),a.eventually (gt_mem_nhds gap)] with t ht h
  obtain ⟨n,rfl⟩ : ∃ n, t = n+s := ⟨t-s,by omega⟩
  have root : Real.sqrt ((n+s:ℕ):ℝ) ≤ Real.sqrt n + Real.sqrt s := by
    rw [Nat.cast_add]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * Real.sqrt n * Real.sqrt s by positivity]
  change Real.sqrt s * surv (n+s) x < r - b at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right root (surv_probability (n+s) x).1)
  have l' : Real.sqrt n * surv (n+s) x ≤ b := live_upper n s (by omega) x
  linarith only [h,l']

set_option maxRecDepth 4000 in
theorem U_bits (x : State) (b : ℕ) (hb : energy x ≤ (2:ℝ)^b) :
    c₀ * U x ≤ 72 * scale * (1 + level x + Real.sqrt b) := by
  by_contra! h
  have e := ((eventually_ge_atTop 1).and (lower x _ h)).exists
  let t := e.choose
  have ht := e.choose_spec.1
  have hg := e.choose_spec.2
  rw [mul_comm (Real.sqrt _)] at hg
  exact (not_lt_of_ge (uniform_tail x t b ht hb)) hg

theorem lag_lower (b : ℕ) :
    (2:ℝ)^b * Real.sqrt b / 4 ≤ ∑ D ∈ range (2^b), u (D:ℤ) :=
  (dyadic_lag_lower b).trans (sum_le_sum (fun D _ => height_le b (0,(D:ℤ))))

theorem lag_upper (b : ℕ) :
    c₀ * ∑ D ∈ range (2^b), u (D:ℤ) ≤
      2^b * (72 * scale * (1 + Real.sqrt b)) := by
  rw [mul_sum]
  have h (D : ℕ) (hd : D ∈ range (2^b)) :
      c₀ * u (D:ℤ) ≤ 72 * scale * (1 + Real.sqrt b) := by
    have ge : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
    have le : (D:ℝ) ≤ 2^b := by exact_mod_cast (mem_range.mp hd).le
    have he : energy (0,(D:ℤ)) ≤ (2:ℝ)^b := by
      simp only [energy,level,Int.natAbs_zero,Int.natAbs_natCast,pow_zero,div_one]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,le.trans (by nlinarith only [ge])⟩
    simpa [level,u] using U_bits _ b he
  simpa using (sum_le_sum h)

end
end CollatzConjecture.PairClockTail.Frozen

/-!
# A finite-clock variance bound from the harmonic potential

The signed grade has a symmetric increment of size zero or one at each
clock. Its centered fourth moment is therefore bounded by that of the
simple symmetric walk. A quartic inequality converts this comparison to
a variance bound in terms of the limiting expected absolute grade.
-/

namespace CollatzConjecture.PairClockTail.Frozen
noncomputable section

/-- The comparison with a symmetric walk holds for every real center.
The larger increment gives the full walk's expression at the next clock. -/
theorem fourth_comparison (t : ℕ) (x : State) (r : ℝ) :
    kmean (fun y => (kGrade y - r)^4) t x ≤
      (kGrade x-r)^4 + 6*t*(kGrade x-r)^2 + 3*(t:ℝ)^2 - 2*t := by
  induction t generalizing x with
  | zero => simp [kmean]
  | succ t ih =>
    rw [kmean, Nat.cast_succ]
    have hl := ih (left x)
    have hr := ih (right x)
    rw [(kGrade_step x).1] at hl
    rw [(kGrade_step x).2] at hr
    by_cases h : Even x.2
    · simp only [kMove,h,ite_true,add_zero,sub_zero] at hl hr
      linarith only [hl, hr, sq_nonneg (kGrade x-r), Nat.cast_nonneg (α := ℝ) t]
    · simp only [kMove,h,ite_false] at hl hr
      linarith only [hl, hr]

theorem fourth_centered (t : ℕ) (x : State) :
    kmean (fun y => (kGrade y - kGrade x)^4) t x ≤ 3*(t:ℝ)^2 - 2*t := by
  simpa using fourth_comparison t x (kGrade x)

/-- The pointwise slack equals |z| (|z| - s)² (|z| + 2s). -/
theorem moment_envelope (s : ℝ) (hs : 0 ≤ s) (z : ℝ) :
    3*s^2*z^2 ≤ 2*s^3*|z| + z^4 := by
  have h : 0 ≤ |z| * (|z|-s)^2 * (|z|+2*s) := by positivity
  have h4 : |z|^4 = z^4 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, sq_abs, pow_mul]
  rw [← sq_abs z, ← h4]
  linarith only [h]

theorem moment_mean (t : ℕ) (x : State) (r s : ℝ) (hs : 0 ≤ s) :
    3*s^2*kmean (fun y => (kGrade y-r)^2) t x ≤
      2*s^3*(height t x + |r|) + kmean (fun y => (kGrade y-r)^4) t x := by
  induction t generalizing x with
  | zero =>
    have h : |kGrade x-r| ≤ H x + |r| := by
      simpa [H,level,kGrade,sub_eq_add_neg] using abs_add_le (kGrade x) (-r)
    simp only [height,kmean]
    exact (moment_envelope s hs _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _)
  | succ t ih =>
    rw [kmean,height_succ,kmean]
    linarith only [ih (left x), ih (right x)]

/-- A uniform variance test retaining the starting height and the
linear correction in the fourth moment. -/
theorem variance_early (t : ℕ) (x : State) (s : ℝ) (hs : 0 ≤ s) :
    3*s^2*kVar t x ≤ 2*s^3*(height t x + H x) + (3*(t:ℝ)^2 - 2*t) := by
  have h := moment_mean t x (kGrade x) s hs
  rw [kVar_centered,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,
    show |kGrade x| = H x by simp [kGrade,H,level]] at h
  exact h.trans (add_le_add le_rfl (fourth_centered t x))

theorem variance_prefix (t : ℕ) (x : State) (s : ℝ) (hs : 0 ≤ s) :
    3*s^2*kVar t x ≤ 4*s^3*height t x + 3*(t:ℝ)^2 := by
  have hh := mul_le_mul_of_nonneg_left (show H x ≤ height t x from height_mono x (Nat.zero_le t)) (show 0 ≤ 2*s^3 by positivity)
  linarith only [variance_early t x s hs, hh, Nat.cast_nonneg (α := ℝ) t]

theorem variance_height (t : ℕ) (x : State) (s : ℝ) (hs : 0 ≤ s) :
    3*s^2*kVar t x ≤ 2*s^3*(U x + H x) + (3*(t:ℝ)^2 - 2*t) := by
  have h := moment_mean t x (kGrade x) s hs
  rw [kVar_centered,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,
    show |kGrade x| = H x by simp [kGrade,H,level]] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add_left (height_le t x) _) (by positivity)) (fourth_centered t x))

theorem variance_potential (t : ℕ) (x : State) (s : ℝ) (hs : 0 ≤ s) :
    3*s^2*kVar t x ≤ 4*s^3*U x + 3*(t:ℝ)^2 := by
  have hh := mul_le_mul_of_nonneg_left (U_bounds x).1 (show 0 ≤ 2*s^3 by positivity)
  linarith only [variance_height t x s hs, hh, Nat.cast_nonneg (α := ℝ) t]

theorem variance_zero (t : ℕ) (D : ℤ) (s : ℝ) (hs : 0 ≤ s) :
    3*s^2*kVar t (0,D) ≤ 2*s^3*u D + 3*(t:ℝ)^2 := by
  have h := variance_height t (0,D) s hs
  rw [show H (0,D) = 0 by simp [H,level],add_zero] at h
  unfold u
  linarith only [h, Nat.cast_nonneg (α := ℝ) t]


end
end CollatzConjecture.PairClockTail.Frozen

namespace CollatzConjecture.PairClockTail.Frozen
open Finset
noncomputable section
open scoped Classical

theorem least (V : State → ℝ) (h : ∀ x, H x ≤ V x)
    (harm : ∀ x, (V (left x) + V (right x))/2 ≤ V x) (x : State) :
    U x ≤ V x := by
  apply le_of_tendsto (height_limit x)
  apply Filter.Eventually.of_forall
  intro t
  induction t generalizing x with
  | zero => exact h x
  | succ t ih =>
    rw [height_succ]
    exact (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)).trans (harm x)

private theorem u_lower (k : ℕ) (D : ℤ) (hd : ¬ (2:ℤ)^k ∣ D) : 1 ≤ u D := by
  induction k generalizing D with
  | zero => simp at hd
  | succ k ih =>
    by_cases h : Even D
    · obtain ⟨y,rfl⟩ := h
      have hn : ¬ (2:ℤ)^k ∣ y := by
        intro t
        apply hd
        rw [pow_succ,←two_mul,mul_comm 2 y]; exact mul_dvd_mul t dvd_rfl
      have hm : ¬ (2:ℤ)^k ∣ 3*y := by
        intro a
        have eq : (2:ℤ)^k = ((2^k:ℕ):ℤ) := by push_cast; rfl
        rw [eq, Int.natCast_dvd] at a
        simp only [Int.natAbs_mul] at a
        have b : Nat.Coprime (2^k) (3:Int).natAbs :=
          (show Nat.Coprime 2 (3:Int).natAbs by decide).pow_left k
        apply hn
        rw [eq,Int.natCast_dvd]
        exact b.dvd_of_dvd_mul_left a
      rw [u_even (y+y) ⟨y,rfl⟩,show (y+y)/2=y by omega,
        show 3*(y+y)/2=3*y by omega]
      linarith only [ih y hn,ih _ hm]
    have a := height_le 1 (0,D)
    rw [height_gain] at a
    have h₀ : height 0 (0,D)=0 := by simp [height,kmean,H,level]
    rw [h₀,zero_add,kmean,show jump (0,D)=1 by simp [jump,h,level]] at a
    exact a

theorem positive (x : State) (hx : x ≠ (0,0)) : 1 ≤ U x := by
  by_cases h : level x = 0
  · rcases x with ⟨e,D⟩
    simp [level] at h
    subst e
    simp only [ne_eq,Prod.mk.injEq,true_and] at hx
    apply u_lower (D.natAbs+1)
    intro h
    have a := Int.natAbs_le_of_dvd_ne_zero h hx
    rw [Int.natAbs_pow] at a
    exact (Nat.lt_two_pow_self (n:=D.natAbs+1)).not_ge (by simpa using a.trans (Nat.le_succ _))
  refine le_trans ?_ (U_bounds x).1
  change (1:ℝ) ≤ (level x : ℝ)
  exact_mod_cast (show 1 ≤ level x by omega)

/-- The small expected absolute grade offsets in a full odd affine block. -/
def low (t : ℕ) (e a b : ℤ) (R : ℝ) :=
  (range (2^t)).filter fun i => height t (e,b+a*(i:ℕ)) ≤ R

theorem count_bound (t : ℕ) (e a b : ℤ) (ha : Odd a) (R s z : ℝ)
    (hs : 0 < s) (hz : 0 < z) (hu : z ≤ 1) :
    ((low t e a b R).card : ℝ) *
      Real.exp ((4*s*R/3 + (t:ℝ)^2/s^2) * Real.log z) ≤ (1+z)^t := by
  let c := Real.exp ((4*s*R/3 + (t:ℝ)^2/s^2) * Real.log z)
  have h (i : ℕ) (hi : i ∈ low t e a b R) : c ≤ moveGen z t (e,b+a*i) := by
    let x : State := (e,b+a*i)
    have le : height t x ≤ R := (mem_filter.mp hi).2
    have v : kVar t x ≤ 4*s*R/3 + (t:ℝ)^2/s^2 := by
      field_simp
      linarith only [variance_prefix t x s hs.le,
        mul_le_mul_of_nonneg_left le (show 0 ≤ 4*s^3 by positivity)]
    exact (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right v (Real.log_nonpos hz.le hu))).trans
        (moveGen_jensen z hz t x)
  have m := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at m
  rw [← dyadic_moveGen z t e a b ha]
  exact m.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun i _ _ => moveGen_nonneg z hz.le t (e,b+a*i))

/-- For every positive exponential rate, there is a uniform amplitude cutoff
below which all low offsets together fit that rate. The initial grade, odd
stride and translation may vary with the clock. -/
theorem subexponential (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℕ), 1 ≤ t → ∀ e a b : ℤ, Odd a →
      ((low t e a b (δ * Real.sqrt t)).card : ℝ) ≤ Real.exp (ε*t) := by
  let z := min 1 (ε/2)
  have hz : 0 < z := lt_min (by norm_num) (by positivity)
  have hu : z ≤ 1 := min_le_left _ _
  have he : 1 + z ≤ Real.exp (ε/2) := by
    have h : z ≤ ε/2 := min_le_right _ _
    linarith only [h,Real.add_one_le_exp (ε/2)]
  have hlog := Real.log_nonpos hz.le hu
  let w := 1 + 4 * (-Real.log z)/ε
  have hw : 1 ≤ w := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hlog)) hε.le)
  have wp : 0 < w := by linarith
  have hw' : -(2/w^2)*Real.log z ≤ ε/2 := by
    have eq : (w-1)*ε = 4*(-Real.log z) := by
      unfold w
      rw [add_sub_cancel_left,div_mul_cancel₀ _ hε.ne']
    field_simp
    nlinarith only [eq, mul_nonneg (show 0 ≤ w^2-(w-1) by nlinarith [sq_nonneg (w-1)]) hε.le]
  refine ⟨1/(2*w^3),by positivity,?_⟩
  intro t ht e a b ha
  let r := Real.sqrt t
  have hr : 0 < r := by unfold r; positivity
  have rt : r^2 = (t:ℝ) := Real.sq_sqrt (by positivity)
  let R := 1/(2*w^3) * r
  let s := w*r
  have hs : 0 < s := by unfold s; positivity
  let A := 4*s*R/3 + (t:ℝ)^2/s^2
  have hA : A ≤ 2/w^2 * t := by
    unfold A s R
    rw [←rt]
    field_simp
    nlinarith [sq_nonneg r]
  have hB : ε/2*t ≤ ε*t + A * Real.log z := by
    linarith only [mul_le_mul_of_nonpos_right hA hlog,
      mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (A * Real.log z))
  refine (count_bound t e a b ha R s z hs hz hu).trans ?_
  rw [←Real.exp_add]
  apply (pow_le_pow_left₀ (by positivity) he t).trans
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  linarith only [hB]

end
end CollatzConjecture.PairClockTail.Frozen

open CollatzConjecture.PairClockTail
#print axioms physical_octave_sharp
#print axioms Radial.walk_limit
#print axioms holding_limit
#print axioms Frozen.height_limit
#print axioms Frozen.harmonic
#print axioms Frozen.excursions
#print axioms Frozen.landing_limit
#print axioms Frozen.u_even
#print axioms Frozen.u_odd
#print axioms Frozen.least
#print axioms Frozen.positive
#print axioms Frozen.lower
#print axioms Frozen.upper
#print axioms Frozen.U_bits
#print axioms Frozen.lag_lower
#print axioms Frozen.lag_upper
#print axioms dyadic_moveGen
#print axioms Frozen.count_bound
#print axioms Frozen.subexponential
