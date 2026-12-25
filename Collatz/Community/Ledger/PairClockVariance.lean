import Collatz.Community.Ledger.PairClockTail
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Signed grade in the absorbing affine kernel and the cost of large drift

Part lean-10f0a378c0cb, checking n-11bdba5d5e. The proposed variance
asymptotic t/2 is false for the unconditional physical law. We give instead
a two-sided square root estimate, conditional mean preservation from every
state, and a pointwise obstruction to interpreting oscillation as universal.
The normalized offset is uniformly tight with an exponential no-return
bound. The donor estimates concern the uniform tested key or an explicit
first moment hypothesis. They give no equidistribution for selected survivors.
-/

namespace CollatzConjecture.PairClockTail
noncomputable section

def kmean (f : State → ℝ) : ℕ → State → ℝ
  | 0,x => f x
  | t+1,x => (kmean f t (left x) + kmean f t (right x))/2

/-- Normalized distance in the affine pair. -/
def kV (x : State) : ℝ := (x.2.natAbs : ℝ) / 3 ^ level x

theorem kV_eq (x : State) : kV x = energy x ^ 2 := by
  unfold kV energy
  exact (Real.sq_sqrt (by positivity)).symm

def kOutside (R : ℝ) (x : State) : ℝ := if R^2 < kV x then 1 else 0

/-- Probability of staying outside V ≤ R² at all clocks from 0 through t. -/
def kAvoid (R : ℝ) : ℕ → State → ℝ
  | 0,x => kOutside R x
  | t+1,x => if R^2 < kV x then (kAvoid R t (left x) + kAvoid R t (right x))/2 else 0

private theorem propagate {f : State → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (cap : ∀ x, f x ≤ q * energy x) (m : ℕ) (x : State) :
    kmean f m x ≤ q * (100/3 + (97/100:ℝ)^m * (energy x - 100/3)) := by
  induction m generalizing x with
  | zero => simpa [kmean] using cap x
  | succ m ih =>
    rw [kmean, pow_succ]
    have step := mul_le_mul_of_nonneg_left (energy_drift x)
      (show 0 ≤ q * (97/100:ℝ)^m by positivity)
    linarith only [ih (left x), ih (right x), step]

theorem kmean_energy (m : ℕ) (x : State) :
    kmean energy m x ≤ 100/3 + (97/100:ℝ)^m * (energy x - 100/3) := by
  simpa only [one_mul] using propagate (f := energy) (q := 1) zero_le_one
    (fun x => by rw [one_mul]) m x

private theorem outside_radius {R : ℝ} {x : State} (h : R^2 < kV x) : R ≤ energy x := by
  rw [kV_eq] at h
  exact le_of_sq_le_sq h.le (Real.sqrt_nonneg _)

theorem kAvoid_start (R : ℝ) (hR : 0 < R) (t : ℕ) (x : State) :
    kAvoid R t x ≤ ((97/100 + 1/R)^t / R) * energy x := by
  induction t generalizing x with
  | zero =>
    rw [kAvoid, kOutside, pow_zero]
    split
    · next h =>
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hR, one_mul]
        exact outside_radius h
    · have he : 0 ≤ energy x := Real.sqrt_nonneg _
      positivity
  | succ t ih =>
    rw [kAvoid]
    split
    · next h =>
        have small : 1 ≤ energy x / R := by
          rw [le_div_iff₀ hR, one_mul]
          exact outside_radius h
        have contract : (energy (left x) + energy (right x))/2 ≤
            (97/100 + 1/R) * energy x := by
          rw [add_mul, div_mul_eq_mul_div (1:ℝ) R, one_mul]
          linarith only [energy_drift x, small]
        have pay := mul_le_mul_of_nonneg_left contract
          (show 0 ≤ (97/100 + 1/R)^t / R by positivity)
        rw [pow_succ]
        have hl := ih (left x)
        have hr := ih (right x)
        simp only [div_eq_mul_inv] at pay hl hr ⊢
        linarith only [pay, hl, hr]
    · have he : 0 ≤ energy x := Real.sqrt_nonneg _
      positivity

/-- Start the avoidance window at any deterministic clock m. -/
theorem kAvoid_window (R : ℝ) (hR : 0 < R) (t m : ℕ) (x : State) :
    kmean (kAvoid R t) m x ≤ ((97/100 + 1/R)^t / R) *
      (100/3 + (97/100:ℝ)^m * (energy x - 100/3)) :=
  propagate (by positivity) (kAvoid_start R hR t) m x

theorem kAvoid_100 (t m : ℕ) (x : State) :
    kmean (kAvoid 100 t) m x ≤ ((49/50:ℝ)^t / 100) *
      (100/3 + (97/100:ℝ)^m * (energy x - 100/3)) := by
  rw [show (49/50:ℝ) = 97/100 + 1/100 by norm_num]
  exact kAvoid_window 100 (by norm_num) t m x

theorem kOutside_bound (R : ℝ) (hR : 0 < R) (m : ℕ) (x : State) :
    kmean (kOutside R) m x ≤ (100/3 + (97/100:ℝ)^m * (energy x - 100/3)) / R := by
  have h := kAvoid_window R hR 0 m x
  rw [pow_zero, div_mul_eq_mul_div, one_mul] at h
  exact h

theorem kOutside_uniform (R : ℝ) (hR : 0 < R) (m : ℕ) (x : State) :
    kmean (kOutside R) m x ≤ (100/3 + energy x) / R := by
  apply (kOutside_bound R hR m x).trans
  apply div_le_div_of_nonneg_right _ hR.le
  have he : 0 ≤ energy x := Real.sqrt_nonneg _
  have hp : (97/100:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : 0 ≤ (97/100:ℝ)^m := by positivity
  linarith only [hn, mul_le_of_le_one_left he hp]

theorem kTight (x : State) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ m : ℕ, kmean (kOutside R) m x ≤ ε := by
  have he : 0 ≤ energy x := Real.sqrt_nonneg _
  have hr : 0 < (100/3 + energy x) / ε := by positivity
  refine ⟨_, hr, fun m => (kOutside_uniform _ hr m x).trans ?_⟩
  rw [div_le_iff₀ hr, mul_div_cancel₀ _ hε.ne']

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section

def kGrade (x : State) : ℝ := x.1
def kMove (x : State) : ℝ := if Even x.2 then 0 else 1
def kVar (t : ℕ) (x : State) : ℝ := kmean (fun y => kGrade y ^ 2) t x - kGrade x ^ 2

theorem kGrade_step (x : State) :
    kGrade (left x) = kGrade x + kMove x ∧
    kGrade (right x) = kGrade x - kMove x := by
  rcases x with ⟨e,D⟩
  by_cases h : Even D
  · cases e <;> simp [kGrade,kMove,left,right,AffinePairAbsorptionKernel.step,h]
  rcases e with (_|k)|(_|k) <;>
    simp [kGrade,kMove,left,right,AffinePairAbsorptionKernel.step,h,Int.negSucc_eq] <;>
    ring

/-- At any reached state the expected signed grade at any later clock is
the current signed grade. The drift vanishes even before averaging the offset. -/
theorem kGrade_martingale (t : ℕ) (x : State) : kmean kGrade t x = kGrade x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [kmean,ih,ih,(kGrade_step x).1,(kGrade_step x).2]
    ring

theorem kVar_centered (t : ℕ) (x : State) (r : ℝ) :
    kmean (fun y => (kGrade y-r)^2) t x = kVar t x + (kGrade x-r)^2 := by
  unfold kVar
  induction t generalizing x with
  | zero => simp [kmean]
  | succ t ih =>
    rw [kmean,kmean,ih,ih,(kGrade_step x).1,(kGrade_step x).2]
    ring

theorem kVar_zero (x : State) : kVar 0 x = 0 := by simp [kVar,kmean]

theorem kVar_next (t : ℕ) (x : State) :
    kVar (t+1) x = (kVar t (left x) + kVar t (right x))/2 + kMove x := by
  have h : kMove x^2 = kMove x := by unfold kMove; split <;> norm_num
  unfold kVar
  rw [kmean,(kGrade_step x).1,(kGrade_step x).2]
  linarith only [h]

theorem kVar_nonneg (t : ℕ) (x : State) : 0 ≤ kVar t x := by
  induction t generalizing x with
  | zero => rw [kVar_zero]
  | succ t ih =>
    have h : 0 ≤ kMove x := by unfold kMove; split <;> norm_num
    rw [kVar_next]
    linarith only [ih (left x), ih (right x), h]

/-- Predictable quadratic variation counts exactly the offset-odd clocks. -/
theorem kVar_increment (t : ℕ) (x : State) :
    kVar (t+1) x = kVar t x + kmean kMove t x := by
  induction t generalizing x with
  | zero => simp [kVar_next,kVar_zero,kmean]
  | succ t ih =>
    rw [kVar_next, kVar_next t x, ih, ih, kmean]
    ring

theorem kMove_cap (t : ℕ) (x : State) : kmean kMove t x ≤ surv t x := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = (0,0)
    · subst x; simp [surv,kmean,kMove]
    rw [kmean,surv,ite_eq_right h]
    unfold kMove; split <;> norm_num
  | succ t ih =>
    rw [kmean,surv]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem kVar_upper (x : State) (C : ℝ) (hc : 0 ≤ C)
    (cap : ∀ t : ℕ, 1 ≤ t → surv t x ≤ C / Real.sqrt t) (t : ℕ) :
    kVar t x ≤ 1 + 3*C*Real.sqrt t := by
  induction t with
  | zero => simp [kVar_zero]
  | succ t ih =>
    rw [kVar_increment]
    rcases t with _|t
    · rw [kVar_zero]
      have h := (kMove_cap 0 x).trans (surv_probability 0 x).2
      simpa using h.trans (show (1:ℝ) ≤ 1+3*C by linarith)
    let n := t+1
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hs : Real.sqrt (↑n + 1) ≤ 2 * Real.sqrt n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    have hid : (Real.sqrt (↑n + 1) - Real.sqrt n) *
        (Real.sqrt (↑n + 1) + Real.sqrt n) = 1 := by
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    have hdiff : 0 ≤ Real.sqrt (↑n + 1) - Real.sqrt n :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hcost : C / Real.sqrt n ≤ 3*C*(Real.sqrt (↑n + 1) - Real.sqrt n) := by
      rw [div_le_iff₀ hp]
      have aux := mul_le_mul_of_nonneg_left (show Real.sqrt (↑n + 1) +
        Real.sqrt n ≤ 3 * Real.sqrt n by linarith) hdiff
      rw [hid] at aux
      linarith only [mul_le_mul_of_nonneg_left aux hc]
    have h := (kMove_cap n x).trans ((cap n (by omega)).trans hcost)
    change kVar n x + kmean kMove n x ≤ 1 + 3*C*Real.sqrt ↑(n+1)
    rw [Nat.cast_succ]
    linarith only [h,ih]

/-- The absorbing process cannot have a positive linear variance rate. -/
theorem kVar_sublinear (x : State) (hx : x ≠ (0,0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → kVar t x < ε * t := by
  obtain ⟨_,C,h,hc,ht⟩ := sharp x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (((2 + 3*C)/ε)^2)
  refine ⟨n+1, fun t hnt => ?_⟩
  have hn' : (n:ℝ) < t := by exact_mod_cast (show n < t by omega)
  have h1 : 1 ≤ Real.sqrt t := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ t by omega)
  have h2 : (2 + 3*C)/ε < Real.sqrt t := by
    exact Real.lt_sqrt_of_sq_lt (hn.trans hn')
  rw [div_lt_iff₀ hε] at h2
  have h3 := mul_lt_mul_of_pos_right h2 (show 0 < Real.sqrt t by linarith)
  have u := kVar_upper x C (by linarith) (fun i hi => (ht i hi).2) t
  linarith only [h3,h1,u,congrArg (fun z => ε*z) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) t))]


/-- A signed first moment on vanishing support forces a large second moment.
This is the square inequality with the constant term charged only on live states. -/
theorem kVar_test (t : ℕ) (x : State) (r : ℝ) :
    2*r*kGrade x ≤ kVar t x + kGrade x^2 + r^2 * surv t x := by
  induction t generalizing x with
  | zero =>
    rw [kVar_zero,surv]
    split
    · next h => simp [h,kGrade]
    · nlinarith only [sq_nonneg (r-kGrade x)]
  | succ t ih =>
    have h := add_le_add (ih (left x)) (ih (right x))
    rw [(kGrade_step x).1,(kGrade_step x).2] at h
    have m : kMove x ^ 2 = kMove x := by unfold kMove; split <;> norm_num
    rw [kVar_next,surv]
    linarith only [m,h]

private theorem kLower_grade (x : State) (hx : x.1 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → c * Real.sqrt t ≤ kVar t x := by
  have hne : x ≠ (0,0) := fun h => hx (by rw [h])
  obtain ⟨_,C,h,hc,ht⟩ := sharp x hne
  have cp := h.trans_le hc
  have hg : kGrade x ≠ 0 := by simpa [kGrade]
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*C)^2)
  refine ⟨kGrade x ^ 2/(2*C),by positivity,n+1,fun t hnt => ?_⟩
  have hn' : (n:ℝ) < t := by exact_mod_cast (show n < t by omega)
  have hs : 2*C < Real.sqrt t := Real.lt_sqrt_of_sq_lt (hn.trans hn')
  have hs' : 0 < Real.sqrt t := by linarith
  have tail := (le_div_iff₀ hs').mp (ht t (by omega)).2
  have b := kVar_test t x (kGrade x * Real.sqrt t / C)
  field_simp at b ⊢
  have h1 := mul_le_mul_of_nonneg_right tail
    (show 0 ≤ kGrade x ^ 2 * Real.sqrt t by positivity)
  have h2 := mul_le_mul_of_nonneg_right hs.le
    (show 0 ≤ kGrade x ^ 2 * C by positivity)
  apply le_of_mul_le_mul_left _ cp
  linarith only [h1,h2,b]

private theorem kLower_from_left (x : State) (c : ℝ) (hc : 0 < c)
    (N : ℕ) (h : ∀ t : ℕ, N ≤ t → c * Real.sqrt t ≤ kVar t (left x)) :
    ∃ a : ℝ, 0 < a ∧ ∃ n : ℕ, ∀ t : ℕ, n ≤ t → a * Real.sqrt t ≤ kVar t x := by
  refine ⟨c/4,by positivity,N+2,fun t ht => ?_⟩
  cases t with
  | zero => omega
  | succ t =>
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have b : Real.sqrt ↑(t+1) ≤ 2 * Real.sqrt t := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),Nat.cast_succ]
      linarith
    have hm : 0 ≤ kMove x := by unfold kMove; split <;> norm_num
    rw [kVar_next]
    linarith only [mul_le_mul_of_nonneg_left b hc.le, kVar_nonneg t (right x), hm,
      h t (by omega)]

theorem kVar_lower (x : State) (hx : x ≠ (0,0)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → c * Real.sqrt t ≤ kVar t x := by
  induction n : x.2.natAbs using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    subst n
    by_cases he : x.1 = 0
    · rcases x with ⟨e,D⟩
      change e = 0 at he
      subst e
      by_cases h : Even D
      · have hz : D ≠ 0 := fun h' => hx (by rw [h'])
        have h' : left (0,D) ≠ (0,0) := by
          have hh := Int.even_iff.mp h
          simp [left,AffinePairAbsorptionKernel.step,h]
          omega
        have smaller : (left (0,D)).2.natAbs < ((0,D) : State).2.natAbs := by
          have hh := Int.even_iff.mp h
          simp [left,AffinePairAbsorptionKernel.step,h]
          omega
        obtain ⟨c,hc,n,b⟩ := ih _ smaller _ h' rfl
        exact kLower_from_left _ c hc n b
      · have h' : (left (0,D)).1 ≠ 0 := by simp [left,AffinePairAbsorptionKernel.step,h]
        obtain ⟨c,hc,n,b⟩ := kLower_grade _ h'
        exact kLower_from_left _ c hc n b
    exact kLower_grade x he

end
end CollatzConjecture.PairClockTail

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset AffinePairAbsorptionKernel

def pay (f : State → ℝ) (t : ℕ) (x : State) (z : ℤ) : ℝ :=
  f (run x.1 x.2 z t)
private theorem split_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (N*2), f j) =
      (∑ j ∈ range N, f (2*j)) + ∑ j ∈ range N, f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N prev =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, prev, sum_range_succ, sum_range_succ,
      Nat.mul_comm N 2]
    ring

private theorem step_parity (x : State) {b c : ℤ} (h : Even b ↔ Even c) :
    step x.1 x.2 b = step x.1 x.2 c := by
  simp only [step,h]

private def nextSlope (a b : ℤ) : ℤ := if Even b then a else 3*a

private theorem unfold_row (f : State → ℝ) (t : ℕ) (x : State) (a b j : ℤ) :
    pay f (t+1) x (2*(a*j)+b) =
      pay f t (step x.1 x.2 b) (nextSlope a b*j+T b) := by
  have h : Even (2*(a*j)+b) ↔ Even b := by rw [Int.even_add]; simp
  have eq : T (2*(a*j)+b) = nextSlope a b*j+T b := by
    simp only [T,nextSlope,h]
    split
    · omega
    · rw [show 3*(2*(a*j)+b)+1 = 2*(3*a*j)+(3*b+1) by ring]
      omega
  simp only [pay,run,step_parity x h,eq]

private theorem steps (x : State) {a : ℤ} (ha : Odd a) (b : ℤ) :
    (step x.1 x.2 b, step x.1 x.2 (a+b)) = (left x,right x) ∨
    (step x.1 x.2 b, step x.1 x.2 (a+b)) = (right x,left x) := by
  have odd := Int.odd_iff.mp ha
  by_cases ev : Even b
  · left
    exact Prod.ext (step_parity x (by simp [ev]))
      (step_parity x (by rw [Int.even_iff] at ev; simp only [Int.even_iff]; omega))
  · right
    exact Prod.ext (step_parity x (by simp [ev]))
      (step_parity x (by rw [Int.even_iff] at ev; simp only [Int.even_iff]; omega))

/-- Exact fair-bit count, including negative integer translations and
arbitrary odd strides. The two halves may enter the kernel in either order. -/
theorem kmean_count (f : State → ℝ) (t : ℕ) (x : State) (a b : ℤ) (ha : Odd a) :
    (∑ j ∈ range (2^t), pay f t x (a*j+b)) = 2^t * kmean f t x := by
  induction t generalizing x a b with
  | zero =>
    simp [pay,run,kmean]
  | succ t ih =>
    have half (c : ℤ) :
        (∑ j ∈ range (2^t), pay f (t+1) x (2*(a*j)+c)) =
          2^t * kmean f t (step x.1 x.2 c) := by
      simp only [unfold_row]
      apply ih
      unfold nextSlope
      split
      · exact ha
      · exact Odd.mul (by decide : Odd (3:ℤ)) ha
    have even (j : ℕ) : a*((2*j:ℕ):ℤ)+b = 2*(a*j)+b := by push_cast; ring
    have odd (j : ℕ) : a*((2*j+1:ℕ):ℤ)+b = 2*(a*j)+(a+b) := by push_cast; ring
    rw [pow_succ, split_sum]
    simp only [even,odd,half]
    rw [pow_succ,kmean]
    rcases steps x ha b with h | h <;>
      rw [show step x.1 x.2 b = _ from congrArg Prod.fst h,
        show step x.1 x.2 (a+b) = _ from congrArg Prod.snd h] <;>
      simp only <;> ring



/-- A positive pair with no synchronous absorption and no grade oscillation
to infinity. The arms run around the trivial cycle one clock apart. -/
theorem kGrade_phase_witness (t : ℕ) :
    AffinePairAbsorptionKernel.Inv 1 (-1) 1 2 ∧ run 1 (-1) 1 t ≠ (0,0) ∧
    0 ≤ (run 1 (-1) 1 t).1 ∧ (run 1 (-1) 1 t).1 ≤ 1 := by
  have a : step 1 (-1) 1 = (0,-1) := by decide
  have b : step 0 (-1) 2 = (1,-1) := by decide
  have c : T 1 = 2 := by decide
  have d : T 2 = 1 := by decide
  have h : (run 1 (-1) 1 t = (1,-1) ∨ run 1 (-1) 1 t = (0,-1)) ∧
      (run 0 (-1) 2 t = (1,-1) ∨ run 0 (-1) 2 t = (0,-1)) := by
    induction t with
    | zero => simp [run]
    | succ t ih => simpa only [run,a,b,c,d] using And.intro ih.2 ih.1
  refine ⟨by unfold AffinePairAbsorptionKernel.Inv; norm_num, ?_⟩
  rcases h.1 with e|e <;> rw [e] <;> norm_num

end
end CollatzConjecture.PairClockTail

/-!
# Binomial donor cost at positive drift

All logarithms are natural. At level t the index j counts odd steps.
The exact sum with a factor 3^(-j) is controlled by tilting the binomial
identity. The uniform-key corollary charges one extra factor of three for
a modulus 3^(j-1). No equidistribution of a surviving key is inferred.
-/

namespace CollatzConjecture.PairClockTail
noncomputable section
open Finset

/-- KL divergence of Bernoulli(p) from the fair law. -/
def donorKL (p : ℝ) : ℝ :=
  p * Real.log (2*p) + (1-p) * Real.log (2*(1-p))

/-- The exponential rate, parameterized by excess odd fraction over one half. -/
def donorRate (α : ℝ) : ℝ :=
  -(1/2+α) * Real.log (3*(1/2+α)) - (1/2-α) * Real.log (1/2-α)

def donorSlope (α : ℝ) : ℝ :=
  Real.log (3*(1/2+α)) - Real.log (1/2-α)

theorem donorRate_KL (α : ℝ) (ha : 0 ≤ α) (hb : α < 1/2) :
    donorRate α = Real.log 2 - (1/2+α)*Real.log 3 - donorKL (1/2+α) := by
  have hp : 0 < 1/2 + α := by linarith
  have hq : 0 < 1/2 - α := by linarith
  unfold donorRate donorKL
  rw [show 1-(1/2+α) = 1/2-α by ring,
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hp.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hq.ne']
  ring

theorem donorSlope_pos (α : ℝ) (ha : 0 ≤ α) (hb : α < 1/2) :
    0 < donorSlope α := by
  exact sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))

private lemma log_tangent (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b-a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  calc
    _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
    _ = _ := by field_simp

theorem donorRate_tangent (α β : ℝ) (ha : 0 ≤ α) (hb : α < 1/2)
    (hc : 0 ≤ β) (hd : β < 1/2) :
    donorRate β ≤ donorRate α - (β-α)*donorSlope α := by
  have hp : 0 < 1/2 + α := by linarith
  have hq : 0 < 1/2 + β := by linarith
  have h₁ := log_tangent _ _ hq hp
  have h₂ := log_tangent (1/2-β) (1/2-α) (by linarith) (by linarith)
  unfold donorRate donorSlope
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hp.ne',
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hq.ne']
  linarith only [h₁, h₂]

theorem donorRate_strictAnti : StrictAntiOn donorRate (Set.Ico 0 (1/2)) := by
  intro α hα β hβ h
  exact (donorRate_tangent α β hα.1 hα.2 hβ.1 hβ.2).trans_lt
    (sub_lt_self _ (mul_pos (sub_pos.mpr h) (donorSlope_pos _ hα.1 hα.2)))

/- Integer comparisons after clearing the exponents in the logarithms. -/
set_option maxRecDepth 12000 in
private lemma donorRate_left : 0 < donorRate (81/133 - 1/2) := by
  have hr : (243:ℝ)^81 * 52^52 < 133^133 := by norm_num
  have h := Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold donorRate
  rw [show 1/2 + ((81:ℝ)/133 - 1/2) = 81/133 by norm_num,
      show 1/2 - ((81:ℝ)/133 - 1/2) = 52/133 by norm_num,
      show (3:ℝ)*(81/133) = 243/133 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  linarith only [h]

set_option maxRecDepth 12000 in
private lemma donorRate_right : donorRate (39/64 - 1/2) < 0 := by
  have hr : (64:ℝ)^64 < 117^39 * 25^25 := by norm_num
  have h := Real.log_lt_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold donorRate
  rw [show 1/2 + ((39:ℝ)/64 - 1/2) = 39/64 by norm_num,
      show 1/2 - ((39:ℝ)/64 - 1/2) = 25/64 by norm_num,
      show (3:ℝ)*(39/64) = 117/64 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  linarith only [h]

theorem donor_threshold_exists :
    ∃ α : ℝ, 109/1000 < α ∧ α < 219/2000 ∧ donorRate α = 0 := by
  have hcont : ContinuousOn donorRate (Set.Icc (81/133-1/2) (39/64-1/2)) := by
    have h₁ : ContinuousOn (fun α : ℝ => 1/2+α) (Set.Icc (81/133-1/2) (39/64-1/2)) :=
      continuousOn_const.add continuousOn_id
    have h₂ : ContinuousOn (fun α : ℝ => 1/2-α) (Set.Icc (81/133-1/2) (39/64-1/2)) :=
      continuousOn_const.sub continuousOn_id
    exact (h₁.neg.mul ((continuousOn_const.mul h₁).log
      (fun x hx => by dsimp; linarith [hx.1]))).sub
      (h₂.mul (h₂.log (fun x hx => by dsimp; linarith [hx.2])))
  obtain ⟨α,hα,he⟩ := intermediate_value_Icc' (by norm_num) hcont
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨donorRate_right.le, donorRate_left.le⟩)
  exact ⟨α, by linarith [hα.1], by linarith [hα.2], he⟩

/-- The sole nonnegative interior zero. -/
def donorThreshold : ℝ := Classical.choose donor_threshold_exists

theorem donorThreshold_spec :
    109/1000 < donorThreshold ∧ donorThreshold < 219/2000 ∧ donorRate donorThreshold = 0 :=
  Classical.choose_spec donor_threshold_exists

theorem donorThreshold_mem : donorThreshold ∈ Set.Ico (0:ℝ) (1/2) :=
  ⟨by linarith [donorThreshold_spec.1], by linarith [donorThreshold_spec.2.1]⟩

theorem donorRate_neg_iff (α : ℝ) (ha : 0 ≤ α) (hb : α < 1/2) :
    donorRate α < 0 ↔ donorThreshold < α := by
  rw [← donorThreshold_spec.2.2]
  have hα : α ∈ Set.Ico (0:ℝ) (1/2) := ⟨ha,hb⟩
  exact ⟨fun h => lt_of_not_ge fun h' =>
    h.not_ge (donorRate_strictAnti.antitoneOn hα donorThreshold_mem h'),
    donorRate_strictAnti donorThreshold_mem hα⟩

/-- Total binomial mass with the price 3^(-j) per potential donor. -/
def donorMass (t : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ j ∈ S, (t.choose j : ℝ) / 3^j

/-- Compare a single price with its share of the tilted binomial identity. -/
private lemma donor_tilt_term (t j : ℕ) (α δ : ℝ) (ha : 0 ≤ α) (hb : α < 1/2)
    (hj : j ≤ t) (hgap : (1/2+α+δ) * t ≤ j) :
    (t.choose j : ℝ) / 3^j ≤
      Real.exp ((t:ℝ) * (donorRate α - δ * donorSlope α)) *
      ((1/2+α)^j * (1/2-α)^(t-j) * (t.choose j : ℝ)) := by
  have hp : 0 < 1/2 + α := by linarith
  have hq : 0 < 1/2 - α := by linarith
  have hr : 0 < 3*(1/2+α) := by positivity
  have hlog : 0 ≤ Real.log
      (Real.exp ((t:ℝ) * (donorRate α - δ * donorSlope α)) *
        ((3*(1/2+α))^j * (1/2-α)^(t-j))) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_sub hj]
    have h := mul_nonneg (sub_nonneg.mpr hgap) (donorSlope_pos α ha hb).le
    unfold donorRate donorSlope at *
    linarith only [h]
  have hm := (Real.log_le_log_iff (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < Real.exp ((t:ℝ) * (donorRate α - δ * donorSlope α)) *
      ((3*(1/2+α))^j * (1/2-α)^(t-j)))).mp (by rwa [Real.log_one])
  rw [mul_pow] at hm
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 3^j)).mpr
  calc
    _ = (t.choose j : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (t.choose j))).trans_eq (by ring)

/-- Uniform tilt over an arbitrary set of allowed odd counts. No factor t+1
    is lost because all strata use the same tilted probability law. -/
theorem donorMass_tilt (t : ℕ) (S : Finset ℕ) (α δ : ℝ)
    (ha : 0 ≤ α) (hb : α < 1/2)
    (hS : ∀ j ∈ S, j ≤ t ∧ (1/2+α+δ)*t ≤ j) :
    donorMass t S ≤ Real.exp ((t:ℝ) * (donorRate α - δ*donorSlope α)) := by
  have hsub : S ⊆ range (t+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hS j hj).1)
  have hp : 0 < 1/2 + α := by linarith
  have hq : 0 < 1/2 - α := by linarith
  let f : ℕ → ℝ := fun j => (1/2+α)^j * (1/2-α)^(t-j) * (t.choose j : ℝ)
  have hsum : ∑ j ∈ S, f j ≤ 1 := by
    have hall : ∑ j ∈ range (t+1), f j = 1 := by
      unfold f
      rw [← add_pow, show 1/2 + α + (1/2-α) = 1 by ring, one_pow]
    exact (sum_le_sum_of_subset_of_nonneg hsub (f := f) (by intros; unfold f; positivity)).trans_eq hall
  apply le_trans _ (mul_le_of_le_one_right (Real.exp_pos _).le hsum)
  rw [mul_sum]
  exact sum_le_sum fun j hj => donor_tilt_term t j α δ ha hb (hS j hj).1 (hS j hj).2

/-- The sharp KL exponent evaluated at the actual drift lower bound. -/
theorem donor_entropy_bound (t : ℕ) (S : Finset ℕ) (α : ℝ)
    (ha : 0 ≤ α) (hb : α < 1/2)
    (hS : ∀ j ∈ S, j ≤ t ∧ (1/2+α)*t ≤ j) :
    donorMass t S ≤ Real.exp ((t:ℝ) *
      (Real.log 2 - (1/2+α)*Real.log 3 - donorKL (1/2+α))) := by
  rw [← donorRate_KL α ha hb]
  simpa only [zero_mul, sub_zero] using donorMass_tilt t S α 0 ha hb (by simpa using hS)

/-- If every allowed odd count exceeds the threshold by a fixed margin,
    the entire weighted count is exponentially small. -/
theorem donorMass_exponential (t : ℕ) (S : Finset ℕ) (δ : ℝ)
    (hS : ∀ j ∈ S, j ≤ t ∧ (1/2+donorThreshold+δ)*t ≤ j) :
    donorMass t S ≤ Real.exp (-(δ * donorSlope donorThreshold) * t) := by
  have h := donorMass_tilt t S donorThreshold δ donorThreshold_mem.1 donorThreshold_mem.2 hS
  rw [donorThreshold_spec.2.2, zero_sub, mul_comm (t:ℝ)] at h
  exact h

/-- Explicit transfer from a per-stratum first-moment hypothesis for matching
    one residue modulo 3^(j−1). The hypothesis is about an expectation, not
    a pointwise bound on the number of donors for a specified key. -/
theorem donor_expectation_bound (t : ℕ) (S : Finset ℕ) (δ : ℝ) (E : ℕ → ℝ)
    (hS : ∀ j ∈ S, j ≤ t ∧ (1/2+donorThreshold+δ)*t ≤ j)
    (hE : ∀ j ∈ S, E j ≤ (t.choose j : ℝ) / 3^(j-1)) :
    ∑ j ∈ S, E j ≤ 3 * Real.exp (-(δ * donorSlope donorThreshold) * t) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (donorMass_exponential t S δ hS)
      (by norm_num : (0:ℝ) ≤ 3))
  unfold donorMass
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  apply (hE j hj).trans
  cases j with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, div_one]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ]
    exact le_of_eq (by field_simp)

/-- A uniform positive drift margin gives one common geometric ratio,
    also when the allowed count sets change with t. -/
theorem donor_uniform_exponential (δ : ℝ) (hd : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (t : ℕ) (S : Finset ℕ) (E : ℕ → ℝ),
      (∀ j ∈ S, j ≤ t ∧ (1/2+donorThreshold+δ)*t ≤ j) →
      (∀ j ∈ S, E j ≤ (t.choose j : ℝ) / 3^(j-1)) →
      ∑ j ∈ S, E j ≤ 3 * ρ^t := by
  have hp := donorSlope_pos donorThreshold donorThreshold_mem.1 donorThreshold_mem.2
  refine ⟨Real.exp (-(δ * donorSlope donorThreshold)), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd hp)), ?_⟩
  intro t S E hs he
  rw [← Real.exp_nat_mul, mul_comm (t:ℝ)]
  exact donor_expectation_bound t S δ E hs he

/-- A parity word is the subset of odd positions. The mean over one uniformly
    chosen residue counts every donor word once, regardless of collisions. -/
def uniformDonorMean (j : ℕ) (words : Finset (Finset ℕ)) (key : Finset ℕ → ℕ) : ℝ :=
  let M := 3^(j-1)
  (↑(∑ r ∈ range M, (words.filter fun w => key w % M = r).card) : ℝ) / M

theorem uniformDonorMean_eq (j : ℕ) (words : Finset (Finset ℕ)) (key : Finset ℕ → ℕ) :
    uniformDonorMean j words key = (words.card : ℝ) / 3^(j-1) := by
  let M : ℕ := 3^(j-1)
  have hm : 0 < M := by unfold M; positivity
  have hf := sum_card_fiberwise_eq_card_filter words (range M) (fun w => key w % M)
  have hall : (words.filter fun w => key w % M ∈ range M) = words := by
    apply filter_true_of_mem
    exact fun w _ => mem_range.mpr (Nat.mod_lt _ hm)
  rw [hall] at hf
  change (↑(∑ r ∈ range M, (words.filter fun w => key w % M = r).card) : ℝ) / M = _
  rw [hf]
  simp [M]

/-- Arbitrary restrictions on donor words and arbitrary residue maps are allowed.
    The probability law in this theorem is the uniform law on the tested key. -/
theorem donor_uniform_key_bound (t : ℕ) (S : Finset ℕ) (δ : ℝ)
    (words : ℕ → Finset (Finset ℕ)) (key : ℕ → Finset ℕ → ℕ)
    (hS : ∀ j ∈ S, j ≤ t ∧ (1/2+donorThreshold+δ)*t ≤ j)
    (hw : ∀ j ∈ S, words j ⊆ powersetCard j (range t)) :
    ∑ j ∈ S, uniformDonorMean j (words j) (key j) ≤
      3 * Real.exp (-(δ * donorSlope donorThreshold) * t) := by
  apply donor_expectation_bound t S δ (fun j => uniformDonorMean j (words j) (key j)) hS
  intro j hj
  rw [uniformDonorMean_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have h := card_le_card (hw j hj)
  rwa [card_powersetCard, card_range] at h

end
end CollatzConjecture.PairClockTail
