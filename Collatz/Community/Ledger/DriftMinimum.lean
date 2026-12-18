import Collatz.Community.Ledger.MarkMass
import Mathlib

/-!
# Clearing the integral of a nonconstant Laurent monomial

The exponent may be negative. Positivity of both endpoints keeps the
entire interval away from zero, in either orientation.
-/

namespace CollatzConjecture.DriftMono

theorem scaled {a x y : ℝ} {m : ℤ} {N : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hne : m ≠ 0) (hb : m.natAbs ≤ N)
    (ix : ∃ z : ℤ, a*x^m = z) (iy : ∃ z : ℤ, a*y^m = z) :
    ∃ z : ℤ, (Nat.lcmUpto N:ℝ)*(∫ t in x..y, a*t^m/t) = z := by
  obtain ⟨u,hu⟩ := ix
  obtain ⟨v,hv⟩ := iy
  have div : m.natAbs ∣ Nat.lcmUpto N :=
    Finset.dvd_lcm (f := id) (s := Finset.Icc 1 N) (b := m.natAbs)
      (Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hne,hb⟩)
  obtain ⟨k,hk⟩ := Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr div)
  have scale : (Nat.lcmUpto N:ℝ) = (m:ℝ)*k := by exact_mod_cast hk
  have outside := Set.notMem_uIcc_of_lt hx hy
  have eq : (∫ t in x..y, a*t^m/t) = ∫ t in x..y, a*t^(m-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have nz : t ≠ 0 := fun h => outside (h ▸ ht)
    change a*t^m/t = a*t^(m-1)
    rw [zpow_sub₀ nz, zpow_one, mul_div_assoc]
  refine ⟨k*(v-u),?_⟩
  rw [eq, intervalIntegral.integral_const_mul,
    integral_zpow (Or.inr ⟨by omega,outside⟩), sub_add_cancel,
    Int.cast_sub, Int.cast_one, sub_add_cancel, scale, Int.cast_mul, Int.cast_sub, ← hv, ← hu]
  have pos : (m:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
  field_simp

#print axioms scaled
end CollatzConjecture.DriftMono

/-!
# From integral linear forms to a uniform power bound

Choose the least positive odd n with D ≤ 2.45^n. The two strict
geometric comparisons absorb fixed factors, including the loss of two
exponents from restricting n to be odd.
-/

namespace CollatzConjecture.DriftPowers
open Filter Real

private theorem log55 : 4.002 ≤ log 55 := by
  have h := log_le_log (by positivity) (show (3:ℝ)^51 ≤ 55^14 by norm_num)
  rw [log_pow,log_pow] at h
  norm_num at h
  linarith only [h,log_three_gt_d9]

theorem lcm_bound : ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto (4*n+1):ℝ) ≤ 55^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Nat.tendsto_log_lcmUpto_div_atTop.eventually_lt_const (by norm_num : (1:ℝ) < 1.0001))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1000] with n hn big
  have h := hN (4*n+1) (by omega)
  have pos : 0 < (Nat.lcmUpto (4*n+1):ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  apply (log_le_log_iff pos (by positivity)).mp
  rw [log_pow]
  have size : (1000:ℝ) ≤ n := by exact_mod_cast big
  have est := (div_lt_iff₀ (by positivity : (0:ℝ) < ((4*n+1:ℕ):ℝ))).mp h
  push_cast at est
  linarith only [est,size,mul_le_mul_of_nonneg_left log55 (Nat.cast_nonneg n)]

private theorem geometric {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (gap : x < y) :
    ∀ᶠ n : ℕ in atTop, a*x^n ≤ y^n := by
  have hy := hx.trans_lt gap
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).mpr gap)
  filter_upwards [tend.eventually_lt_const (by positivity : (0:ℝ) < 1/a)] with n hn
  rw [div_pow, div_lt_div_iff₀ (by positivity) ha, one_mul, mul_comm] at hn
  exact hn.le

theorem estimates : ∀ᶠ n : ℕ in atTop,
    (Nat.lcmUpto (4*n+1):ℝ) ≤ 55^n ∧
    (8:ℝ)*(2.45*55)^n ≤ 136^n ∧
    (4*(2.45^2)^15:ℝ)*(9000*55)^n ≤ (2.45^15)^n :=
  lcm_bound.and ((geometric (by norm_num) (by norm_num) (by norm_num)).and
    (geometric (by norm_num) (by norm_num) (by norm_num)))

theorem odd_scale (N : ℕ) : ∀ᶠ D : ℕ in atTop, ∃ n : ℕ, N ≤ n ∧ Odd n ∧
    (D:ℝ) ≤ 2.45^n ∧ 2.45^n ≤ (D:ℝ)*2.45^2 ∧
      ∀ j < n, Odd j → (2.45:ℝ)^j < D := by
  have one : (1:ℝ) < 2.45 := by norm_num
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((2.45:ℝ)^(N+2)))] with D big
  have ex : ∃ n : ℕ, Odd n ∧ (D:ℝ) ≤ 2.45^n := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (D:ℝ) one
    exact ⟨2*m+1,⟨m,rfl⟩,hm.le.trans (pow_le_pow_right₀ one.le (by omega))⟩
  let n := Nat.find ex
  have odd : Odd n := (Nat.find_spec ex).1
  have lo : (D:ℝ) ≤ 2.45^n := (Nat.find_spec ex).2
  have near : ∀ j < n, Odd j → (2.45:ℝ)^j < D := by
    intro j hj ho
    exact lt_of_not_ge fun bad => Nat.find_min ex hj ⟨ho,bad⟩
  have large : N+2 < n := (pow_lt_pow_iff_right₀ one).mp (big.trans_le lo)
  refine ⟨n,by omega,odd,lo,?_,near⟩
  have prev := near (n-2) (by omega) (by obtain ⟨k,hk⟩ := odd; exact ⟨k-1,by omega⟩)
  have h := mul_le_mul_of_nonneg_right prev.le (by norm_num : (0:ℝ) ≤ 2.45^2)
  rwa [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)] at h

private theorem coefficient {D : ℝ} {n : ℕ}
    (scale : 2.45^n ≤ D*2.45^2)
    (rate : (4*(2.45^2)^15:ℝ)*(9000*55)^n ≤ (2.45^15)^n) :
    4*(9000*55)^n ≤ D^15 := by
  have h := pow_le_pow_left₀ (by positivity) scale 15
  rw [← pow_mul, Nat.mul_comm n 15, pow_mul, mul_pow D] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (2.45^2)^15)
  rw [mul_right_comm]
  exact rate.trans h

private theorem integral {D M W c x : ℝ} (hM : 0 < M) (hW : 0 < W) (sign : c*x ≤ 0)
    (whole : ∃ z : ℤ, M*(W-c*x) = z) (error : 2*M*W ≤ 1) (cost : 2*M*|c| ≤ D^15) :
    1 ≤ D^15*|x| := by
  obtain ⟨z,hz⟩ := whole
  have pos : (0:ℝ) < z := hz ▸ mul_pos hM (sub_pos.mpr (sign.trans_lt hW))
  have one : (1:ℝ) ≤ z := by
    have hp : (0:ℤ) < z := by exact_mod_cast pos
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  have coeff := mul_le_mul_of_nonneg_right cost (abs_nonneg x)
  rw [mul_assoc (2*M), ← abs_mul, abs_of_nonpos sign] at coeff
  linarith only [hz,one,error,coeff]

/-- For all sufficiently large D, uniformly in the integer p. The
integral construction supplies the witnesses for each odd degree. -/
theorem bound : ∀ᶠ D : ℕ in atTop, ∀ p : ℕ,
    (∀ n : ℕ, Odd n → 1 ≤ n → ∃ W c : ℝ,
      0 < W ∧ W ≤ 4*D/136^n ∧ |c| ≤ 2*9000^n ∧
      c*(D*log 3-p*log 2) ≤ 0 ∧
      ∃ z : ℤ, (Nat.lcmUpto (4*n+1):ℝ)*(W-c*(D*log 3-p*log 2)) = z) →
    1 ≤ (D:ℝ)^15*|D*log 3-p*log 2| := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp estimates
  filter_upwards [odd_scale N] with D hD
  intro p witness
  obtain ⟨n,hn,odd,lo,hi,_⟩ := hD
  obtain ⟨lcm,r₁,r₂⟩ := hN n hn
  obtain ⟨W,c,hw,small,price,sign,whole⟩ := witness n odd odd.pos
  have pos : 0 < (Nat.lcmUpto (4*n+1):ℝ) := by exact_mod_cast Nat.lcmUpto_pos _
  refine integral pos hw sign whole ?_ ?_
  · calc
      _ ≤ 2*(55:ℝ)^n * (4*D/136^n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left lcm (by norm_num)) small hw.le (by positivity)
      _ ≤ 2*(55:ℝ)^n * (4*2.45^n/136^n) := by gcongr
      _ = 8*(2.45*55)^n/136^n := by rw [mul_pow (2.45:ℝ)]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr r₁
  · calc
      _ ≤ 2*(55:ℝ)^n * (2*9000^n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left lcm (by norm_num)) price
          (abs_nonneg _) (by positivity)
      _ = 4*(9000*55)^n := by rw [mul_pow (9000:ℝ)]; ring
      _ ≤ (D:ℝ)^15 := coefficient hi r₂

#print axioms lcm_bound
#print axioms odd_scale
#print axioms bound

end CollatzConjecture.DriftPowers

/-!
# Uniform bounds for the two adjacent integrals

Writing t = |x−3| reflects the right interval onto the left. We certify
the degree-seven inequality on the resulting unit interval by two
Bernstein expansions, split at t = 19/27.
-/
namespace CollatzConjecture.DriftIntegral
open Set

noncomputable def P (x : ℝ) : ℝ :=
  -((x-2)^2*(x-3)^3*(x-4)^2)/x^3

noncomputable def I (n s : ℕ) : ℝ := ∫ x in (2:ℝ)..3, x^s * P x ^ n / x
noncomputable def J (n s : ℕ) : ℝ := ∫ x in (3:ℝ)..4, x^s * P x ^ n / x
noncomputable def W (D p n s : ℕ) : ℝ :=
  (2*(D:ℝ)-p)*I n s + ((D:ℝ)-p)*J n s

private theorem first {t : ℝ} (ht : 0 ≤ t) (h : 27*t ≤ 19) :
    136*t^3*(1-t^2)^2 ≤ (3-t)^3 := by
  have hv : 0 ≤ 19-27*t := by linarith
  apply sub_nonneg.mp
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 19^7)).mp
  rw [mul_zero]
  calc
    _ ≤ 27*(19-27*t)^7 + 4590*t*(19-27*t)^6 + 333486*t^2*(19-27*t)^5 +
        12489712*t^3*(19-27*t)^4 + 222463611*t^4*(19-27*t)^3 +
        1249217930*t^5*(19-27*t)^2 + 75615876*t^6*(19-27*t) + 330513272*t^7 :=
      by positivity
    _ = _ := by ring

private theorem second {t : ℝ} (h : 19 ≤ 27*t) (ht : t ≤ 1) :
    136*t^3*(1-t^2)^2 ≤ (3-t)^3 := by
  have hu : 0 ≤ 27*t-19 := by linarith
  have hv : 0 ≤ 1-t := by linarith
  apply sub_nonneg.mp
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 8^7)).mp
  rw [mul_zero]
  calc
    _ ≤ 330513272*(1-t)^7 + 89929784*(27*t-19)*(1-t)^6 +
        230640344*(27*t-19)^2*(1-t)^5 + 42038552*(27*t-19)^3*(1-t)^4 +
        3027304*(27*t-19)^4*(1-t)^3 + 103592*(27*t-19)^5*(1-t)^2 +
        1608*(27*t-19)^6*(1-t) + 8*(27*t-19)^7 := by positivity
    _ = _ := by ring

private theorem reflected (x : ℝ) : P x = (3-x)^3*(1-(3-x)^2)^2/x^3 := by
  unfold P
  ring

theorem bound {x : ℝ} (hx : x ∈ Icc (2:ℝ) 4) : |P x| ≤ 1/136 := by
  have pos : 0 < x := by linarith [hx.1]
  have ht : |3-x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have cert : 136*|3-x|^3*(1-|3-x|^2)^2 ≤ (3-|3-x|)^3 := by
    rcases le_total (27*|3-x|) 19 with h | h
    · exact first (abs_nonneg _) h
    · exact second h ht
  have cmp : (3-|3-x|)^3 ≤ x^3 :=
    pow_le_pow_left₀ (by linarith) (by linarith only [le_abs_self (3-x)]) _
  rw [sq_abs] at cert
  rw [reflected, abs_div, abs_mul, abs_pow, abs_pow (1-(3-x)^2), sq_abs,
    abs_of_pos (pow_pos pos _), div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [cert, cmp]

variable {n s D p : ℕ}

theorem continuous {a b : ℝ} (ha : 0 < a) (n s : ℕ) :
    ContinuousOn (fun x => x^s * P x ^ n / x) (Icc a b) := by
  have ne : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  have ident : ContinuousOn (fun x : ℝ => x) (Icc a b) := continuousOn_id
  have subc (z : ℝ) : ContinuousOn (fun x => x-z) (Icc a b) := ident.sub continuousOn_const
  have hp : ContinuousOn P (Icc a b) := by
    have num := (((subc 2).pow 2).mul ((subc 3).pow 3)).mul ((subc 4).pow 2)
    exact num.neg.div (ident.pow 3) (fun x hx => pow_ne_zero 3 (ne x hx))
  exact ((ident.pow s).mul (hp.pow n)).div ident ne

private theorem point {x : ℝ} (hx : x ∈ Icc (2:ℝ) 4) (n : ℕ) (hs : s ≤ 1) :
    ‖x^s * P x ^ n / x‖ ≤ 1 / (136:ℝ)^n := by
  have one : 1 ≤ x := by linarith [hx.1]
  have pos : 0 < x := by linarith
  have small : x^s ≤ x := by simpa using pow_le_pow_right₀ one hs
  have hp : |P x|^n ≤ 1/(136:ℝ)^n := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bound hx) n
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos pos _), abs_pow,
    abs_of_pos pos, div_le_iff₀ pos, mul_comm (1 / _)]
  exact mul_le_mul small hp (by positivity) pos.le

private theorem integral_bound {a b : ℝ} (ha : 2 ≤ a) (hb : b ≤ 4) (len : b-a = 1)
    (n : ℕ) (hs : s ≤ 1) :
    |∫ x in a..b, x^s * P x ^ n / x| ≤ 1/(136:ℝ)^n := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1/(136:ℝ)^n) (f := fun x => x^s * P x ^ n / x) (by
      rw [uIoc_of_le (by linarith : a ≤ b)]
      exact fun x hx => point ⟨ha.trans hx.1.le, hx.2.trans hb⟩ n hs)
  simpa only [Real.norm_eq_abs,len,abs_one,mul_one] using h

theorem I_bounds (_hn : Odd n) (hs : s ≤ 1) : 0 < I n s ∧ I n s ≤ 1/(136:ℝ)^n := by
  refine ⟨?_, (le_abs_self _).trans (integral_bound (by norm_num : (2:ℝ) ≤ 2)
    (by norm_num : (3:ℝ) ≤ 4) (by norm_num) n hs)⟩
  unfold I
  refine intervalIntegral.integral_pos (by norm_num) (continuous (by norm_num) n s) ?_ ?_
  · intro x hx
    have px : 0 < x := by linarith [hx.1]
    have pp : 0 ≤ P x := by
      rw [reflected]
      have h : 0 ≤ 3-x := sub_nonneg.mpr hx.2
      positivity
    positivity
  · refine ⟨5/2,by norm_num,?_⟩
    have pp : 0 < P (5/2) := by norm_num [P]
    positivity

theorem J_bounds (hn : Odd n) (hs : s ≤ 1) : 0 < -J n s ∧ -J n s ≤ 1/(136:ℝ)^n := by
  refine ⟨?_, (neg_le_abs _).trans (integral_bound (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (4:ℝ) ≤ 4) (by norm_num) n hs)⟩
  rw [J, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by norm_num) (continuous (by norm_num) n s).neg ?_ ?_
  · intro x hx
    have px : 0 < x := by linarith [hx.1]
    have pp : P x ≤ 0 := by
      unfold P
      have h : 0 ≤ x-3 := sub_nonneg.mpr hx.1.le
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    rw [← neg_div, ← mul_neg, ← hn.neg_pow]
    have : 0 ≤ -P x := neg_nonneg.mpr pp
    positivity
  · refine ⟨7/2,by norm_num,?_⟩
    rw [← neg_div, ← mul_neg, ← hn.neg_pow]
    have pp : 0 < -P (7/2) := by norm_num [P]
    positivity

theorem W_sharp (hn : Odd n) (hs : s ≤ 1) (lo : D < p) (hi : p < 2*D) :
    0 < W D p n s ∧ W D p n s ≤ (D:ℝ)/136^n := by
  have a : 0 < 2*(D:ℝ)-p := sub_pos.mpr (by exact_mod_cast hi)
  have b : 0 < (p:ℝ)-D := sub_pos.mpr (by exact_mod_cast lo)
  obtain ⟨ip,ib⟩ := I_bounds hn hs
  obtain ⟨jp,jb⟩ := J_bounds hn hs
  rw [show W D p n s = (2*(D:ℝ)-p)*I n s + ((p:ℝ)-D)*(-J n s) by unfold W; ring]
  refine ⟨add_pos (mul_pos a ip) (mul_pos b jp), ?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left ib a.le)
    (mul_le_mul_of_nonneg_left jb b.le)).trans_eq (by ring)

theorem W_bounds (hn : Odd n) (hs : s ≤ 1) (lo : D < p) (hi : p < 2*D) :
    0 < W D p n s ∧ W D p n s ≤ 4*(D:ℝ)/136^n := by
  obtain ⟨pos,ub⟩ := W_sharp hn hs lo hi
  exact ⟨pos,ub.trans (div_le_div_of_nonneg_right
    (by linarith only [Nat.cast_nonneg (α := ℝ) D]) (by positivity))⟩

#print axioms bound
#print axioms W_bounds
end CollatzConjecture.DriftIntegral

/-!
# Linear forms for Laurent monomials on the two adjacent intervals

We retain a bound on the real coefficient, its required sign relative
to Δ, and integrality of the remainder after one common scaling.
-/
namespace CollatzConjecture.DriftForms
open MeasureTheory Real
noncomputable section

def delta (D p : ℕ) := (D:ℝ)*log 3-p*log 2
def form (D p : ℕ) (f : ℝ → ℝ) : ℝ :=
  (2*(D:ℝ)-p)*(∫ x in (2:ℝ)..3, f x) + ((D:ℝ)-p)*(∫ x in (3:ℝ)..4, f x)

def Control (N D p : ℕ) (B : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 2 3 ∧ IntervalIntegrable f volume 3 4 ∧
    ∃ c : ℝ, |c| ≤ B ∧ c*delta D p ≤ 0 ∧
      ∃ z : ℤ, (Nat.lcmUpto N:ℝ)*(form D p f - c*delta D p) = z

variable {N D p : ℕ} {f g : ℝ → ℝ} {B C : ℝ}

theorem Control.add (u : Control N D p B f) (v : Control N D p C g) :
    Control N D p (B+C) (fun x => f x + g x) := by
  obtain ⟨l,r,a,ha,sa,m,hm⟩ := u
  obtain ⟨l',r',b,hb,sb,n,hn⟩ := v
  refine ⟨l.add l',r.add r',a+b,(abs_add_le _ _).trans (add_le_add ha hb),
    by rw [add_mul];exact add_nonpos sa sb,m+n,?_⟩
  rw [Int.cast_add,← hm,← hn]
  unfold form
  rw [intervalIntegral.integral_add l l',intervalIntegral.integral_add r r']
  ring

def integralAt (a : ℝ) (m : ℤ) : Prop :=
  (∃ z : ℤ, a*(2:ℝ)^m = z) ∧ (∃ z : ℤ, a*(3:ℝ)^m = z) ∧ (∃ z : ℤ, a*(4:ℝ)^m = z)

theorem prod {x a b : ℝ} {m t : ℤ} (hx : x ≠ 0)
    (u : ∃ z : ℤ, a*x^m = z) (v : ∃ z : ℤ, b*x^t = z) :
    ∃ z : ℤ, (a*b)*x^(m+t) = z := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨i*j,by rw [Int.cast_mul, ← hi, ← hj,zpow_add₀ hx];ring⟩

theorem integralAt.mul {a b : ℝ} {m t : ℤ}
    (u : integralAt a m) (v : integralAt b t) : integralAt (a*b) (m+t) :=
  ⟨prod (by norm_num) u.1 v.1,prod (by norm_num) u.2.1 v.2.1,prod (by norm_num) u.2.2 v.2.2⟩

theorem integ (a : ℝ) (m : ℤ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun z : ℝ => a*z^m/z) volume x y := by
  apply ContinuousOn.intervalIntegrable
  intro z hz
  have pos : 0 < z := lt_of_lt_of_le (lt_min hx hy) hz.1
  have nz := pos.ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := first | exact nz | exact Or.inl nz)

theorem logterm {a : ℝ} (sign : a*delta D p ≤ 0) :
    Control N D p |a| (fun x => a*x^(0:ℤ)/x) := by
  refine ⟨integ a 0 (by norm_num) (by norm_num),integ a 0 (by norm_num) (by norm_num),
    a,le_rfl,sign,0,?_⟩
  have eq : (fun x : ℝ => a*x^(0:ℤ)/x) = (fun x => a*x⁻¹) := by
    ext; simp [div_eq_mul_inv]
  rw [eq,form,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos (by norm_num) (by norm_num),integral_inv_of_pos (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),
    show log 4 = 2*log 2 by rw [show (4:ℝ)=2^2 by norm_num, log_pow];norm_num,delta]
  push_cast
  ring

#print axioms Control.add
#print axioms logterm
end
end CollatzConjecture.DriftForms

/-!
# Expansion without a Laurent polynomial library

The evaluation at -2 gives a nonnegative weight for each branch.
At the three positive endpoints all monomial values stay integral.
-/
namespace CollatzConjecture.DriftExpansion
open DriftForms DriftIntegral
noncomputable section

def fn (a : ℝ) (m : ℤ) (n : ℕ) (x : ℝ) := a*x^m*P x^n/x

def Goal (N D p n : ℕ) : Prop :=
  ∀ (a : ℝ) (m : ℤ), m.natAbs+4*n ≤ N → integralAt a m →
    a*(-2:ℝ)^m*(-9000)^n*delta D p ≤ 0 →
      Control N D p (|a*(-2:ℝ)^m| *9000^n) (fn a m n)

variable {N D p n : ℕ} {a : ℝ} {m : ℤ}

theorem base : Goal N D p 0 := by
  intro a m hm h sign
  have eq : fn a m 0 = (fun x => a*x^m/x) := by ext; simp [fn]
  rw [eq,pow_zero,mul_one]
  by_cases z : m = 0
  · subst m
    simp only [zpow_zero,pow_zero,mul_one] at sign
    rw [zpow_zero,mul_one]
    exact logterm sign
  obtain ⟨x,y,z'⟩ := h
  obtain ⟨u,hu⟩ := DriftMono.scaled (by norm_num) (by norm_num) z (by omega : m.natAbs ≤ N) x y
  obtain ⟨v,hv⟩ := DriftMono.scaled (by norm_num) (by norm_num) z (by omega : m.natAbs ≤ N) y z'
  refine ⟨integ a m (by norm_num) (by norm_num),integ a m (by norm_num) (by norm_num),
    0,by rw [abs_zero]; exact abs_nonneg _,by simp,(2*(D:ℤ)-p)*u+((D:ℤ)-p)*v,?_⟩
  push_cast
  rw [form,← hu,← hv]
  ring

theorem branch (ih : Goal N D p n) (hm : m.natAbs+4*(n+1) ≤ N)
    (i : integralAt a m) (sign : a*(-2:ℝ)^m*(-9000)^(n+1)*delta D p ≤ 0)
    (b : ℝ) (t : ℤ) (t4 : t.natAbs ≤ 4) (j : integralAt b t)
    (op : b*(-2:ℝ)^t ≤ 0) :
    Control N D p (-(b*(-2:ℝ)^t) * (|a*(-2:ℝ)^m| *9000^n))
      (fn (a*b) (m+t) n) := by
  have len := Int.natAbs_add_le m t
  have w : |a*b*(-2:ℝ)^(m+t)| *9000^n =
      -(b*(-2:ℝ)^t) * (|a*(-2:ℝ)^m| *9000^n) := by
    rw [zpow_add₀ (by norm_num : (-2:ℝ) ≠ 0)]
    rw [show a*b*((-2:ℝ)^m*(-2:ℝ)^t) = (b*(-2:ℝ)^t)*(a*(-2:ℝ)^m) by ring,
      abs_mul,abs_of_nonpos op,mul_assoc]
  rw [← w]
  apply ih _ _ (by omega) (i.mul j)
  rw [zpow_add₀ (by norm_num : (-2:ℝ) ≠ 0)]
  rw [pow_succ] at sign
  have h := mul_nonneg_of_nonpos_of_nonpos op sign
  linarith only [h]

set_option maxHeartbeats 1200000 in
theorem next (ih : Goal N D p n) : Goal N D p (n+1) := by
  intro a m hm i sign
  have v0 := branch ih hm i sign (1728) (-3) (by decide)
    ⟨⟨216, by norm_num⟩, ⟨64, by norm_num⟩, ⟨27, by norm_num⟩⟩ (by norm_num)
  have v1 := branch ih hm i sign (-4320) (-2) (by decide)
    ⟨⟨-1080, by norm_num⟩, ⟨-480, by norm_num⟩, ⟨-270, by norm_num⟩⟩ (by norm_num)
  have v2 := branch ih hm i sign (4572) (-1) (by decide)
    ⟨⟨2286, by norm_num⟩, ⟨1524, by norm_num⟩, ⟨1143, by norm_num⟩⟩ (by norm_num)
  have v3 := branch ih hm i sign (-2656) (0) (by decide)
    ⟨⟨-2656, by norm_num⟩, ⟨-2656, by norm_num⟩, ⟨-2656, by norm_num⟩⟩ (by norm_num)
  have v4 := branch ih hm i sign (915) (1) (by decide)
    ⟨⟨1830, by norm_num⟩, ⟨2745, by norm_num⟩, ⟨3660, by norm_num⟩⟩ (by norm_num)
  have v5 := branch ih hm i sign (-187) (2) (by decide)
    ⟨⟨-748, by norm_num⟩, ⟨-1683, by norm_num⟩, ⟨-2992, by norm_num⟩⟩ (by norm_num)
  have v6 := branch ih hm i sign (21) (3) (by decide)
    ⟨⟨168, by norm_num⟩, ⟨567, by norm_num⟩, ⟨1344, by norm_num⟩⟩ (by norm_num)
  have v7 := branch ih hm i sign (-1) (4) (by decide)
    ⟨⟨-16, by norm_num⟩, ⟨-81, by norm_num⟩, ⟨-256, by norm_num⟩⟩ (by norm_num)
  have all := (((((((v0.add v1).add v2).add v3).add v4).add v5).add v6).add v7)
  convert all using 1
  · rw [pow_succ]
    norm_num
    ring
  · funext x
    by_cases h : x = 0
    · subst x; simp [fn]
    simp only [fn, zpow_add₀ h, pow_succ (P x) n]
    have expand : P x = 1728*x^(-3:ℤ) + (-4320)*x^(-2:ℤ) + 4572*x^(-1:ℤ) +
        (-2656)*x^(0:ℤ) + 915*x^(1:ℤ) + (-187)*x^(2:ℤ) + 21*x^(3:ℤ) + (-1)*x^(4:ℤ) := by
      unfold P
      norm_num
      field_simp
      ring
    rw [show P x ^ n * P x = P x ^ n * _ from congrArg (P x ^ n * ·) expand]
    ring

theorem all (N D p n : ℕ) : Goal N D p n := by
  induction n with
  | zero => exact base
  | succ n ih => exact next ih

#print axioms all
end
end CollatzConjecture.DriftExpansion

/-!
# A degree-seven auxiliary function for log 3 and log 2

Choose one of the two powers of x according to the sign of Δ. This
forces the logarithmic part to have sign opposite to the positive
integral. The scaled rational remainder is then a positive integer.
-/

namespace CollatzConjecture.DriftSeparation
open DriftIntegral DriftForms DriftExpansion Real Filter

theorem certificate {D p n : ℕ} (hn : Odd n) (lo : D < p) (hi : p < 2*D) :
    ∃ W c : ℝ, 0 < W ∧ W ≤ 4*D/136^n ∧ |c| ≤ 2*9000^n ∧ c*delta D p ≤ 0 ∧
      ∃ z : ℤ, (Nat.lcmUpto (4*n+1):ℝ)*(W-c*delta D p) = z := by
  have choose : ∃ s : ℕ, s ≤ 1 ∧ (1:ℝ)*(-2:ℝ)^(s:ℤ)*(-9000)^n*delta D p ≤ 0 := by
    have neg : (-9000:ℝ)^n < 0 := hn.pow_neg (by norm_num)
    rcases le_total 0 (delta D p) with h|h
    · refine ⟨0,by decide,?_⟩
      rw [Nat.cast_zero,zpow_zero,one_mul,one_mul]
      exact mul_nonpos_of_nonpos_of_nonneg neg.le h
    · refine ⟨1,le_rfl,?_⟩
      rw [Nat.cast_one,zpow_one,one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos (by norm_num) neg.le) h
  obtain ⟨s,hs,sign⟩ := choose
  have i : integralAt 1 (s:ℤ) := by
    exact ⟨⟨2^s,by simp⟩,⟨3^s,by simp⟩,⟨4^s,by simp⟩⟩
  have c := DriftExpansion.all (4*n+1) D p n 1 s (by omega) i sign
  obtain ⟨_,_,a,ab,sg,z,hz⟩ := c
  obtain ⟨wp,wb⟩ := W_bounds hn hs lo hi
  have eq : form D p (fn 1 s n) = W D p n s := by simp only [form,fn,W,I,J,zpow_natCast,one_mul]
  rw [eq] at hz
  have bound : |(1:ℝ)*(-2:ℝ)^(s:ℤ)| ≤ 2 := by interval_cases s <;> norm_num
  exact ⟨_,_,wp,wb,ab.trans (mul_le_mul_of_nonneg_right bound (by positivity)),sg,z,hz⟩

theorem approx : ∀ᶠ D : ℕ in atTop, ∀ p : ℕ, D < p → p < 2*D →
    1 ≤ (D:ℝ)^15*|(D:ℝ)*Real.log 3 - p*Real.log 2| := by
  filter_upwards [DriftPowers.bound] with D hd
  intro p lo hi
  exact hd p (fun _ hn _ => certificate hn lo hi)

#print axioms certificate
#print axioms approx
end CollatzConjecture.DriftSeparation

/-!
# Monotone error and score along a positive shortcut trajectory

The logarithmic error is unchanged on even steps. On odd steps the
positive correction from adding one pays for the change of reciprocal
and leaves a gain of at least the previous reciprocal.
-/
namespace CollatzConjecture.DriftOrbit
open Function

noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

@[simp] theorem lg_one : lg 1 = 0 := by simp [lg]
@[simp] theorem lg_two : lg 2 = 1 := div_self log_two_pos.ne'
theorem lg_three : lg 3 = CrossLog.lam := rfl

theorem lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  unfold lg
  rw [Real.log_mul hx.ne' hy.ne', add_div]

theorem lg_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x/y) = lg x - lg y := by
  unfold lg
  rw [Real.log_div hx.ne' hy.ne', sub_div]

theorem lg_pow (x : ℝ) (n : ℕ) : lg (x^n) = n * lg x := by
  unfold lg
  rw [Real.log_pow, mul_div_assoc]

theorem lg_rpow {x : ℝ} (hx : 0 < x) (r : ℝ) : lg (x^r) = r * lg x := by
  unfold lg
  rw [Real.log_rpow hx, mul_div_assoc]

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) log_two_pos.le

theorem lg_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ lg x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

theorem two_rpow_lg {x : ℝ} (hx : 0 < x) : (2:ℝ)^(lg x) = x := by
  rw [lg, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log hx]

def z (y i : ℕ) : ℕ := shortcutStep^[i] y

noncomputable def err (y i : ℕ) : ℝ :=
  lg (z y i) - lg y - CrossLog.lam * shortcutOddCount i y + i

noncomputable def score (y i : ℕ) : ℝ := 8*err y i + 1/(z y i:ℝ)

variable {y i j : ℕ}

@[simp] theorem z_zero (y : ℕ) : z y 0 = y := rfl

theorem z_succ (y i : ℕ) : z y (i+1) = shortcutStep (z y i) :=
  iterate_succ_apply' _ _ _

theorem z_pos (hy : 0 < y) (i : ℕ) : 0 < z y i := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [z_succ, shortcutStep]
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

theorem z_even (he : Even (z y i)) : 2*z y (i+1) = z y i := by
  rw [z_succ, shortcutStep, ite_eq_left he]
  rw [Nat.even_iff] at he
  omega

theorem z_odd (ho : ¬ Even (z y i)) : 2*z y (i+1) = 3*z y i+1 := by
  rw [z_succ, shortcutStep, ite_eq_right ho]
  rw [Nat.even_iff] at ho
  omega

theorem odd_succ (y i : ℕ) : shortcutOddCount (i+1) y =
    shortcutOddCount i y + if Even (z y i) then 0 else 1 := by
  rw [shortcutOddCount_add]
  by_cases h : Even (shortcutStep^[i] y) <;> simp [shortcutOddCount, z, h]

theorem odd_mono (y : ℕ) : Monotone (fun i => shortcutOddCount i y) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [odd_succ]
  exact Nat.le_add_right _ _

/-- Apply log(t) ≤ t−1 to t = 3x/(3x+1). -/
theorem odd_gain {x : ℝ} (hx : 1 ≤ x) :
    1/(4*x) ≤ lg (3*x+1) - lg 3 - lg x := by
  have xp : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 3*x/(3*x+1))
  rw [Real.log_div (by positivity) (by positivity)] at h
  have eq : 3*x/(3*x+1) + 1/(3*x+1) = 1 := by rw [← add_div, div_self (by positivity)]
  have gain : 1/(3*x+1) ≤ Real.log (3*x+1) - Real.log (3*x) := by linarith only [h,eq]
  have le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  refine (one_div_le_one_div_of_le (by positivity : 0 < 3*x+1) (by linarith)).trans ?_
  rw [sub_sub, ← lg_mul (by norm_num : (0:ℝ)<3) xp, lg, lg, ← sub_div,
    le_div_iff₀ log_two_pos]
  exact (mul_le_of_le_one_right (by positivity) le).trans gain

@[simp] theorem err_zero (y : ℕ) : err y 0 = 0 := by simp [err, shortcutOddCount]

theorem err_even (hy : 0 < y) (he : Even (z y i)) : err y (i+1) = err y i := by
  have pos : 0 < (z y (i+1):ℝ) := by exact_mod_cast z_pos hy (i+1)
  have eq : 2*(z y (i+1):ℝ) = z y i := by exact_mod_cast z_even he
  have step := lg_mul (by norm_num : (0:ℝ)<2) pos
  rw [eq,lg_two] at step
  simp only [err,odd_succ,ite_eq_left he,Nat.add_zero,Nat.cast_add,Nat.cast_one]
  linarith only [step]

theorem err_odd (hy : 0 < y) (ho : ¬ Even (z y i)) :
    err y i + 1/(4*(z y i:ℝ)) ≤ err y (i+1) := by
  have pos : 0 < (z y (i+1):ℝ) := by exact_mod_cast z_pos hy (i+1)
  have eq : 2*(z y (i+1):ℝ) = 3*(z y i:ℝ)+1 := by exact_mod_cast z_odd ho
  have step := lg_mul (by norm_num : (0:ℝ)<2) pos
  rw [eq,lg_two] at step
  have gain := odd_gain (by exact_mod_cast z_pos hy i : 1 ≤ (z y i:ℝ))
  rw [lg_three] at gain
  rw [err,err,odd_succ,ite_eq_right ho,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [step,gain]

theorem err_mono (hy : 0 < y) : Monotone (err y) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases he : Even (z y i)
  · exact (err_even hy he).ge
  · exact (le_add_of_nonneg_right (by positivity)).trans (err_odd hy he)

theorem err_nonneg (hy : 0 < y) (i : ℕ) : 0 ≤ err y i := by
  simpa only [err_zero] using err_mono hy (Nat.zero_le i)

theorem score_nonneg (hy : 0 < y) (i : ℕ) : 0 ≤ score y i := by
  have := err_nonneg hy i
  unfold score
  positivity

theorem score_step (hy : 0 < y) (i : ℕ) :
    score y i + 1/(z y i:ℝ) ≤ score y (i+1) := by
  unfold score
  by_cases he : Even (z y i)
  · have eq : 2*(z y (i+1):ℝ) = z y i := by exact_mod_cast z_even he
    rw [err_even hy he, ← eq]
    exact le_of_eq (by ring)
  · have eq : 8*(1/(4*(z y i:ℝ))) = 2*(1/(z y i:ℝ)) := by ring
    linarith only [eq, err_odd hy he, show 0 ≤ 1/(z y (i+1):ℝ) by positivity]

theorem score_mono (hy : 0 < y) : Monotone (score y) :=
  monotone_nat_of_le_succ fun i =>
    (le_add_of_nonneg_right (by positivity)).trans (score_step hy i)

theorem score_gap (hy : 0 < y) (h : i < j) :
    score y i + 1/(z y i:ℝ) ≤ score y j :=
  (score_step hy i).trans (score_mono hy h)

#print axioms z_pos
#print axioms odd_mono
#print axioms err_mono
#print axioms score_gap
end CollatzConjecture.DriftOrbit

/-!
# Forward estimates for a projected reference record

The projected magnitude is one plus the distance. Its normalized value
decreases at every inverse odd letter. Reading the final letters in
reverse also controls the odd count and endpoint on the positive orbit.
-/

namespace CollatzConjecture.DriftRecord
open RiseShadow ReferenceMinimum Function

variable {w t : List Bool} {x y : ℕ}

theorem decay (hw : Valid w) :
    (1 + (RiseShadow.dist w:ℝ)) / 2^w.count false ≤ (3/4:ℝ)^w.count true := by
  induction hw with
  | nil => simp
  | @double w _ ih =>
    simp [pow_succ]
    convert ih using 1
    ring
  | @inverseOdd w _ hp hd ih =>
    have nat : 4*(1+RiseShadow.dist (w++[true])) ≤ 3*(1+RiseShadow.dist w) := by
      rw [dist_I]
      omega
    have real : 4*(1+(RiseShadow.dist (w++[true]):ℝ)) ≤
        3*(1+(RiseShadow.dist w:ℝ)) := by exact_mod_cast nat
    rw [show (w++[true]).count false = w.count false by simp,
      show (w++[true]).count true = w.count true + 1 by simp, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 3/4))
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith only [real]

/-- Remove n final letters. Each odd departure multiplies the remaining
scale by three, and consumes one of the projected odd letters. -/
theorem follow {n v : ℕ} (hw : Valid w) (len : n ≤ w.length)
    (start : x+1+RiseShadow.dist w = 2^n*v) :
    shortcutOddCount n x ≤ w.count true ∧ shortcutStep^[n] x < v*3^(shortcutOddCount n x) := by
  induction n generalizing w x v with
  | zero =>
    simp [shortcutOddCount] at start ⊢
    omega
  | succ n ih =>
    rw [pow_succ',mul_assoc] at start
    rw [iterate_succ_apply,shortcutOddCount]
    cases hw with
    | nil => simp at len
    | @double w hw =>
      rw [dist_D] at start
      have even : Even x := by rw [Nat.even_iff]; omega
      have next : shortcutStep x + 1 + RiseShadow.dist w = 2^n*v := by
        rw [shortcutStep,ite_eq_left even]
        omega
      simp at len
      simpa [even] using ih hw len next
    | @inverseOdd w hw _ hd =>
      rw [dist_I] at start
      have odd : ¬ Even x := by rw [Nat.even_iff]; omega
      have next : shortcutStep x + 1 + RiseShadow.dist w = 2^n*(3*v) := by
        rw [shortcutStep,ite_eq_right odd,mul_left_comm (2^n) 3]
        omega
      simp at len
      obtain ⟨cnt,endpt⟩ := ih hw len next
      rw [ite_eq_right odd, pow_succ]
      refine ⟨by simpa using cnt,?_⟩
      exact endpt.trans_eq (by ring)

theorem forward (hw : Valid w) :
    shortcutOddCount (w.count false) (ref w) ≤ w.count true ∧
      shortcutStep^[w.count false] (ref w) ≤
        1040*3^(shortcutOddCount (w.count false) (ref w)) := by
  obtain ⟨cnt,endpt⟩ := follow hw List.count_le_length (ref_spec hw).2
  exact ⟨cnt,endpt.le⟩

/-- Reading any legal inverse path forward recovers its start and its
exact number of odd departures, including paths ending in a double. -/
theorem orbit (path : Run x t y) :
    shortcutStep^[t.length] y = x ∧ shortcutOddCount t.length y = t.count true := by
  induction path with
  | nil => simp [shortcutOddCount]
  | @double t z _ ih =>
    have even : Even (2*z) := by rw [Nat.even_iff]; omega
    have step : shortcutStep (2*z) = z := by rw [shortcutStep,ite_eq_left even]; omega
    rw [List.length_append,List.length_singleton,iterate_succ_apply,shortcutOddCount,step]
    simpa [even] using ih
  | @inverseOdd t z y _ edge ih =>
    have odd : ¬ Even y := by rw [Nat.even_iff]; omega
    have step : shortcutStep y = z := by rw [shortcutStep,ite_eq_right odd]; omega
    rw [List.length_append,List.length_singleton,iterate_succ_apply,shortcutOddCount,step]
    simpa [odd] using ih

#print axioms decay
#print axioms forward
#print axioms orbit
end CollatzConjecture.DriftRecord

/-!
# Counting the two drift codes

The two height classes use one Boolean tag. Each code is bounded by
the sum of both caps. The exponent left after multiplying the two
coordinate ranges is 1 - 13/122000.
-/
namespace CollatzConjecture.DriftCodes
open Real Filter Asymptotics Finset

noncomputable def B (X : ℕ) : ℝ := log X / log 2 / 61 + log 1040 / log 2
noncomputable def V (X : ℕ) : ℝ := 1040 * (X:ℝ)^(0.967:ℝ)
noncomputable def Y (X : ℕ) : ℝ := 1040 * (X:ℝ)^((1:ℝ)/61)
noncomputable def C (X : ℕ) : ℝ :=
  V X*(8*B X+1) + 3*(X:ℝ)^(0.9835:ℝ) + B X*(X:ℝ)^(0.25:ℝ)

def Encoded (X : ℕ) (S : Finset ℕ) : Prop :=
  ∃ (y c : ℕ → ℕ) (small : ℕ → Bool),
    Set.InjOn (fun r => (y r, small r, c r)) ↑S ∧
    (∀ r ∈ S, (y r:ℝ) ≤ Y X) ∧ (∀ r ∈ S, (c r:ℝ) ≤ C X)

variable {X : ℕ} {S : Finset ℕ}

theorem count (code : Encoded X S) :
    S.card ≤ (⌊Y X⌋₊+1)*(2*(⌊C X⌋₊+1)) := by
  obtain ⟨y,c,small,inj,hy,hc⟩ := code
  let T := range (⌊Y X⌋₊+1) ×ˢ (univ : Finset Bool) ×ˢ range (⌊C X⌋₊+1)
  have h : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun r => (y r, small r, c r)) ?_ inj
    intro r hr
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hy r hr))),
      mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hc r hr)))⟩⟩
  simpa [T] using h

theorem B_nonneg (hx : 1 ≤ X) : 0 ≤ B X := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  unfold B
  have h := log_nonneg hx'
  positivity

private theorem B_bound (hx : 1 ≤ X) : B X ≤ 15*(X:ℝ)^(0.01:ℝ) := by
  have h : (1:ℝ) ≤ X := by exact_mod_cast hx
  have pos : 0 < (X:ℝ) := by linarith
  have one := one_le_rpow h (by norm_num : (0:ℝ) ≤ 0.01)
  have ht := log_le_sub_one_of_pos (show 0 < (X:ℝ)^(0.01:ℝ) by positivity)
  rw [log_rpow pos] at ht
  have two : 0 < log 2 := log_pos (by norm_num)
  have first : log X / log 2 ≤ 200*(X:ℝ)^(0.01:ℝ) := by
    rw [div_le_iff₀ two]
    linarith only [ht, one, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (show 0 ≤ (X:ℝ)^(0.01:ℝ) by positivity)]
  have last : log 1040 / log 2 ≤ 11 := by
    have t := log_le_log (by norm_num) (show (1040:ℝ) ≤ 2^11 by norm_num)
    rw [log_pow] at t
    exact (div_le_iff₀ two).mpr (by exact_mod_cast t)
  unfold B
  linarith only [first,last,one]

private theorem C_bound (hx : 1 ≤ X) :
    (⌊C X⌋₊:ℝ)+1 ≤ 130000*(X:ℝ)^(0.9835:ℝ) := by
  have h : (1:ℝ) ≤ X := by exact_mod_cast hx
  have pos : 0 < (X:ℝ) := by linarith
  have hb := B_nonneg hx
  have hc : 0 ≤ C X := by unfold C V; positivity
  have first := mul_le_mul_of_nonneg_left
    (show 8*B X+1 ≤ 121*(X:ℝ)^(0.01:ℝ) by
      linarith only [B_bound hx, one_le_rpow h (by norm_num : (0:ℝ) ≤ 0.01)])
    (show 0 ≤ (X:ℝ)^(0.967:ℝ) by positivity)
  rw [mul_left_comm, ← rpow_add pos] at first
  have last := mul_le_mul_of_nonneg_right (B_bound hx)
    (show 0 ≤ (X:ℝ)^(0.25:ℝ) by positivity)
  rw [mul_assoc, ← rpow_add pos] at last
  have floor := Nat.floor_le hc
  unfold C V at floor ⊢
  linarith only [floor,first,last,one_le_rpow h (by norm_num : (0:ℝ) ≤ 0.9835),
    rpow_le_rpow_of_exponent_le h (by norm_num : (0.967:ℝ)+0.01 ≤ 0.9835),
    rpow_le_rpow_of_exponent_le h (by norm_num : (0.01:ℝ)+0.25 ≤ 0.9835)]

theorem quantitative (hx : 1 ≤ X) (code : Encoded X S) :
    (S.card:ℝ) ≤ 300000000*(X:ℝ)^((1:ℝ)-13/122000) := by
  have h : (1:ℝ) ≤ X := by exact_mod_cast hx
  have pos : 0 < (X:ℝ) := by linarith
  have first : (⌊Y X⌋₊:ℝ)+1 ≤ 1041*(X:ℝ)^((1:ℝ)/61) := by
    have floor := Nat.floor_le (show 0 ≤ Y X by unfold Y; positivity)
    unfold Y at floor ⊢
    linarith only [floor, one_le_rpow h (by norm_num : (0:ℝ) ≤ 1/61)]
  have bound := Nat.cast_le (α := ℝ) |>.mpr (count code)
  push_cast at bound
  refine bound.trans ((mul_le_mul first (mul_le_mul_of_nonneg_left (C_bound hx)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans ?_)
  rw [show (1:ℝ)-13/122000 = 1/61 + 0.9835 by norm_num, rpow_add pos]
  linarith only [show 0 ≤ (X:ℝ)^((1:ℝ)/61) * (X:ℝ)^(0.9835:ℝ) by positivity]

theorem sublinear {sets : ℕ → Finset ℕ} (code : ∀ᶠ X in atTop, Encoded X (sets X)) :
    (fun X => ((sets X).card:ℝ)) =o[atTop] fun X => (X:ℝ) := by
  apply isLittleO_iff.mpr
  intro c hc
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 13/122000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [code, eventually_ge_atTop 1,
    tiny.eventually_lt_const (show 0 < c/300000000 by positivity)] with X enc hx small
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have pos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  change (X:ℝ)^(-(13/122000:ℝ)) < c/300000000 at small
  refine (quantitative hx enc).trans ?_
  rw [sub_eq_add_neg, rpow_add pos, rpow_one]
  linarith only [mul_le_mul_of_nonneg_left small.le pos.le]

theorem sparse (code : ∀ᶠ X in atTop, Encoded X (MarksFinish.driftBad X)) :
    (fun X => ((MarksFinish.driftBad X).card:ℝ)) =o[atTop] fun X => (X:ℝ) :=
  sublinear code

#print axioms count
#print axioms quantitative
#print axioms sparse
end CollatzConjecture.DriftCodes

/-!
# Height cut and separation of short logarithmic shifts

The two height estimates overlap at 0.61 log₂ X. For the separation,
a finite positive minimum absorbs small denominators and the remaining
factor X^0.0025 absorbs every fixed constant.
-/
namespace CollatzConjecture.DriftGap
open DriftOrbit DriftCodes CrossLog Filter Finset

private theorem lg_reflect {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : lg x ≤ lg y) : x ≤ y := by
  rw [← two_rpow_lg hx, ← two_rpow_lg hy]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem bounds : 1.584962 ≤ lam ∧ lam ≤ 1.584963 := CrossNumerics.lam_bounds

theorem split {X : ℕ} (hx : 1 ≤ X) : ∀ q : ℕ,
    (1040:ℝ)*3^q ≤ V X ∨ (3/4:ℝ)^q ≤ 1/(X:ℝ)^(0.25:ℝ) := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := zero_lt_one.trans_le hx'
  intro q
  have upper := mul_le_mul_of_nonneg_left bounds.2 (Nat.cast_nonneg (α := ℝ) q)
  by_cases h : (q:ℝ) ≤ 0.61 * lg X
  · left
    unfold V
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply lg_reflect (by positivity) (by positivity)
    rw [lg_pow, lg_three, lg_rpow hp]
    linarith only [upper, h, lg_nonneg hx']
  · right
    have four : lg 4 = 2 := by
      rw [show (4:ℝ) = 2*2 by norm_num, lg_mul (by norm_num) (by norm_num), lg_two]
      norm_num
    apply lg_reflect (by positivity) (by positivity)
    rw [lg_pow, lg_div (by norm_num) (by norm_num), lg_three, four,
        lg_div (by norm_num) (by positivity), lg_one, lg_rpow hp]
    linarith only [upper, h, lg_nonneg hx']

private theorem nonzero {d p : ℕ} (hd : 0 < d) : 0 < |(d:ℝ)*lam-p| := by
  rw [abs_pos, sub_ne_zero]
  intro h
  rw [lam, ← mul_div_assoc, div_eq_iff log_two_pos.ne'] at h
  have eq : (3:ℝ)^d = 2^p := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, h]
  have eq' : (3:ℕ)^d = 2^p := by exact_mod_cast eq
  have dvd : (3:ℕ) ∣ 2^p := by rw [← eq']; exact dvd_pow_self _ hd.ne'
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dvd)

private theorem finite_bound (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ d p : ℕ, 0 < d → d < N → p < 2*N → c ≤ |(d:ℝ)*lam-p| := by
  let S := (range N ×ˢ range (2*N)).filter fun z => 0 < z.1
  have mem (d p : ℕ) (hd : 0 < d) (hd' : d < N) (hp : p < 2*N) : (d,p) ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hd', mem_range.mpr hp⟩, hd⟩
  by_cases hs : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := exists_min_image S (fun z => |(z.1:ℝ)*lam-z.2|) hs
    exact ⟨_, nonzero (p := z.2) (Finset.mem_filter.mp hz).2,
      fun d p hd hd' hp => hmin (d,p) (mem d p hd hd' hp)⟩
  · exact ⟨1, zero_lt_one, fun d p hd hd' hp => (hs ⟨(d,p), mem d p hd hd' hp⟩).elim⟩

private theorem uniform
    (approx : ∀ᶠ D : ℕ in atTop, ∀ p : ℕ, D < p → p < 2*D →
      1 ≤ (D:ℝ)^15*|(D:ℝ)*Real.log 3 - p*Real.log 2|) :
    ∃ c : ℝ, 0 < c ∧ ∀ d p : ℕ, 0 < d → c ≤ (d:ℝ)^15*|(d:ℝ)*lam-p| := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 approx
  obtain ⟨a,ha,small⟩ := finite_bound N
  refine ⟨min a 0.4, lt_min ha (by norm_num), ?_⟩
  intro d p hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have scale : |(d:ℝ)*lam-p| ≤ (d:ℝ)^15*|(d:ℝ)*lam-p| :=
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hd')
  by_cases lo : d < p
  · by_cases hi : p < 2*d
    · by_cases big : N ≤ d
      · have h := hN d big p lo hi
        have eq : ((d:ℝ)*lam-p)*Real.log 2 = (d:ℝ)*Real.log 3 - p*Real.log 2 := by
          rw [sub_mul, mul_assoc, lam, div_mul_cancel₀ _ log_two_pos.ne']
        rw [← eq, abs_mul, abs_of_pos log_two_pos, ← mul_assoc] at h
        refine (min_le_right a _).trans ((show (0.4:ℝ) ≤ 1 by norm_num).trans (h.trans ?_))
        exact mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
      · exact (min_le_left a _).trans ((small d p hd (by omega) (by omega)).trans scale)
    · have hp : 2*(d:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hi
      refine (min_le_right a _).trans (le_trans ?_ scale)
      linarith only [hd', hp, neg_le_abs ((d:ℝ)*lam-p),
        mul_le_mul_of_nonneg_left bounds.2 (Nat.cast_nonneg (α := ℝ) d)]
  · have hp : (p:ℝ) ≤ d := by exact_mod_cast le_of_not_gt lo
    refine (min_le_right a _).trans (le_trans ?_ scale)
    linarith only [hd', hp, le_abs_self ((d:ℝ)*lam-p),
      mul_le_mul_of_nonneg_left bounds.1 (Nat.cast_nonneg (α := ℝ) d)]

theorem gap
    (approx : ∀ᶠ D : ℕ in atTop, ∀ p : ℕ, D < p → p < 2*D →
      1 ≤ (D:ℝ)^15*|(D:ℝ)*Real.log 3 - p*Real.log 2|) :
    ∀ᶠ X : ℕ in atTop, ∀ d p : ℕ, 0 < d → (d:ℝ) < (X:ℝ)^(0.0165:ℝ) →
      3/(X:ℝ)^(0.25:ℝ) < |(d:ℝ)*lam-p| := by
  obtain ⟨c,hc,h⟩ := uniform approx
  have growth : Tendsto (fun X : ℕ => (X:ℝ)^(0.0025:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0025)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, growth.eventually (eventually_gt_atTop (3/c))]
    with X hx ht
  have xp : (0:ℝ) < X := by exact_mod_cast hx
  have sep : 3*(X:ℝ)^(0.2475:ℝ) < c*(X:ℝ)^(0.25:ℝ) := by
    rw [show (0.25:ℝ) = 0.0025 + 0.2475 by norm_num, Real.rpow_add xp]
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp ht)
      (show 0 < (X:ℝ)^(0.2475:ℝ) by positivity)]
  intro d p hd small
  have bound := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) small.le 15
  rw [← Real.rpow_mul_natCast xp.le, show (0.0165:ℝ)*(↑(15:ℕ):ℝ) = 0.2475 by norm_num] at bound
  by_contra! bad
  have h' := (h d p hd).trans (mul_le_mul bound bad (abs_nonneg _) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h'
  linarith only [sep,h']

#print axioms split
#print axioms gap
end CollatzConjecture.DriftGap

/-!
# Two injective integer codes for the reference drift count

Within a fixed endpoint, low records use the score at time r + best r.
The other records use the index and error at the ordinary tail time.
The tag keeps the two classes disjoint.
-/
namespace CollatzConjecture.DriftEncode
open DriftCodes DriftOrbit ReferenceBest

def Data (X r y m q : ℕ) : Prop :=
  0 < y ∧ (y:ℝ) ≤ Y X ∧ shortcutOddCount m y = r ∧ err y m ≤ B X ∧
  err y (r+best r) ≤ B X ∧ z y (r+best r) ≤ 1040*3^q ∧
  |lg y + CrossLog.beta*r - best r + err y m - lg 1040| ≤ (3/4:ℝ)^q

private noncomputable def low (X r y : ℕ) : ℝ := V X * score y (r+best r)

private noncomputable def high (X r y m : ℕ) : ℝ :=
  (r:ℝ)/(X:ℝ)^(0.0165:ℝ) + err y m * (X:ℝ)^(0.25:ℝ)

private noncomputable def code (X r y m : ℕ) (tag : Bool) : ℕ :=
  if tag then ⌊low X r y⌋₊ else ⌊high X r y m⌋₊

variable {X r s y m n q t : ℕ}

private theorem close {a b : ℝ} (ha : 0 ≤ a) (h : ⌊a⌋₊ = ⌊b⌋₊) : b < a+1 := by
  have hb := Nat.lt_floor_add_one b
  rw [← h] at hb
  linarith only [hb, Nat.floor_le ha]

private theorem low_nonneg (X r : ℕ) (hy : 0 < y) : 0 ≤ low X r y :=
  mul_nonneg (by unfold V; positivity) (score_nonneg hy _)

private theorem high_nonneg (X r : ℕ) (hy : 0 < y) (m : ℕ) : 0 ≤ high X r y m := by
  have := err_nonneg hy m
  unfold high
  positivity

private theorem cap (hx : 1 ≤ X) (hr : r ≤ 3*X) (data : Data X r y m q) (tag : Bool) :
    (code X r y m tag:ℝ) ≤ C X := by
  obtain ⟨hy,_,_,em,en,_,_⟩ := data
  have hv : 0 ≤ V X := by unfold V; positivity
  have hb := B_nonneg hx
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  unfold C code
  split
  · refine (Nat.floor_le (low_nonneg X r hy)).trans ?_
    have one : (1:ℝ) ≤ z y (r+best r) := by exact_mod_cast z_pos hy _
    have ub : score y (r+best r) ≤ 8*B X+1 := by
      unfold score
      linarith only [en, div_le_self (by norm_num : (0:ℝ) ≤ 1) one]
    have main := mul_le_mul_of_nonneg_left ub hv
    unfold low
    exact main.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · refine (Nat.floor_le (high_nonneg X r hy m)).trans ?_
    have first : (r:ℝ)/(X:ℝ)^(0.0165:ℝ) ≤ 3*(X:ℝ)^(0.9835:ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add xp,
        show (0.9835:ℝ)+0.0165 = 1 by norm_num, Real.rpow_one]
      exact_mod_cast hr
    exact add_le_add (first.trans (le_add_of_nonneg_left (by positivity)))
      (mul_le_mul_of_nonneg_right em (by positivity))

private theorem low_ne (lt : r < s) (data : Data X r y m q)
    (small : (1040:ℝ)*3^q ≤ V X) :
    ⌊low X r y⌋₊ ≠ ⌊low X s y⌋₊ := by
  obtain ⟨hy,_,_,_,_,height,_⟩ := data
  have clock : r+best r < s+best s := Nat.add_lt_add_of_lt_of_le lt (monotone lt.le)
  have hv : 0 ≤ V X := by unfold V; positivity
  have gap := mul_le_mul_of_nonneg_left (score_gap hy clock) hv
  have pos : 0 < (z y (r+best r):ℝ) := by exact_mod_cast z_pos hy _
  have bound : (z y (r+best r):ℝ) ≤ V X :=
    (by exact_mod_cast height : (z y (r+best r):ℝ) ≤ 1040*3^q).trans small
  have one : 1 ≤ V X * (1/(z y (r+best r):ℝ)) := by
    rw [← mul_div_assoc, mul_one, one_le_div pos]
    exact bound
  intro same
  have near := close (low_nonneg X r hy) same
  unfold low at near
  linarith only [gap,one,near]

private theorem high_ne (hx : 1 ≤ X)
    (sep : ∀ d p : ℕ, 0 < d → (d:ℝ) < (X:ℝ)^(0.0165:ℝ) →
      3/(X:ℝ)^(0.25:ℝ) < |(d:ℝ)*CrossLog.lam - p|)
    (lt : r < s) (left : Data X r y m q) (right : Data X s y n t)
    (a : (3/4:ℝ)^q ≤ 1/(X:ℝ)^(0.25:ℝ)) (b : (3/4:ℝ)^t ≤ 1/(X:ℝ)^(0.25:ℝ)) :
    ⌊high X r y m⌋₊ ≠ ⌊high X s y n⌋₊ := by
  obtain ⟨hy,_,rm,_,_,_,ea⟩ := left
  obtain ⟨_,_,sn,_,_,_,eb⟩ := right
  have clock : m ≤ n := by
    by_contra! h
    have le := odd_mono y h.le
    change shortcutOddCount n y ≤ shortcutOddCount m y at le
    omega
  have mono := err_mono hy clock
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  intro same
  have near := close (high_nonneg X r hy m) same
  unfold high at near
  have width : ((s-r:ℕ):ℝ) < (X:ℝ)^(0.0165:ℝ) := by
    rw [Nat.cast_sub lt.le, ← div_lt_one (by positivity : 0 < (X:ℝ)^(0.0165:ℝ)), sub_div]
    linarith only [near, mul_le_mul_of_nonneg_right mono
      (show 0 ≤ (X:ℝ)^(0.25:ℝ) by positivity)]
  have gap : err y n - err y m < 1/(X:ℝ)^(0.25:ℝ) := by
    rw [lt_div_iff₀ (by positivity), sub_mul]
    linarith only [near, div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr lt.le)
      (show 0 ≤ (X:ℝ)^(0.0165:ℝ) by positivity)]
  have far := sep (s-r) (s-r+(best s-best r)) (Nat.sub_pos_of_lt lt) width
  rw [Nat.cast_add, Nat.cast_sub lt.le, Nat.cast_sub (monotone lt.le)] at far
  have ra := abs_le.mp (ea.trans a)
  have rb := abs_le.mp (eb.trans b)
  unfold CrossLog.beta at ra rb
  apply far.not_ge
  rw [show 3/(X:ℝ)^(0.25:ℝ) = 3*(1/(X:ℝ)^(0.25:ℝ)) by ring]
  exact abs_le.mpr ⟨by linarith only [ra.2,rb.1,gap],
    by linarith only [ra.1,rb.2,mono,gap]⟩

/-- The separation constant covers both absolute residuals and the
error difference allowed by a common integer part. -/
theorem encoded (hx : 1 ≤ X)
    (sep : ∀ d p : ℕ, 0 < d → (d:ℝ) < (X:ℝ)^(0.0165:ℝ) →
      3/(X:ℝ)^(0.25:ℝ) < |(d:ℝ)*CrossLog.lam-p|)
    (split : ∀ q : ℕ, (1040:ℝ)*3^q ≤ V X ∨ (3/4:ℝ)^q ≤ 1/(X:ℝ)^(0.25:ℝ))
    (wit : ∀ r ∈ MarksFinish.driftBad X, ∃ y m q, Data X r y m q) :
    Encoded X (MarksFinish.driftBad X) := by
  classical
  choose! y m q data using wit
  let tag (r : ℕ) := decide ((1040:ℝ)*3^(q r) ≤ V X)
  let c (r : ℕ) := code X r (y r) (m r) (tag r)
  have diff (r s : ℕ) (hr : r ∈ MarksFinish.driftBad X) (hs : s ∈ MarksFinish.driftBad X)
      (lt : r < s) (ey : y r = y s) (et : tag r = tag s) : c r ≠ c s := by
    have left := data r hr
    have right := data s hs
    rw [← ey] at right
    unfold c
    rw [← ey, ← et]
    by_cases small : (1040:ℝ)*3^(q r) ≤ V X
    · have tr : tag r = true := decide_eq_true small
      rw [tr]
      exact low_ne lt left small
    · have tr : tag r = false := decide_eq_false small
      have ts : tag s = false := et.symm.trans tr
      have other : ¬ (1040:ℝ)*3^(q s) ≤ V X := of_decide_eq_false ts
      rw [tr]
      exact high_ne hx sep lt left right ((split _).resolve_left small)
        ((split _).resolve_left other)
  refine ⟨y,c,tag,?_,fun r hr => (data r hr).2.1,?_⟩
  · intro r hr s hs eq
    obtain ⟨ey,rest⟩ := Prod.mk.inj eq
    obtain ⟨et,ec⟩ := Prod.mk.inj rest
    rcases lt_trichotomy r s with lt | same | gt
    · exact (diff r s hr hs lt ey et ec).elim
    · exact same
    · exact (diff s r hs hr gt ey.symm et.symm ec.symm).elim
  · intro r hr
    exact cap hx (MarksFinish.mem_driftBad.mp hr).1 (data r hr) (tag r)

#print axioms encoded
end CollatzConjecture.DriftEncode

/-!
# A bounded positive orbit for each exceptional minimum

Use the same endpoint for the clock of the ordinary inverse tail and
the longer clock that also follows the projected record forward.
-/

namespace CollatzConjecture.DriftWitness
open DriftOrbit DriftCodes MarksFinish ReferenceBest ReferenceMinimum RiseShadow Function

variable {X r y s : ℕ} {w : List Bool}

private theorem log_error {x d : ℝ} (eq : x+d = 1040) (lo : 0 ≤ d) (hi : d ≤ 1) :
    |lg x - lg 1040| ≤ d := by
  have hx : 0 < x := by linarith only [eq,hi]
  have bound : lg x ≤ lg 1040 := lg_mono hx (by linarith only [eq,lo])
  rw [abs_of_nonpos (sub_nonpos.mpr bound), neg_sub, lg, lg, ← sub_div,
    div_le_iff₀ log_two_pos]
  have log := Real.log_le_sub_one_of_pos (by positivity : 0 < 1040/x)
  rw [Real.log_div (by norm_num) hx.ne'] at log
  have small : 1040/x-1 ≤ d/2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx]
    linarith only [eq,mul_le_mul_of_nonneg_left (by linarith only [eq,hi] : 2 ≤ x) lo]
  linarith only [log,small,mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2) lo]

theorem reference (hw : Valid w) :
    |lg (ref w) - w.count false - lg 1040| ≤ (3/4:ℝ)^w.count true := by
  have pos : 0 < (ref w:ℝ) := by exact_mod_cast (ref_spec hw).1
  have eq : (ref w:ℝ)+1+RiseShadow.dist w = 2^w.count false * 1040 := by
    exact_mod_cast (ref_spec hw).2
  have one : 1+(RiseShadow.dist w:ℝ) ≤ 2^w.count false := by
    exact_mod_cast (show 1+RiseShadow.dist w ≤ 2^w.count false by have := hw.bound; omega)
  have h := log_error (x := (ref w:ℝ)/2^w.count false)
    (d := (1+(RiseShadow.dist w:ℝ))/2^w.count false)
    (by rw [← add_div, ← add_assoc, eq, mul_comm, mul_div_cancel_right₀ _ (by positivity)])
    (by positivity) ((div_le_one (by positivity)).mpr one)
  rw [lg_div pos (by positivity), lg_pow, lg_two, mul_one] at h
  exact h.trans (DriftRecord.decay hw)

private theorem budget (hr : r ∈ driftBad X) (hy : 0 < y)
    (odd : shortcutOddCount (r+best r) y = r+s)
    (endpt : z y (r+best r) ≤ 1040*3^s) :
    lg y + err y (r+best r) ≤ B X := by
  have h : (best r:ℝ) - CrossLog.beta*r ≤ Real.log X / Real.log 2 / 61 :=
    le_of_not_gt (mem_driftBad.mp hr).2
  have high := lg_mono (by exact_mod_cast z_pos hy (r+best r) :
      (0:ℝ) < z y (r+best r))
    (by exact_mod_cast endpt : (z y (r+best r):ℝ) ≤ 1040*3^s)
  rw [lg_mul (by norm_num) (by positivity), lg_pow, lg_three] at high
  change _ ≤ Real.log X / Real.log 2 / 61 + lg 1040
  rw [err,odd,Nat.cast_add,Nat.cast_add]
  rw [CrossLog.beta] at h
  linarith only [h,high]

private theorem endpoint (hx : 1 ≤ X) (hy : 0 < y) (h : lg y ≤ B X) :
    (y:ℝ) ≤ Y X := by
  have pos : 0 < (X:ℝ) := by exact_mod_cast hx
  have eq : lg (Y X) = B X := by
    rw [Y,lg_mul (by norm_num) (by positivity),lg_rpow pos]
    unfold B lg
    ring
  have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (h.trans_eq eq.symm)
  rwa [two_rpow_lg (by exact_mod_cast hy : (0:ℝ) < y),
    two_rpow_lg (by unfold Y; positivity)] at le

theorem witness (hx : 1 ≤ X) (hr : r ∈ driftBad X) :
    ∃ y m q : ℕ, 0 < y ∧ (y:ℝ) ≤ Y X ∧ shortcutOddCount m y = r ∧
      err y m ≤ B X ∧ err y (r+best r) ≤ B X ∧ z y (r+best r) ≤ 1040*3^q ∧
      |lg y + CrossLog.beta*r - best r + err y m - lg 1040| ≤ (3/4:ℝ)^q := by
  obtain ⟨w,t,y,hw,path,ct,cb⟩ := realized r
  have hy := path.positive (ref_spec hw).1
  obtain ⟨hit,cnt⟩ := DriftRecord.orbit path
  rw [ct] at cnt
  have time : r + best r = t.length + w.count false := by
    have := List.count_true_add_count_false t
    omega
  let s := shortcutOddCount (w.count false) (ref w)
  have odd : shortcutOddCount (r+best r) y = r+s := by
    rw [time,shortcutOddCount_add,hit,cnt]
  obtain ⟨small,last⟩ := DriftRecord.forward hw
  have endpt : z y (r+best r) ≤ 1040*3^s := by
    rw [z,time,Nat.add_comm,iterate_add_apply,hit]
    exact last
  have bound := budget hr hy odd endpt
  have ey : err y (r+best r) ≤ B X := (le_add_of_nonneg_left
    (lg_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ y))).trans bound
  have ly := (le_add_of_nonneg_right (err_nonneg hy (r+best r))).trans bound
  refine ⟨y,t.length,w.count true,hy,endpoint hx hy ly,cnt,
    (err_mono hy (by omega : t.length ≤ r+best r)).trans ey,ey,
    endpt.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small)),?_⟩
  have total : (r:ℝ) + best r = (t.length:ℝ) + w.count false := by exact_mod_cast time
  have phase : lg y + CrossLog.beta*r - best r + err y t.length =
      lg (ref w) - w.count false := by
    rw [err,z,hit,cnt,CrossLog.beta]
    linarith only [total]
  rw [phase]
  exact reference hw

#print axioms reference
#print axioms witness
end CollatzConjecture.DriftWitness

/-!
# A common least affordable excess on almost every level of a block

The exception counts include every height of the forced rise and every
clock. The surviving level has one common least excess, while heights,
clocks and paying starts may vary from buyer to buyer.
-/
namespace CollatzConjecture.DriftMinimum
open Filter Asymptotics MarksFinish

theorem codes : ∀ᶠ X : ℕ in atTop, DriftCodes.Encoded X (driftBad X) := by
  filter_upwards [eventually_ge_atTop 1,DriftGap.gap DriftSeparation.approx] with X hx sep
  exact DriftEncode.encoded hx sep (DriftGap.split hx) (fun _ hr => DriftWitness.witness hx hr)

theorem estimate : ∀ᶠ X : ℕ in atTop,
    ((driftBad X).card:ℝ) ≤ 300000000*(X:ℝ)^((1:ℝ)-13/122000) := by
  filter_upwards [eventually_ge_atTop 1,codes] with _ hx code
  exact DriftCodes.quantitative hx code

theorem sparse :
    (fun X => ((driftBad X).card:ℝ)) =o[atTop] fun X => (X:ℝ) :=
  DriftCodes.sparse codes

theorem growing :
    (fun X => ((failing X).card:ℝ)) =o[atTop] fun X => (X:ℝ) :=
  MarkMass.growing sparse

#print axioms codes
#print axioms estimate
#print axioms sparse
#print axioms growing
end CollatzConjecture.DriftMinimum

/-!
# Power saving for the exceptional levels in a dyadic block

Rounding the block index down costs at most a factor 3^(1/10000).
The drift term decays faster and can be absorbed into the leading power.
-/
namespace CollatzConjecture.FailurePower
open Filter MarksBlock MarksFinish Real

/-- Upper endpoint of the logarithmic block, including the rounding loss. -/
theorem block {X J : ℕ} (hx : 1 ≤ X) (hi : X < 3^(24*(J+1))) :
    105*(X:ℝ)*(3:ℝ)^(-0.0001*(J:ℝ)) ≤
      105*(3:ℝ)^(0.0001:ℝ)*(X:ℝ)^((1:ℝ)-1/240000) := by
  have pos : 0 < (X:ℝ) := by exact_mod_cast hx
  have upper : (X:ℝ) ≤ (3:ℝ)^(24*(J+1)) := by exact_mod_cast hi.le
  have small := rpow_le_rpow pos.le upper (by norm_num : (0:ℝ) ≤ 1/240000)
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3)] at small
  rw [rpow_sub pos, rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 105*(X:ℝ)*3^(-0.0001*(J:ℝ)) *
        (3:ℝ)^(((24*(J+1):ℕ):ℝ)*(1/240000:ℝ)) :=
      mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by
      rw [mul_assoc (105*(X:ℝ)), ← rpow_add (by norm_num : (0:ℝ) < 3),
        show -0.0001*(J:ℝ) + ((24*(J+1):ℕ):ℝ)*(1/240000:ℝ) = 0.0001 by push_cast; ring]
      ring

/-- The two distinct losses, before absorbing the smaller power. -/
theorem two_terms : ∀ᶠ X : ℕ in atTop,
    ((failing X).card:ℝ) ≤
      105*(3:ℝ)^(0.0001:ℝ)*(X:ℝ)^((1:ℝ)-1/240000) +
      1800000000*(X:ℝ)^((1:ℝ)-13/122000) := by
  have rise := growth (j := index) (index_scale.mono fun _ h => h.2)
  filter_upwards [eventually_ge_atTop 1, index_scale, rise.eventually (eventually_ge_atTop 1000000),
    DriftMinimum.estimate] with X hx scale large drift
  refine (MarkMass.quantitative large).trans (add_le_add (block hx scale.2) ?_)
  linarith only [drift]

private theorem rounding : (3:ℝ)^(0.0001:ℝ) ≤ 1.0002 := by
  have h : (3:ℝ) ≤ (1+0.0002:ℝ)^10000 := by
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 0.0002) 10000)
    norm_num
  have t := rpow_le_rpow (by norm_num) h (by norm_num : (0:ℝ) ≤ 0.0001)
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1+0.0002),
    show ((10000:ℕ):ℝ)*(0.0001:ℝ) = 1 by norm_num, rpow_one] at t
  exact t.trans_eq (by norm_num)

/-- The failing levels in [X, 2X) have an explicit power saving. -/
theorem estimate : ∀ᶠ X : ℕ in atTop,
    ((failing X).card:ℝ) ≤ 106*(X:ℝ)^((1:ℝ)-1/240000) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 13/122000-1/240000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [two_terms, grow.eventually (eventually_ge_atTop 3600000000),
    eventually_ge_atTop 1] with X loss large hx
  change (3600000000:ℝ) ≤ (X:ℝ)^((13:ℝ)/122000-1/240000) at large
  have pos : 0 < (X:ℝ) := by exact_mod_cast hx
  have drift := mul_le_mul_of_nonneg_left large
    (by positivity : 0 ≤ (X:ℝ)^((1:ℝ)-13/122000))
  rw [← rpow_add pos, show (1:ℝ)-13/122000+(13/122000-1/240000) = 1-1/240000 by ring] at drift
  have coeff := mul_le_mul_of_nonneg_right rounding
    (by positivity : 0 ≤ (X:ℝ)^((1:ℝ)-1/240000))
  linarith only [loss, drift, coeff, show 0 ≤ (X:ℝ)^((1:ℝ)-1/240000) by positivity]

#print axioms two_terms
#print axioms estimate
end CollatzConjecture.FailurePower
