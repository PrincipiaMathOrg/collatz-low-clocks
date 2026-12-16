import Collatz.Community.Ledger.WideAll
import Collatz.Community.Ledger.Minimizer

/-! # The all-height count through excess ratio 1.36

The auxiliary group and block estimates follow WideTotal and WideAll.
The minimizing-pair disjunction now controls the middle cost. The new
case split is uniform within each crossing class.
-/

namespace CollatzConjecture.ChebPlan

structure Plan (C ε P ρ : ℝ) : Prop where
  cap_eq : C = 1.36
  gain_eq : ε = 0.000000112
  weight_eq : P = 0.500279
  rate_eq : ρ = 0.9999999
  high : C ≤ 1.36
  positive : 0 ≤ ε
  minimum : 0.999 ≤ ρ
  early : 1 - 0.9*ε ≤ ρ

theorem tuned : Plan 1.36 0.000000112 0.500279 0.9999999 := by
  constructor <;> norm_num

end CollatzConjecture.ChebPlan

/-!
# The three alternatives for the same witnesses as the encoding bound

The endpoint determinant fixes a common position J. The binary scale
then gives the length m and controls the denominator of the slope.
The conclusion combines the cardinality estimate with the separation
alternative for these very J and m.
-/

namespace CollatzConjecture.ChebSlope

open Real FitsBinaryFamily FitsShortEncoding

variable {ι : Type*} {U : Finset ι} {H N a r J m x M : ℕ} {A B R : ℤ}
  {w : ι → List Bool} {u d : ι → ℤ}

/-- If the numerator vanished, B would be a multiple of 3^r
despite being nonzero with magnitude at most 3^M. -/
theorem numerator_ne (long : M < r) (xJ : x ≤ J) (hB : B ≠ 0)
    (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M) (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A) :
    A ≠ 0 := by
  intro ha
  rw [ha, sub_zero] at slope
  have div : (3:ℤ)^r ∣ B := Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) slope
  have low := Int.le_of_dvd (abs_pos.mpr hB) ((dvd_abs _ _).mpr div)
  have high : |B| ≤ (3:ℤ)^M := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < 2^J)
    rw [mul_comm ((3:ℤ)^M)]
    exact cb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) xJ) (by positivity))
  exact (pow_lt_pow_right₀ (by decide : (1:ℤ) < 3) long).not_ge (low.trans high)

/-- Apply the separation estimate with an integer offset cap as large
as 3M times the gain allowance. -/
theorem alternatives (height : H = 4*M+82) (large : 10^9 ≤ M) (long : M < r)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.000000112*(M:ℝ)))
    (xJ : x ≤ J) (odd : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (room : (2:ℤ)^J ≤ 2^x*3^M) (high : 2^x*(3:ℤ)^M < 2^(J+m+1))
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A) :
    (r:ℝ) ≤ 1.354*M ∨ 0.0004*(M:ℝ) ≤ m ∨ 0.0095*(M:ℝ) ≤ x := by
  by_contra! bad
  obtain ⟨hr,hm,hx⟩ := bad
  have hB : B ≠ 0 := fun eq => odd (eq.symm ▸ dvd_zero _)
  have hA := numerator_ne long xJ hB cb slope
  have hM : (10:ℝ)^9 ≤ M := by exact_mod_cast large
  have pos : 0 < (M:ℝ) := by linarith only [hM]
  have upper : 5*(H+J) < 28*M := by
    have hrm : (2:ℝ)^J ≤ 2^x*3^M := by exact_mod_cast room
    have hl := log_le_log (by positivity) hrm
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hl
    have h₃ : log 3 ≤ 1.585 * log 2 := by
      linarith only [log_three_lt_d9, log_two_gt_d9]
    have hj : (J:ℝ) ≤ x + 1.585*(M:ℝ) := by
      apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
      linarith only [hl, mul_le_mul_of_nonneg_left h₃ pos.le]
    rw [height]
    have bound : (5:ℝ)*(4*(M:ℝ)+82+J) < 28*M := by linarith only [hj,hx,hM]
    exact_mod_cast bound
  have ha : log |(A:ℝ)| < 0.0066*M := by
    have ar : |(A:ℝ)| ≤ (R:ℝ)*2^x := by exact_mod_cast ca
    have hl := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hA))
      (ar.trans (mul_le_mul_of_nonneg_right size (by positivity)))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow (by norm_num), log_pow] at hl
    have hlm := ChebNumeric.log_small (x := 3*(M:ℝ)) hM (by positivity) le_rfl
    have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (show 0 ≤ (x:ℝ) + 0.000000112*M by positivity)
    linarith only [hl,hlm,h₂,hx,pos]
  have hb : log |(B:ℝ)| < 0.00028*M := by
    have hbi : |B| ≤ (2:ℤ)^(m+1) := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < 2^J)
      rw [mul_comm ((2:ℤ)^(m+1)), ← pow_add, ← Nat.add_assoc]
      exact cb.trans high.le
    have hbr : |(B:ℝ)| ≤ (2:ℝ)^(m+1) := by exact_mod_cast hbi
    have hl := log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) hbr
    rw [log_pow, Nat.cast_add, Nat.cast_one] at hl
    have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (show 0 ≤ (m:ℝ) + 1 by positivity)
    linarith only [hl,h₂,hm,hM]
  apply ChebSeparate.separate large (by omega : 4*M < H+J) upper hr hA hB ha hb
  rwa [mul_comm B]

/-- An endpoint determinant for one changing pair suffices for the whole class.
The last change begins at or after x-1. Both the slope position and terminal
length are chosen uniformly, without assuming either in the deletion test. -/
theorem of_determinant {digits : ι → List Bool} {e L : ℕ} {t z t' z' : ℤ}
    (pos : 0 ≤ R) (congr : (3:ℤ)^r ∣ 2^(H+x)*t-z)
    (ht : t ≠ 0) (hz : z ≠ 0) (gap : x+L-1 ≤ e) (endPos : a+L ≤ e)
    (det : 2^(e-x)*z*t' = z'*t) (last : ¬ (2:ℤ)^L ∣ z')
    (lo : 2^x * (3:ℤ)^M ≤ 2^N) (hi : (2:ℤ)^N ≤ 3^r)
    (sm : |t| < (3:ℤ)^M) (sd : |z| ≤ R*2^x)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1)))
    (height : H = 4*M+82) (large : 10^9 ≤ M) (long : M < r)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.000000112*(M:ℝ))) :
    ∃ J m : ℕ, a < J ∧ x ≤ J ∧ J ≤ N ∧ e < J+L ∧ m ≤ N-J ∧
      (2:ℤ)^(J+m) ≤ 2^x*3^M ∧ 2^x*(3:ℤ)^M < 2^(J+m+1) ∧
      U.card ≤ (U.image fun i => middle x J (digits i ++ w i)).card *
        (U.image (terminal m ∘ w)).card * (1 + 8 * R.toNat) ∧
      ((r:ℝ) ≤ 1.354*M ∨ 0.0004*(M:ℝ) ≤ m ∨ 0.0095*(M:ℝ) ≤ x) := by
  have nonempty : L ≠ 0 := by intro h; simp [h] at last
  obtain ⟨J,A,B,_,inside,fits,late,odd,ca,cb,room,slope,_⟩ :=
    FitsBinaryFamily.family pos congr ht hz (by omega : x ≤ e) endPos det last lo hi sm sd
  obtain ⟨m,le,low,high⟩ := exists_length room lo
  exact ⟨J,m,inside,by omega,fits,late,le,low,high,
    of_slope pos inside.le fits (by omega) le high.le hi odd ca cb slope records width delete,
    alternatives height large long size (by omega) odd ca cb room high slope⟩

end CollatzConjecture.ChebSlope

namespace CollatzConjecture.ChebMiddle

open FitsShortEncoding FitsBinaryFamily Finset

private theorem gain {t q : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (h : (3 : ℝ) ^ t ≤ 2 ^ s * 2 ^ q) :
    (t : ℝ) ≤ 0.631 * (s + q) := by
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num), Real.log_pow] at hl
  have ha : Real.log 2 / Real.log 3 ≤ 0.631 := by
    simpa only [CrossNumerics.alpha, CrossNumerics.lam, one_div, inv_div]
      using CrossNumerics.alpha_bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (show 0 ≤ s + q by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  linarith only [hl]

/-- Only actual odd letters can consume part of the deleted prefix without
using the total allowance of artificial digits and doubles. -/
theorem after_cut {a N r q n : ℕ} {s : ℝ} {v w : List Bool}
    (len : a + w.length = N) (cnt : w.count true = r) (width : v.length = a)
    (hq : q ≤ N) (hs : 0 ≤ s)
    (cap : ∀ j ≤ w.length, (3 : ℝ) ^ (w.take j).count true ≤ 2 ^ s * 2 ^ (a + j)) :
    (((v ++ w).drop q).take n).count false ≤ N - r ∧
    ((((v ++ w).drop q).take n).count false : ℝ) ≤
      ((N - r : ℕ) : ℝ) - 0.369 * q + 0.631 * s := by
  have hodd : ((w.take (q - a)).count true : ℝ) ≤ 0.631 * (s + q) := by
    by_cases ha : a ≤ q
    · have h := cap (q - a) (by omega)
      rw [Nat.add_sub_of_le ha] at h
      exact gain hs h
    · rw [Nat.sub_eq_zero_of_le (by omega : q ≤ a)]
      simp only [List.take_zero, List.count_nil, Nat.cast_zero]
      positivity
  have actual : (w.drop (q - a)).count true ≤ ((v ++ w).drop q).count true := by
    rw [List.drop_append, List.count_append, width]
    exact Nat.le_add_left _ _
  have head := congrArg (List.count true) (List.take_append_drop (q - a) w)
  have part := congrArg (List.count false) (List.take_append_drop n ((v ++ w).drop q))
  rw [List.count_append, cnt] at head
  rw [List.count_append] at part
  have total := List.count_true_add_count_false ((v ++ w).drop q)
  rw [List.length_drop, List.length_append, width, len] at total
  have limit : (((v ++ w).drop q).take n).count false + q ≤
      (N - r) + (w.take (q - a)).count true := by omega
  constructor
  · have h : (w.take (q - a)).count true ≤ (w.take (q - a)).length :=
      List.count_le_length
    rw [List.length_take] at h
    omega
  · have realLimit := Nat.cast_le (α := ℝ) |>.mpr limit
    rw [Nat.cast_add, Nat.cast_add] at realLimit
    linarith only [realLimit, hodd]

variable {ι : Type*} {U : Finset ι} {H N a r x M : ℕ} {R : ℤ}
  {w digits : ι → List Bool} {u d : ι → ℤ}

/-- Price the middle image using the largest remaining false count. -/
theorem middle_cost {P s : ℝ} {J : ℕ} (low : 1/2 ≤ P) (high : P < 1)
    (fits : J ≤ N)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (hU : U.Nonempty) (hx : 1 ≤ x) (xJ : x ≤ J) (hs : 0 ≤ s)
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3 : ℝ) ^ ((w i).take j).count true ≤ 2 ^ s * 2 ^ (a + j)) :
    ∃ b : ℕ, b ≤ N - r ∧
      (b : ℝ) ≤ ((N - r : ℕ) : ℝ) - 0.369 * (x : ℝ) + 0.631 * s + 1 ∧
      ((U.image fun i => middle x J (digits i ++ w i)).card : ℝ) ≤
        (P ^ (J - (x - 1)))⁻¹ * (P / (1 - P)) ^ b := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image U
    (fun i => (middle x J (digits i ++ w i)).count false) hU
  obtain ⟨len, cnt, _⟩ := records i hi
  obtain ⟨hb, hreal⟩ := after_cut (q := x - 1) (n := J - (x - 1))
    len cnt (width i hi) (by omega) hs (cap i hi)
  refine ⟨(middle x J (digits i ++ w i)).count false, hb, ?_, ?_⟩
  · rw [Nat.cast_sub hx, Nat.cast_one] at hreal
    unfold middle
    linarith only [hreal]
  · apply FitsBinaryMiddleCost.by_false low high
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
      rw [middle, List.length_take, List.length_drop, List.length_append,
        width k hk, (records k hk).1]
      omega
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
      exact hmax k hk

end CollatzConjecture.ChebMiddle

/-!
# The scalar rate at excess ratio 1.36

The same probability works in all three ranges. The quadratic logarithm
expansion at 1 controls both costs with rational error estimates.
-/

namespace CollatzConjecture.ChebRate

open Real CrossLog

theorem prices :
    0.630421981 ≤ c 0.500279 ∧ c 0.500279 ≤ 0.630421983 ∧
      c (1-0.500279) ≤ 0.631437810 := by
  have plus := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := -0.000558) (by norm_num) 2)
  have minus := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := 0.000558) (by norm_num) 2)
  rw [show (1 - -0.000558 : ℝ) = 0.500279 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at plus
  rw [show (1 - 0.000558 : ℝ) = (1-0.500279) * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at minus
  norm_num [Finset.sum_range_succ] at plus minus
  have h3 : 0 < log 3 := log_pos (by norm_num)
  unfold c
  rw [le_div_iff₀ h3, div_le_iff₀ h3, div_le_iff₀ h3]
  norm_num
  refine ⟨?_, ?_, ?_⟩
  · linarith only [plus.2, log_two_gt_d9, log_three_lt_d9]
  · linarith only [plus.1, log_two_lt_d9, log_three_gt_d9]
  · linarith only [minus.1, log_two_lt_d9, log_three_gt_d9]

theorem rate {n m b M x r : ℕ}
    (len : (n:ℝ) + m ≤ lam*M + 1)
    (doubles : (b:ℝ) ≤ beta*r)
    (saved : (b:ℝ) ≤ beta*r - 0.369*x + 0.631*(beta+0.000000112*M) + 1)
    (limit : (r:ℝ) ≤ 1.36*M)
    (cases : (r:ℝ) ≤ 1.354*M ∨ 0.0004*(M:ℝ) ≤ m ∨ 0.0095*(M:ℝ) ≤ x) :
    c 0.500279 * n + (c (1-0.500279) - c 0.500279) * b +
      0.5994 * (m:ℝ) + 0.3057 * (beta + 0.000000112*M) + alpha*0.000000112*M ≤
        0.9999999*(M:ℝ) + 1 := by
  have hl : lam ≤ 1.584962502 := by
    rw [lam, div_le_iff₀ (log_pos (by norm_num))]
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have hb : beta ≤ 0.584962502 := by unfold beta; linarith only [hl]
  have ha : alpha ≤ 0.631 := by
    rw [alpha, div_le_iff₀ (log_pos (by norm_num))]
    linarith only [log_two_lt_d9, log_three_gt_d9]
  have delta : c (1-0.500279) - c 0.500279 ≤ 0.001015829 := by
    linarith only [prices.1, prices.2.2]
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hM := Nat.cast_nonneg (α := ℝ) M
  have left := mul_le_mul_of_nonneg_right prices.2.1 (Nat.cast_nonneg (α := ℝ) n)
  have right := mul_le_mul_of_nonneg_right delta (Nat.cast_nonneg (α := ℝ) b)
  have total := mul_le_mul_of_nonneg_right hl hM
  have count := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) r)
  have slack := mul_le_mul_of_nonneg_right ha hM
  rcases cases with small | middle | large
  · linarith only [small, len, doubles, hm, hM, hb, left, right, total, count, slack]
  · linarith only [middle, len, doubles, limit, hM, hb, left, right, total, count, slack]
  · linarith only [large, len, saved, limit, hm, hM, hb, left, right, total, count, slack]

end CollatzConjecture.ChebRate

/-!
# Crossing records at excess ratio 1.36

Use the scale and the separation alternative for the same endpoint
determinant, retaining the saving from the deleted prefix.
-/
namespace CollatzConjecture.ChebCrossing
open FitsBinaryFamily CrossLog Finset

variable {C ε P ρ : ℝ}

private theorem convert_base (t : ℝ) : (2:ℝ)^t = 3^(alpha*t) := by
  have h : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  rw [Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num)]
  unfold alpha
  congr 1
  field_simp

private theorem combine {M : ℕ} {a b : ℝ}
    (rate : a + b + alpha*ε*M ≤ ρ*M + 1) :
    (3:ℝ)^a * 3^b * (25*(M:ℝ)*2^(ε*(M:ℝ))) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  have pos : (0:ℝ) < 3 := by norm_num
  calc
    _ = 25*(M:ℝ) * (3:ℝ)^(a+b+alpha*ε*M) := by
      rw [convert_base, Real.rpow_add pos, Real.rpow_add pos, mul_assoc alpha]
      ring
    _ ≤ 25*(M:ℝ) * (3:ℝ)^(ρ*M+1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) rate)
        (by positivity)
    _ = _ := by rw [Real.rpow_add pos, Real.rpow_one]; ring

variable {ι : Type*} {U : Finset ι} {H N a r x M : ℕ} {R : ℤ}
  {w digits : ι → List Bool} {u d : ι → ℤ}

theorem crossing {e L : ℕ} {t z t' z' : ℤ}
    (pl : ChebPlan.Plan C ε P ρ) (large : 1 ≤ M) (start : 1 ≤ x) (pos : 0 ≤ R)
    (congr : (3:ℤ)^r ∣ 2^(H+x)*t-z)
    (ht : t ≠ 0) (hz : z ≠ 0) (gap : x+L-1 ≤ e) (endPos : a+L ≤ e)
    (det : 2^(e-x)*z*t' = z'*t) (last : ¬ (2:ℤ)^L ∣ z')
    (lo : 2^x * (3:ℤ)^M ≤ 2^N) (hi : (2:ℤ)^N ≤ 3^r)
    (sm : |t| < (3:ℤ)^M) (sd : |z| ≤ R*2^x)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (d i) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1)))
    (length : r ≤ N) (excess : (r:ℝ) ≤ C*(M:ℝ))
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(ε*(M:ℝ)))
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤
        2^(beta + ε*(M:ℝ)) * 2^(a+j))
    (height : H = 4*M+82) (big : 10^9 ≤ M) (long : M < r) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with empty | nonempty
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨rfl,rfl,rfl,rfl,_,he,_,_⟩ := pl
  have hb : 0 ≤ beta := sub_nonneg.mpr
    (show 1 ≤ CrossNumerics.lam from (by norm_num : (1:ℝ) ≤ 1.584962).trans
      CrossNumerics.lam_bounds.1)
  have hs : 0 ≤ beta + 0.000000112*(M:ℝ) := by positivity
  obtain ⟨J,m,inside,xJ,fits,_,le,scale,_,count,cases⟩ :=
    ChebSlope.of_determinant pos congr ht hz gap endPos det last lo hi sm sd
      records width delete height big long size
  obtain ⟨b,bmax,saved,mid⟩ := ChebMiddle.middle_cost (P := 0.500279)
    (by norm_num) (by norm_num) fits records width nonempty start xJ hs cap
  have tail := FitsBinaryTerminalGain.of_records hs inside.le le hi records cap
  have nmr : ((N-r : ℕ) : ℝ) ≤ beta*r := by
    simpa only [mul_one, beta, lam] using
      CrossScale.doubles (M := r) (C := 1) hi length (by simp)
  have doubles := (Nat.cast_le (α := ℝ) |>.mpr bmax).trans nmr
  have rate := ChebRate.rate (CrossScale.lengths start xJ scale)
    doubles (x := x) (by linarith only [nmr,saved]) excess cases
  have label : 1 + 8*(R.toNat:ℝ) ≤ 25*(M:ℝ)*(2:ℝ)^(0.000000112*(M:ℝ)) := by
    have q : 1 ≤ (M:ℝ)*(2:ℝ)^(0.000000112*(M:ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast large)
        (Real.one_le_rpow (by norm_num) (by positivity))
    have cast : (R.toNat:ℝ) = (R:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos
    rw [cast]
    linarith only [size,q]
  have initial := Nat.cast_le (α := ℝ) |>.mpr count
  push_cast at initial
  rw [CrossLog.middle (by norm_num : (0:ℝ)<0.500279) (by norm_num)] at mid
  refine initial.trans ((mul_le_mul (mul_le_mul mid tail (by positivity) (by positivity))
    label (by positivity) (by positivity)).trans ?_)
  apply combine
  linarith only [rate]

end CollatzConjecture.ChebCrossing

/-! # Fixed blocks and crossing groups at excess ratio 1.36

The definitions of changes, windows, parity, cuts, and injective
encodings are the original ones. We vary the maximum surplus in
the fixed block and use the determinant alternative in the crossing
case. The level condition is needed only for that alternative.
-/

namespace CollatzConjecture.ChebFixed
open CrossLog Real

noncomputable def A : ℝ := 0.526
noncomputable def Z : ℝ := 1 - (1-A)^2
noncomputable def K : ℝ := 0.4689

private theorem pos3 : 0 < log 3 := log_pos (by norm_num)
private theorem posA : 0 < A := by norm_num [A]
private theorem posB : 0 < 1-A := by norm_num [A]
private theorem posZ : 0 < Z := by norm_num [Z,A]
private theorem posAlpha : 0 < alpha := div_pos (log_pos (by norm_num)) pos3

private theorem upper {a d n e : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hb : d^n ≤ a^n * 3^e) :
    c ((a:ℝ)/d) ≤ (e:ℝ)/n := by
  have hr : (d:ℝ)^n ≤ (a:ℝ)^n * 3^e := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [c,log_div (by positivity) (by positivity),
    div_le_div_iff₀ pos3 (by positivity)]
  linarith only [h]

private theorem lower {a d n e : ℕ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n)
    (hb : a^n * 3^e ≤ d^n) :
    (e:ℝ)/n ≤ c ((a:ℝ)/d) := by
  have hr : (a:ℝ)^n * 3^e ≤ (d:ℝ)^n := by exact_mod_cast hb
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  rw [c,log_div (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) pos3]
  linarith only [h]

private theorem costA : 0.58477 ≤ c A ∧ c A ≤ 0.5848 := by
  have lo := lower (a:=263) (d:=500) (n:=289) (e:=169)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hi := upper (a:=263) (d:=500) (n:=171) (e:=100)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [show A = (263:ℝ)/500 by norm_num [A]]
  push_cast at lo hi
  constructor <;> linarith only [lo,hi]

private theorem costB : alpha ≤ c (1-A) ∧ c (1-A) ≤ 0.67962 := by
  constructor
  · rw [alpha,c]
    apply div_le_div_of_nonneg_right _ pos3.le
    rw [← log_inv]
    exact log_le_log (by norm_num) (by norm_num [A])
  · have hi := upper (a:=237) (d:=500) (n:=103) (e:=70)
      (by decide) (by decide) (by decide) (by decide +kernel)
    rw [show 1-A = (237:ℝ)/500 by norm_num [A]]
    push_cast at hi
    linarith only [hi]

private theorem costZ : c Z ≤ 0.23164 := by
  have hi := upper (a:=193831) (d:=250000) (n:=177) (e:=41)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [show Z = (193831:ℝ)/250000 by norm_num [Z,A]]
  push_cast at hi
  linarith only [hi]

private theorem cost_sq (x : ℝ) : c (x^2) = 2*c x := by
  rw [c,c,log_pow]
  push_cast
  ring

private theorem weight {x p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : x ≤ c p - c q) : (3:ℝ)^x * p ≤ q := by
  apply (log_le_log_iff (by positivity) hq).mp
  rw [log_mul (by positivity) hp.ne', log_rpow (by norm_num)]
  rw [c,c,← sub_div, le_div_iff₀ pos3] at h
  linarith only [h]

/-- Both pairs of weights for the marked block are subprobabilities. -/
theorem weights :
    (3:ℝ)^(2*K) * A^2 + (1-A)^2 ≤ 1 ∧
    (3:ℝ)^(2*alpha*K) * (A^2+(1-A)^2) ≤ 1 := by
  constructor
  · apply le_sub_iff_add_le.mp
    apply weight (pow_pos posA 2) posZ
    rw [cost_sq A, K]
    linarith only [costA.1,costZ]
  · have lo := lower (a:=125338) (d:=250000) (n:=5) (e:=3)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have ha : alpha ≤ 0.631 := by
      rw [show alpha = CrossNumerics.alpha by
        unfold alpha CrossNumerics.alpha CrossNumerics.lam
        rw [one_div,inv_div]]
      exact CrossNumerics.alpha_bound
    apply weight (by norm_num [A]) (by norm_num)
    rw [show A^2+(1-A)^2 = (125338:ℝ)/250000 by norm_num [A],
      show c 1 = 0 by simp [c],K]
    push_cast at lo
    linarith only [lo,ha]

/-- The suffix double has exactly twice the prefix double's price. -/
theorem suffix_double : c (1-Z) = 2*c (1-A) := by
  rw [Z,sub_sub_cancel,cost_sq (1-A)]

noncomputable def B (P u d : ℝ) : ℝ := c P * u + c (1-P) * d

/-- The rate before the polynomial factor. The estimate uses the full
range h ≤ 0.36 M, without specializing the cap to 1.31. -/
theorem rate {M h p s a : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (cap : h ≤ 0.36*M) (budget : p+s ≤ beta*(M+h)) :
    alpha*a + B A M (p-a) + B Z h s / 2 - K*h ≤ 0.999*M := by
  have hb : beta ≤ 0.584963 := by
    have hu : lam ≤ 1.584963 := CrossNumerics.lam_bounds.2
    rw [beta]
    linarith only [hu]
  have hc := mul_le_mul_of_nonneg_left
    (budget.trans (mul_le_mul_of_nonneg_right hb (add_nonneg hm hh)))
    (posAlpha.le.trans costB.1)
  have hd := mul_le_mul_of_nonneg_right costB.2
    (show 0 ≤ 0.584963 * (M+h) by positivity)
  unfold B
  rw [suffix_double,K]
  linarith only [hm,cap,hc,hd,mul_le_mul_of_nonneg_right costA.2 hm,
    mul_le_mul_of_nonneg_right costZ hh,mul_le_mul_of_nonneg_right costB.1 ha]

private theorem rescale {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (3:ℝ)^(-(2*(c p-x))) = (3:ℝ)^(2*x) * p^2 := by
  rw [show -(2*(c p-x)) = 2*x + -c (p^2) by rw [cost_sq]; ring,
    rpow_add (by norm_num),show -c (p^2) = logb 3 (p^2) by
      rw [c,logb,neg_div,neg_neg], rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- In terms of the actual log costs used in the two parts of the block. -/
theorem marked_prices :
    (3:ℝ)^(-(2*(c A-K))) + (3:ℝ)^(-(2*c (1-A))) ≤ 1 ∧
    (3:ℝ)^(-(2*(c A-alpha*K))) + (3:ℝ)^(-(2*(c (1-A)-alpha*K))) ≤ 1 := by
  constructor
  · have hb := rescale posB 0
    rw [sub_zero,mul_zero,rpow_zero,one_mul] at hb
    rw [rescale posA,hb]
    exact weights.1
  · rw [rescale posA,rescale posB,← mul_add,← mul_assoc]
    exact weights.2

noncomputable def loss (M : ℝ) := 3 + logb 3 (3*M+1)

/-- Inequality (4) from the strict lower bound on the expanded offset.
The statement uses ℓ+1 inside the logarithm before widening it to 3M+1. -/
theorem cut_exists {ℓ : ℕ} {u : ℕ → ℕ} {h : ℝ}
    (large : (3:ℝ)^(h-3) <
      ∑ i ∈ Finset.range (ℓ+1), (3:ℝ)^(u i) * (2:ℝ)^(ℓ-i)) :
    ∃ i ≤ ℓ, h - 3 - logb 3 ((ℓ:ℝ)+1) < (u i:ℝ) + alpha*((ℓ-i:ℕ):ℝ) := by
  by_contra! bad
  have term : ∀ i ∈ Finset.range (ℓ+1),
      (3:ℝ)^(u i) * (2:ℝ)^(ℓ-i) ≤ (3:ℝ)^(h - 3 - logb 3 ((ℓ:ℝ)+1)) := by
    intro i hi
    have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (bad i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have eq : (3:ℝ)^alpha = 2 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
    rw [rpow_add (by norm_num), rpow_natCast, rpow_mul_natCast (by norm_num),eq] at b
    exact b
  apply large.not_ge
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    rpow_sub (by norm_num : (0:ℝ) < 3) (h-3),
    rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [mul_div_cancel₀ _ (by positivity)]

/-- A cut with a loss uniform over the possible block lengths. -/
theorem cut_for_group {ℓ : ℕ} {u : ℕ → ℕ} {h M : ℝ} (len : (ℓ:ℝ) ≤ 3*M)
    (large : (3:ℝ)^(h-3) <
      ∑ i ∈ Finset.range (ℓ+1), (3:ℝ)^(u i) * (2:ℝ)^(ℓ-i)) :
    ∃ i ≤ ℓ, h - loss M ≤ (u i:ℝ) + alpha*((ℓ-i:ℕ):ℝ) := by
  obtain ⟨i,hi,cut⟩ := cut_exists large
  have mono := logb_le_logb_of_le (by norm_num : (1:ℝ) < 3)
    (by positivity : (0:ℝ) < (ℓ:ℝ)+1) (add_le_add_left len 1)
  refine ⟨i,hi,?_⟩
  unfold loss
  linarith only [mono,cut]

private theorem loss_nonneg {M : ℝ} (hm : 0 ≤ M) : 0 ≤ loss M :=
  add_nonneg (by norm_num) (div_nonneg (log_nonneg (by linarith)) pos3.le)

/-- The input counts are odds, doubles and artificial digits before the
cut (u,d,t) and after it (v,e,f), in that order. -/
noncomputable def marked (u d t v e f : ℝ) :=
  alpha*(t+f) + 2*(c A-K)*u + 2*c (1-A)*d +
    2*(c A-alpha*K)*v + 2*(c (1-A)-alpha*K)*e

noncomputable def outside (M p a u d t v e f : ℝ) :=
  alpha*(a-t-f) + B A (M-u-v) (p-a-d-e)

/-- Averaging saves at least αK per artificial digit after the cut,
even when there are also artificial digits before the cut. -/
theorem average {M h p s a u d t v e f : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : 0 ≤ f) (cap : h ≤ 0.36*M)
    (budget : p+s ≤ beta*(M+h)) (cut : h - loss M ≤ u + alpha*(v+e+f)) :
    outside M p a u d t v e f + (marked u d t v e f + B Z h s)/2 ≤
      0.999*M + loss M := by
  have basic := rate hm hh ha cap budget
  unfold outside marked B
  unfold B at basic
  rw [K] at basic ⊢
  linarith only [basic,cut,loss_nonneg hm,mul_nonneg posAlpha.le ht,
    mul_nonneg posAlpha.le hf]

/-- Convert both projection estimates into the polynomial times the
exponential bound, allowing a zero count. -/
theorem fixed {M h p s a u d t v e f U : ℝ} (hm : 0 ≤ M) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hf : 0 ≤ f) (cap : h ≤ 0.36*M)
    (budget : p+s ≤ beta*(M+h)) (cut : h - loss M ≤ u + alpha*(v+e+f))
    (first : U ≤ (3:ℝ)^(outside M p a u d t v e f + marked u d t v e f))
    (second : U ≤ (3:ℝ)^(outside M p a u d t v e f + B Z h s)) :
    U ≤ 27*(3*M+1)*(3:ℝ)^(0.999*M) := by
  have est := average (d:=d) hm hh ha ht hf cap budget cut
  have total : U ≤ (3:ℝ)^(loss M + 0.999*M) := by
    rcases le_total (marked u d t v e f) (B Z h s) with h₁|h₂
    · exact first.trans (rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [h₁,est]))
    · exact second.trans (rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [h₂,est]))
  rw [loss, rpow_add (by norm_num), rpow_add (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity),
    show (3:ℝ)^(3:ℝ) = 27 by norm_num] at total
  exact total

end CollatzConjecture.ChebFixed

/-!
# Offset bound up to 1.36 M inverse odd steps

When M is at least 100 the leading binary term costs at most 0.01 M R
after normalization. The odd letters cost at most (3/4) · 1.36 M R.
-/

namespace CollatzConjecture.ChebWideGain

open FitsWindowDeterminant FitsBinarySuffix

private theorem accumulated {U : List Bool} {a : ℕ} {G : ℝ}
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℝ)^p.count true ≤ G * 2^(a+p.length)) :
    2 * (offset U:ℝ) ≤ (U.count true:ℝ) * G * 2^(a+U.length) := by
  induction U using List.reverseRecOn with
  | nil => simp [offset]
  | append_singleton w b ih =>
    have prev := ih (fun p s eq => gain p (s ++ [b]) (by simp [eq]))
    cases b
    · simp [offset_append, offset, pow_succ, ← Nat.add_assoc]
      linarith only [prev]
    · have last := gain w [] rfl
      simp [offset_append, offset, pow_succ, ← Nat.add_assoc]
      linarith only [prev, last]

/-- The gain assumption is needed only immediately before an odd step. -/
theorem real_bound {U : List Bool} {M a : ℕ} {d : ℤ} {R : ℝ}
    (hm : 100 ≤ M) (cnt : (U.count true:ℝ) ≤ 1.36*(M:ℝ))
    (hd : 0 ≤ d) (ha : d < 2^a) (hg : 1 ≤ R)
    (gain : ∀ p s : List Bool, U = p ++ true :: s →
      (3:ℝ)^p.count true ≤ (3/2 * R) * 2^(a+p.length)) :
    0 ≤ P U d ∧ (P U d:ℝ) ≤ 2*M*R*2^(a+U.length) := by
  have scaled := mul_le_mul_of_nonneg_right cnt (by positivity : 0 ≤ R * 2^(a+U.length))
  have mr : (100:ℝ) ≤ M*R :=
    (show (100:ℝ) ≤ M by exact_mod_cast hm).trans
      (le_mul_of_one_le_right (by positivity) hg)
  have hp : (0:ℝ) ≤ 2^(a+U.length) := by positivity
  have scale := mul_le_mul_of_nonneg_right mr hp
  have base : (2:ℝ)^U.length * (1+(d:ℝ)) ≤ 2^(a+U.length) := by
    rw [Nat.add_comm, pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 1+d ≤ (2:ℤ)^a by omega))
      (by positivity)
  have nn := (offset_bounds U).1
  unfold P
  push_cast
  exact ⟨by positivity, by linarith only [base, accumulated gain, scaled, scale, hp]⟩

end CollatzConjecture.ChebWideGain

namespace CollatzConjecture.ChebRecords

open FitsBinarySuffix FitsBinaryFamily

open WideRecords
variable {ε : ℝ}
variable {H N a M r : ℕ} {u d : ℤ} {w : List Bool}

/-- One bound for every prefix, including the empty and full words. -/
theorem prefixes (hm : 100 ≤ M) (positive : 0 ≤ ε) (excess : (w.count true:ℝ) ≤ 1.36 * (M:ℝ))
    (hd : 0 ≤ d) (ha : d < 2^a)
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε * (M:ℝ)) * 2^(a+j))
    (j : ℕ) (hj : j ≤ w.length) :
    0 ≤ P (w.take j) d ∧ P (w.take j) d ≤ bound M ε * 2^(a+j) := by
  have h := congrArg (List.count true) (List.take_append_drop j w)
  rw [List.count_append] at h
  have cnt : ((w.take j).count true:ℝ) ≤ 1.36 * (M:ℝ) := by
    exact (Nat.cast_le.mpr (show (w.take j).count true ≤ w.count true by omega)).trans excess
  have hg : 1 ≤ (2:ℝ)^(ε * (M:ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have pre (p s : List Bool) (eq : w.take j = p ++ true :: s) :
      (3:ℝ)^p.count true ≤ 3/2 * 2^(ε * (M:ℝ)) * 2^(a+p.length) := by
    have split : w = p ++ ((true :: s) ++ w.drop j) := by
      rw [← List.append_assoc, ← eq, List.take_append_drop]
    have len : p.length ≤ w.length := by rw [split, List.length_append]; omega
    have q := cap p.length len
    rwa [split, List.take_left, Real.rpow_add (by norm_num : (0:ℝ) < 2), beta_power] at q
  obtain ⟨nn, upper⟩ := ChebWideGain.real_bound hm cnt hd ha hg pre
  rw [List.length_take, min_eq_left hj] at upper
  have ceil : 2 * (M:ℝ) * (2:ℝ)^(ε * (M:ℝ)) ≤ (bound M ε:ℝ) := Int.le_ceil _
  have big := upper.trans (mul_le_mul_of_nonneg_right ceil (by positivity))
  exact ⟨nn, by exact_mod_cast big⟩

/-- Supply the offset field in a record directly from the padded gain cap. -/
theorem record (len : a + w.length = N) (cnt : w.count true = r)
    (lift : |u| ≤ (3:ℤ)^M) (legal : (3:ℤ)^r ∣ 2^(H+N) * u - P w d)
    (hm : 100 ≤ M) (positive : 0 ≤ ε) (excess : (r:ℝ) ≤ 1.36 * (M:ℝ))
    (hd : 0 ≤ d) (ha : d < 2^a)
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε * (M:ℝ)) * 2^(a+j)) :
    Record H N a M r (bound M ε) u d w := by
  have full := prefixes hm positive (by rwa [cnt]) hd ha cap w.length le_rfl
  rw [List.take_length, len] at full
  exact ⟨len, cnt, lift, legal, by rw [abs_of_nonneg full.1]; exact full.2⟩

end CollatzConjecture.ChebRecords

namespace CollatzConjecture.ChebPrefix

open FitsWindowDeterminant FitsBinarySuffix

open WidePrefix
/-- The code P includes one extra leading unit. If the cut is beyond
the word, padding the code with zeroes still gives an upper bound. -/
private theorem compare_code (d : ℤ) (u : List Bool) (k : ℕ) (hk : u.length ≤ k) :
    (2:ℤ)^k * d + offset u ≤ 2^(k-u.length) * P u d := by
  rw [P, mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (by positivity))
    (le_mul_of_one_le_left (offset_bounds u).1 (one_le_pow₀ (by norm_num)))

theorem two_beta : (2:ℝ)^CrossLog.beta = 3/2 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [CrossLog.beta, CrossLog.lam, Real.rpow_sub (by norm_num), Real.rpow_one,
    Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ h, Real.exp_log (by norm_num)]

variable {ε : ℝ} {M : ℕ} {digits w : List Bool}

/-- Uniform bound for all cuts, including cuts within the artificial prefix. -/
theorem bound (hm : 100 ≤ M) (positive : 0 ≤ ε) (cnt : (w.count true : ℝ) ≤ 1.36*(M:ℝ))
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε*(M:ℝ)) * 2^(digits.length+j)) (x : ℕ) :
    0 ≤ price digits w x ∧
      (price digits w x : ℝ) ≤ 2*(M:ℝ)*2^(ε*(M:ℝ))*2^x := by
  refine ⟨nonneg _ _ _, ?_⟩
  let k := x - digits.length
  let a := (digits.take x).length
  let u := w.take k
  let R := (2:ℝ)^(ε*(M:ℝ))
  have hk : u.length ≤ k := by simp [u]
  have width : a+k = x := by simp only [a, k, List.length_take]; omega
  have sub : (u.count true:ℝ) ≤ 1.36*(M:ℝ) := by
    have h := congrArg (List.count true) (List.take_append_drop k w)
    rw [List.count_append] at h
    exact (Nat.cast_le.mpr (show u.count true ≤ w.count true by unfold u; omega)).trans cnt
  have pre (p s : List Bool) (eq : u = p ++ true :: s) :
      (3:ℝ)^p.count true ≤ (3/2 * R) * 2^(a+p.length) := by
    have pos : 0 < u.length := by simp [eq]
    have full : a = digits.length := by unfold k at hk width; omega
    have split : w = p ++ ((true :: s) ++ w.drop k) := by
      rw [← List.append_assoc, ← eq, List.take_append_drop]
    have len : p.length ≤ w.length := by rw [split, List.length_append]; omega
    have h := cap p.length len
    rw [split, List.take_left, Real.rpow_add (by norm_num : (0:ℝ)<2), two_beta] at h
    rw [full]
    exact h
  have estimate := (ChebWideGain.real_bound hm sub (bits_bounds (digits.take x)).1
    (bits_bounds (digits.take x)).2
    (show 1 ≤ R from Real.one_le_rpow (by norm_num) (by positivity)) pre).2
  have cmp : (price digits w x : ℝ) ≤ (2:ℝ)^(k-u.length) * P u (bits (digits.take x)) := by
    unfold price
    exact_mod_cast compare_code (bits (digits.take x)) u k hk
  refine cmp.trans ((mul_le_mul_of_nonneg_left estimate (by positivity)).trans ?_)
  change (2:ℝ)^(k-u.length) * (2*M*R*2^(a+u.length)) ≤ 2*M*R*2^x
  rw [mul_left_comm, ← pow_add, show k-u.length+(a+u.length) = x by omega]

theorem int_bound {R : ℤ} (hm : 100 ≤ M) (positive : 0 ≤ ε) (cnt : (w.count true : ℝ) ≤ 1.36*(M:ℝ))
    (cap : ∀ j ≤ w.length, (3:ℝ)^(w.take j).count true ≤
      2^(CrossLog.beta + ε*(M:ℝ)) * 2^(digits.length+j))
    (hr : 2*(M:ℝ)*2^(ε*(M:ℝ)) ≤ (R:ℝ)) (x : ℕ) :
    0 ≤ price digits w x ∧ price digits w x ≤ R*2^x := by
  obtain ⟨pos, hi⟩ := bound hm positive cnt cap x
  refine ⟨pos, ?_⟩
  exact_mod_cast hi.trans (mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2^x))

end CollatzConjecture.ChebPrefix

/-!
# One crossing class with prescribed initial safe end

The word data and the changing intervals are inputs. The minimizing pair,
its common slope, the position for the short encoding, the two code counts,
and the resulting cardinality estimate are conclusions of the argument.
The construction of the chain from actual changes is separate.
-/

namespace CollatzConjecture.ChebClass
open WidePrefix CrossSelect CrossLog FitsBinarySuffix

variable {ι : Type*} {U V : Finset ι} {H N a M h q : ℕ}
    {w digits : ι → List Bool} {u : ι → ℤ} {Safe : ι → Prop}

theorem count {C ε z ρ : ℝ} (pl : ChebPlan.Plan C ε z ρ) (height : H = 4*M+82) (big : 10^9 ≤ M) (large : 100 ≤ M) (gap : 2 ≤ h)
    (budget : ((M+h:ℕ):ℝ) ≤ C*(M:ℝ))
    (scale : (2:ℤ)^N ≤ 3^(M+h)) (pad : (3:ℤ)^(M+h) < 2^(N+1))
    (start : (2:ℤ)^q ≤ 3^(h-2))
    (sub : U ⊆ V)
    (width : ∀ i ∈ V, (digits i).length = a)
    (len : ∀ i ∈ V, a+(w i).length = N)
    (odds : ∀ i ∈ V, (w i).count true = M+h)
    (small : ∀ i ∈ V, |u i| ≤ (3:ℤ)^M)
    (moduli : ∀ i ∈ V, (3:ℤ)^(M+h) ∣ 2^(H+N)*u i-P (w i) (bits (digits i)))
    (cap : ∀ i ∈ V, ∀ j ≤ (w i).length, (3:ℝ)^((w i).take j).count true ≤
      2^(beta + ε*(M:ℝ))*2^(a+j))
    (hw : (V : Set ι).InjOn (fun i => digits i ++ w i))
    (good : ∀ i ∈ U, Safe i)
    (rival : ∀ i ∈ U, ∃ j ∈ V, i ≠ j ∧ Safe j ∧
      (digits i ++ w i).drop q = (digits j ++ w j).drop q)
    (changes : ∀ x, 1 ≤ x → x ≤ q → ∀ i ∈ U, ∀ j ∈ V, i ≠ j → Safe j →
      (digits i ++ w i).drop x = (digits j ++ w j).drop x →
      Chain H M h a q x (price (digits i) (w i) x-price (digits j) (w j) x)) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with he|hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨x,xpos,xle,⟨i,hi,j,hj,diff,safe,same⟩,inj⟩ :=
    CrossDelete.exists_drop_injOn sub hne hw good rival
  have c := changes x xpos xle i hi j hj diff safe same
  obtain ⟨e,L,t,t',z',congr,ht,hz,xe,ae,det,last,sm⟩ := endpoint gap xle c
  have upper := mul_le_mul_of_nonneg_right pl.high (Nat.cast_nonneg (α := ℝ) M)
  have sz (l : ι) (hl : l ∈ V) :=
    ChebPrefix.int_bound (digits := digits l) (w := w l) (R := WideRecords.bound M ε) large pl.positive
      (by rw [odds l hl]; exact budget.trans upper)
      (by rw [width l hl]; exact cap l hl) (Int.le_ceil _) x
  have sd : |price (digits i) (w i) x-price (digits j) (w j) x| ≤
      WideRecords.bound M ε*2^x := by
    have xi := sz i (sub hi)
    have xj := sz j hj
    rw [abs_le]
    constructor <;> omega
  have base : M+h ≤ N := by
    have : (w j).count true ≤ (w j).length := List.count_le_length
    have := len j hj
    have := odds j hj
    omega
  apply ChebCrossing.crossing (u := u) (d := fun i => bits (digits i)) (w := w) (digits := digits)
    pl (by omega) xpos (WideRecords.bound_nonneg (ε := ε) M) congr ht hz xe ae det last
    (room gap xle start pad) scale sm sd _ (fun l hl => width l (sub hl)) inj base budget
    (WideRecords.bound_le large pl.positive) (fun l hl => cap l (sub hl)) height big (by omega)
  intro l hl
  have mem := sub hl
  have b := bits_bounds (digits l)
  rw [width l mem] at b
  exact ChebRecords.record (len l mem) (odds l mem) (small l mem) (moduli l mem)
    large pl.positive (budget.trans upper) b.1 b.2 (cap l mem)

end CollatzConjecture.ChebClass

namespace CollatzConjecture.ChebPlaces

theorem width {q h : ℕ} (safe : (2:ℤ)^q ≤ 3^(h-2)) : q ≤ 2*h := by
  have hpow : (3:ℤ)^(h-2) ≤ 2^(2*(h-2)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have le := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp (safe.trans hpow)
  omega

/-- Even if the end jumps strictly past M+p, its start is after the
initial window and after all artificial digits. -/
theorem places {M h p a J E q : ℕ} (large : 1 ≤ M) (hp : (0.6405:ℝ)*M < p)
    (ha : a ≤ p) (hh : ((M+h:ℕ):ℝ) ≤ 1.36*(M:ℝ))
    (hs : (2:ℤ)^q ≤ 3^(h-2)) (hj : (2:ℤ)^(E-J) ≤ 3^(h-2))
    (cross : M+p < E) : q < J ∧ a < J := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast large
  rw [Nat.cast_add] at hh
  have lessM : 2*h < M := by
    exact_mod_cast (show 2*(h:ℝ) < M by linarith only [hh, hm])
  have lessP : 4*h < M+p := by
    exact_mod_cast (show 4*(h:ℝ) < M+p by linarith only [hh, hm, hp])
  have start := width hs
  have last := width hj
  omega

/-- A long prefix forces a positive linear surplus of odd steps. -/
theorem surplus {M h p : ℕ} (hp : (0.6405:ℝ)*M < p)
    (cap : (p:ℝ) ≤ CrossLog.beta*((M+h:ℕ):ℝ)) : (0.09:ℝ)*M < h := by
  have hu : CrossLog.beta ≤ 0.584963 := by
    change CrossNumerics.lam - 1 ≤ 0.584963
    linarith only [CrossNumerics.lam_bounds.2]
  have htop := cap.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  rw [Nat.cast_add] at htop
  linarith only [hp, htop, Nat.cast_nonneg (α := ℝ) M]

theorem gap {M h p : ℕ} (large : 100 ≤ M) (hp : (0.6405:ℝ)*M < p)
    (cap : (p:ℝ) ≤ CrossLog.beta*((M+h:ℕ):ℝ)) : 2 ≤ h := by
  have hm : (100:ℝ) ≤ M := by exact_mod_cast large
  exact_mod_cast (show (2:ℝ) ≤ h by linarith only [hm, surplus hp cap])

end CollatzConjecture.ChebPlaces

/-!
# Group the augmented words by their initial end

Each lift supplies one padded record. The common natural parameters are
the padded length, the number of artificial digits, the two odd counts,
and the number of doubles through the M-th ordinary odd letter.
-/

namespace CollatzConjecture.ChebGroup
open CrossWord CrossChange CrossInterval CrossEnds CrossSelect CrossLog FitsBinarySuffix
open Finset

structure Group (C ε : ℝ) (V : Finset (List Bool)) (H N a M h p : ℕ) (u : List Bool → ℤ) : Prop where
  large : 100 ≤ M
  high : C ≤ 1.36
  gap : 2 ≤ h
  budget : ((M+h:ℕ):ℝ) ≤ C*(M:ℝ)
  scale : (2:ℤ)^N ≤ 3^(M+h)
  pad : (3:ℤ)^(M+h) < 2^(N+1)
  long : (0.6405:ℝ)*M < p
  digits : a ≤ p
  full : M+p ≤ N
  len : ∀ v ∈ V, v.length = N
  odds : ∀ v ∈ V, cnt a v = M+h
  cut : ∀ v ∈ V, cnt a (v.take (M+p)) = M
  small : ∀ v ∈ V, 0 < u v ∧ u v < (3:ℤ)^M
  legal : ∀ v ∈ V, (3:ℤ)^(M+h) ∣ 2^(H+v.length)*u v-(2^(v.length-a)+off a v)
  cap : ∀ v ∈ V, ∀ j ≤ (v.drop a).length, (3:ℝ)^((v.drop a).take j).count true ≤
    2^(beta + ε*(M:ℝ))*2^(a+j)
  inj : (V : Set (List Bool)).InjOn u

def Crossing (V : Finset (List Bool)) (a h Q q : ℕ) (v : List Bool) : Prop :=
  ∃ (J : ℕ) (e : ℕ → ℕ), J ≤ Q ∧ e 0 = q ∧ Q < e J ∧
    (∀ i ≤ J, Maximal a h v i (e i)) ∧
    (∀ i < J, ∃ w ∈ V, Rival a h v w i (e i))

def Fixed (V : Finset (List Bool)) (a h Q : ℕ) (v : List Bool) : Prop :=
  ∃ i e : ℕ, e ≤ Q ∧ Maximal a h v i e ∧ ¬ ∃ w ∈ V, Rival a h v w i e

variable {C ε : ℝ} {V U : Finset (List Bool)} {H N a M h p q : ℕ} {u : List Bool → ℤ}
    {v w : List Bool}

theorem Group.valid (g : Group C ε V H N a M h p u) (hv : v ∈ V) : Legal a H M h v :=
  ⟨u v,(g.small v hv).1,(g.small v hv).2,g.legal v hv⟩

theorem Group.width (g : Group C ε V H N a M h p u) (hv : v ∈ V) : (v.take a).length = a :=
  List.length_take_of_le (g.digits.trans ((Nat.le_add_left p M).trans
    (g.full.trans_eq (g.len v hv).symm)))

theorem Group.unique (g : Group C ε V H N a M h p u) :
    (V : Set (List Bool)).InjOn (fun v => v.take (M+p)) := by
  intro x hx y hy same
  apply g.inj hx hy
  exact CrossUnique.lift ((g.len x hx).trans (g.len y hy).symm)
    (g.full.trans_eq (g.len x hx).symm) (g.small x hx).1 (g.small x hx).2 (g.small y hy).1
    (g.small y hy).2 (g.legal x hx) (g.legal y hy) (g.cut x hx) same

theorem safe_length {i e : ℕ} (m : Maximal a h v i e) : (2:ℤ)^(e-i) ≤ 3^(h-2) := by
  have bound := (CrossGrowth.two_le_mass (a-i) (seg v i e)).trans m.2.2.1
  rw [seg,List.length_take,List.length_drop,min_eq_left (by have := m.2.1; omega)] at bound
  exact bound

theorem Group.split (g : Group C ε V H N a M h p u) (hv : v ∈ V) :
    Fixed V a h (M+p) v ∨ ∃ q < N, Crossing V a h (M+p) q v := by
  obtain ⟨J,e,j,ends,rivals,stop⟩ := CrossStop.first_failure
    (V := (V : Set (List Bool))) hv (g.full.trans_eq (g.len v hv).symm)
      (g.cut v hv) (g.odds v hv) g.gap g.unique
  rcases le_or_gt (e J) (M+p) with small|large
  · exact Or.inl ⟨J,e J,small,ends J le_rfl,stop⟩
  · exact Or.inr ⟨e 0,(ends 0 (by omega)).2.1.trans_eq (g.len v hv),J,e,j,rfl,large,ends,rivals⟩

theorem Group.initial (g : Group C ε V H N a M h p u)
    (c : Crossing V a h (M+p) q v) :
    (2:ℤ)^q ≤ 3^(h-2) ∧ q < v.length ∧ mass a (v.take q) ≤ 3^(h-2) ∧
    ∃ w ∈ V, Rival a h v w 0 q := by
  obtain ⟨J,e,_,rfl,beyond,ends,rivals⟩ := c
  have z := ends 0 (by omega)
  have safe := safe_length z
  rw [Nat.sub_zero] at safe
  have above := ChebPlaces.places (by have := g.large; omega) g.long g.digits
    (g.budget.trans (mul_le_mul_of_nonneg_right g.high (Nat.cast_nonneg M))) safe
    (safe_length (ends J le_rfl)) beyond
  have nz : 0 < J := by omega
  have first := z.2.2.1
  simp only [Nat.sub_zero,seg,List.drop_zero] at first
  exact ⟨safe,z.2.1,first,rivals 0 nz⟩
end CollatzConjecture.ChebGroup

/-!
# The crossing count from legal words alone

The same first failed replacement that separates the fixed case gives a
sequence of arithmetic windows in the crossing case. Summing over q costs
only the length of the augmented word.
-/

namespace CollatzConjecture.ChebGroup
open CrossWord CrossChange CrossInterval CrossEnds CrossSelect WidePrefix
open Finset

variable {C ε P ρ : ℝ} {V U : Finset (List Bool)} {H N a M h p q x : ℕ}
    {u : List Bool → ℤ} {v w : List Bool}

theorem Group.chain (g : Group C ε V H N a M h p u) (hv : v ∈ V) (hw : w ∈ V)
    (c : Crossing V a h (M+p) q v) (diff : v ≠ w) (safe : mass a (w.take q) ≤ 3^(h-2))
    (xq : x ≤ q) (same : v.drop x = w.drop x) :
    Chain H M h a q x (off a (v.take x) - off a (w.take x)) := by
  have first := g.initial c
  obtain ⟨J,e,j,eq,beyond,maxi,rivals⟩ := c
  have pos := ChebPlaces.places (by have := g.large; omega) g.long g.digits
    (g.budget.trans (mul_le_mul_of_nonneg_right g.high (Nat.cast_nonneg M)))
    first.1 (safe_length (maxi J le_rfl)) beyond
  have tail := congrArg (List.drop (q-x)) same
  rw [List.drop_drop,List.drop_drop,Nat.add_sub_of_le xq] at tail
  have init : Rival a h v w 0 q :=
    ⟨diff,by simp,tail,by simpa only [Nat.sub_zero,chunk,List.drop_zero] using safe⟩
  refine CrossTrace.chain (n := J-1) (g.valid hv) eq (by omega) (by omega) ?_
    (fun i hi => maxi i (by omega)) ?_ (g.valid hw)
    ((g.len v hv).trans (g.len w hw).symm) ((g.odds v hv).trans (g.odds w hw).symm)
    init xq same
  · intro i hi
    exact (CrossStop.cnt_mono a v (show i ≤ M+p by omega)).trans_eq (g.cut v hv)
  · intro i hi
    obtain ⟨b,hb,alt⟩ := rivals i (by omega)
    exact ⟨b,g.valid hb,(g.len v hv).trans (g.len b hb).symm,
      (g.odds v hv).trans (g.odds b hb).symm,alt⟩

theorem Group.price (g : Group C ε V H N a M h p u) (hv : v ∈ V) (xv : x ≤ v.length) :
    WidePrefix.price (v.take a) (v.drop a) x = off a (v.take x) := by
  have e := CrossTrim.take_price (v.take a) (v.drop a) (x:=x)
    (by rw [List.take_append_drop]; exact xv)
  rw [List.take_append_drop,g.width hv] at e
  exact e.symm

theorem Group.crossing (g : Group C ε V H N a M h p u) (pl : ChebPlan.Plan C ε P ρ) (height : H = 4*M+82) (big : 10^9 ≤ M)
    (sub : U ⊆ V) (all : ∀ v ∈ U, Crossing V a h (M+p) q v) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with rfl|hne
  · rw [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨v,hv⟩ := hne
  have start := (g.initial (all v hv)).1
  refine ChebClass.count (ι := List Bool) (a := a) (H := H) (V := V) (U := U) (u := u) (w := fun t : List Bool => t.drop a) (digits := fun t : List Bool => t.take a)
    (Safe := fun t => mass a (t.take q) ≤ 3^(h-2))
    pl height big g.large g.gap g.budget g.scale g.pad start sub (fun _ ht => g.width ht)
    ?_ (fun i hi => g.odds i hi) ?_ ?_ g.cap ?_ (fun i hi => (g.initial (all i hi)).2.2.1) ?_ ?_
  · intro t ht
    have := g.len t ht
    have := g.full
    have := g.digits
    rw [List.length_drop]
    omega
  · intro t ht
    rw [abs_of_pos (g.small t ht).1]
    exact (g.small t ht).2.le
  · intro t ht
    have l := g.legal t ht
    have f := CrossTrim.full (d := t.take a) (w := t.drop a)
    rw [List.take_append_drop,g.width ht] at f
    rw [f,g.len t ht] at l
    exact l
  · intro i _ j _ e
    simpa only [List.take_append_drop] using e
  · intro i hi
    obtain ⟨j,hj,ne,_,equal,other⟩ := (g.initial (all i hi)).2.2.2
    exact ⟨j,hj,ne,by simpa only [Nat.sub_zero,chunk,List.drop_zero] using other,
      by simpa only [List.take_append_drop] using equal⟩
  · intro x _ short i hi j hj diff safe same
    have si := sub hi
    have xi := short.trans (g.initial (all i hi)).2.1.le
    have xj := xi.trans_eq ((g.len i si).trans (g.len j hj).symm)
    rw [g.price si xi,g.price hj xj]
    rw [List.take_append_drop,List.take_append_drop] at same
    exact g.chain si hj (all i hi) diff safe short same

end CollatzConjecture.ChebGroup

namespace CollatzConjecture.ChebGroup
open Finset
variable {C ε P ρ : ℝ} {V U : Finset (List Bool)} {H N a M h p : ℕ}
    {u : List Bool → ℤ}

theorem Group.nonfixed (g : Group C ε V H N a M h p u) (pl : ChebPlan.Plan C ε P ρ) (height : H = 4*M+82) (big : 10^9 ≤ M)
    (sub : U ⊆ V) (free : ∀ v ∈ U, ¬ Fixed V a h (M+p) v) :
    (U.card:ℝ) ≤ N * (75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ))) := by
  classical
  let classes := fun q => U.filter (Crossing V a h (M+p) q)
  have cover : U ⊆ (range N).biUnion classes := by
    intro v hv
    obtain ⟨q,hq,hit⟩ := (g.split (sub hv)).resolve_left (free v hv)
    exact mem_biUnion.mpr ⟨q,mem_range.mpr hq,mem_filter.mpr ⟨hv,hit⟩⟩
  have total := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ∑ q ∈ range N, ((classes q).card:ℝ) := by exact_mod_cast total
    _ ≤ ∑ _q ∈ range N, 75*(M:ℝ)*(3:ℝ)^(ρ*(M:ℝ)) := by
      apply sum_le_sum
      intro q _
      exact g.crossing (q := q) pl height big (fun _ hv => sub (mem_filter.mp hv).1)
        (fun _ hv => (mem_filter.mp hv).2)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end CollatzConjecture.ChebGroup

namespace CollatzConjecture.ChebSlice
open CrossWord CrossEnds CrossInterval ChebFixed CrossLog WideOuter
open Finset

def left (i e k : ℕ) (w : List Bool) := (seg w i e).take k
def right (i e k : ℕ) (w : List Bool) := (seg w i e).drop k
def digL (a i k : ℕ) := min (a-i) k
def digR (a i e k : ℕ) := min (a-i-k) (e-i-k)
def digO (a i e : ℕ) := a-min (a-i) (e-i)

structure Slice (V : Finset (List Bool)) (a h M p i e k r t : ℕ) (w : List Bool) : Prop where
  le : i ≤ e
  bound : e ≤ M+p
  split : k ≤ e-i
  maxi : Maximal a h w i e
  fixed : ¬ ∃ v ∈ V, Rival a h w v i e
  one : cnt (digL a i k) (left i e k w) = r
  two : cnt (digR a i e k) (right i e k w) = t
  save : (h:ℝ)-loss M ≤ (r:ℝ) + alpha * ((e-i-k:ℕ):ℝ)

end CollatzConjecture.ChebSlice

/-!
# Costs of the marked segment and the ordinary suffix

Both parts of a marked segment can begin with artificial digits. The
suffix after the prefix through the M-th ordinary odd has none.
-/

namespace CollatzConjecture.ChebSlice
open CrossWord CrossEnds CrossInterval ChebFixed CrossLog Finset

variable {C ε : ℝ} {V U : Finset (List Bool)}
  {H N a M h p i e k r t : ℕ} {u : List Bool → ℤ}

theorem marked_cost (g : ChebGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    ((U.image (left i e k)).card:ℝ) * ((U.image (right i e k)).card:ℝ) ≤
      (3:ℝ)^(marked r ((k:ℝ) - digL a i k - r) (digL a i k)
        t (((e-i-k:ℕ):ℝ) - digR a i e k - t) (digR a i e k)) := by
  have len (w : List Bool) (hw : w ∈ U) : (seg w i e).length = e-i :=
    chunk_length ((all w hw).bound.trans (g.full.trans_eq (g.len w (sub hw)).symm))
  have l := WideStrings.count (F := U.image (left i e k)) (i := r)
    (show digL a i k ≤ k from Nat.min_le_right _ _) marked_prices.1
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [left, List.length_take, len w hw, min_eq_left (all w hw).split])
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (all w hw).one)
  have d := WideStrings.count (F := U.image (right i e k)) (i := t)
    (show digR a i e k ≤ e-i-k from Nat.min_le_right _ _) marked_prices.2
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [right, List.length_drop, len w hw])
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (all w hw).two)
  refine (mul_le_mul l d (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num), marked]
  congr 1
  ring

theorem tail_cost (g : ChebGroup.Group C ε V H N a M h p u) (sub : U ⊆ V) :
    ((U.image (fun w => w.drop (M+p))).card:ℝ) ≤
      (3:ℝ)^(B Z h ((N:ℝ)-M-p-h)) := by
  have est := WideStrings.count (F := U.image (fun w => w.drop (M+p))) (i := h)
    (Nat.zero_le (N-(M+p))) (WideStrings.normal (by norm_num [Z,A] : 0 < Z)
      (by norm_num [Z,A]))
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [List.length_drop, g.len w (sub hw)])
    (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have hq : M+p ≤ w.length := g.full.trans_eq (g.len w (sub hw)).symm
      have ha : a ≤ M+p := g.digits.trans (Nat.le_add_left _ _)
      have eq := cnt_append a (w.take (M+p)) (w.drop (M+p))
      rw [List.take_append_drop, g.odds w (sub hw), g.cut w (sub hw),
        List.length_take_of_le hq, Nat.sub_eq_zero_of_le ha] at eq
      exact (Nat.add_left_cancel eq).symm)
  rw [Nat.cast_sub g.full, Nat.cast_add, Nat.cast_zero, mul_zero, zero_add, sub_zero,
    ← sub_sub] at est
  exact est

end CollatzConjecture.ChebSlice

/-!
# Projections of a fixed slice

Counting the exterior charges only the artificial digits retained there.
Both projections share this factor. One then keeps the marked pieces and
the other keeps the ordinary suffix after the prefix.
-/

namespace CollatzConjecture.ChebSlice
open CrossWord CrossEnds CrossInterval ChebFixed CrossLog WideOuter Finset

variable {C ε : ℝ} {V U : Finset (List Bool)} {H N a M h p i e k r t : ℕ}
    {u : List Bool → ℤ}

private theorem clipped {w : List Bool} {n : ℕ} (a : ℕ) (len : w.length = n) :
    cnt a w = cnt (min a n) w := by
  rcases le_total a n with small | big
  · rw [min_eq_left small]
  · rw [min_eq_right big, ← len, cnt, cnt, List.drop_eq_nil_of_le (len.le.trans big),
      List.drop_length]

private theorem segment_count {w : List Bool} (s : Slice V a h M p i e k r t w) :
    cnt (a-i) (seg w i e) = r+t := by
  have len : (seg w i e).length = e-i := chunk_length s.maxi.2.1.le
  have l : (left i e k w).length = k := by
    rw [left,List.length_take,len,min_eq_left s.split]
  have d : (right i e k w).length = e-i-k := by rw [right,List.length_drop,len]
  have part : left i e k w ++ right i e k w = seg w i e := List.take_append_drop _ _
  rw [← part,cnt_append,l,clipped (a-i) l,clipped (a-i-k) d]
  exact congrArg₂ Nat.add s.one s.two

theorem exterior (g : ChebGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    ((U.image (outer (M+p) i e)).card:ℝ) ≤
      (3:ℝ)^(outside M p a r ((k:ℝ) - digL a i k - r) (digL a i k) t
        (((e-i-k:ℕ):ℝ) - digR a i e k - t) (digR a i e k)) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
  · rw [image_empty,card_empty,Nat.cast_zero]
    positivity
  have s := all v hv
  have aq : a ≤ M+p := g.digits.trans (Nat.le_add_left p M)
  have odds (w : List Bool) (hw : w ∈ U) :
      cnt (digO a i e) (outer (M+p) i e w) + (r+t) = M := by
    have eq := outer_cnt s.le s.bound (g.full.trans_eq (g.len w (sub hw)).symm) aq
    rw [segment_count (all w hw), g.cut w (sub hw)] at eq
    exact eq
  have rt : r+t ≤ M := by have := odds v hv; omega
  have size : digO a i e ≤ M+p-(e-i) := digits_le s.le s.bound aq
  have bound := WideStrings.count (F := U.image (outer (M+p) i e)) (i := M-(r+t))
    size (WideStrings.normal (z := A) (by norm_num [A]) (by norm_num [A]))
    (by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      exact outer_length s.le s.bound (g.full.trans_eq (g.len w (sub hw)).symm))
    (by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      have := odds w hw
      omega)
  have dig : digL a i k + digR a i e k = min (a-i) (e-i) := by
    have := s.split
    unfold digL digR
    omega
  have retained : (digO a i e : ℝ) = (a:ℝ) - digL a i k - digR a i e k := by
    rw [digO,Nat.cast_sub (by omega : min (a-i) (e-i) ≤ a), ← dig, Nat.cast_add]
    ring
  have win : e-i ≤ M+p := (Nat.sub_le e i).trans s.bound
  rw [retained,Nat.cast_sub rt,Nat.cast_add,Nat.cast_sub win,Nat.cast_add] at bound
  refine bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [outside,B,Nat.cast_sub s.split]
  exact le_of_eq (by ring)

/-- Equality of both marked pieces and the exterior gives equal prefixes. -/
theorem first_inj (g : ChebGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    (U : Set (List Bool)).InjOn (fun w => (outer (M+p) i e w, left i e k w, right i e k w)) := by
  intro v hv w hw eq
  obtain ⟨same,parts⟩ := Prod.mk.inj eq
  obtain ⟨l,d⟩ := Prod.mk.inj parts
  have s := all v hv
  apply g.unique (sub hv) (sub hw)
  apply prefix_eq s.le s.bound (g.full.trans_eq (g.len v (sub hv)).symm)
    (g.full.trans_eq (g.len w (sub hw)).symm) same
  have join := congrArg₂ (fun a b : List Bool => a ++ b) l d
  simpa only [left,right,List.take_append_drop] using join

/-- Within a fixed slice an equal exterior and suffix exclude distinct rivals. -/
theorem second_inj (g : ChebGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    (U : Set (List Bool)).InjOn (fun w => (outer (M+p) i e w, w.drop (M+p))) := by
  intro v hv w hw eq
  obtain ⟨same,tail⟩ := Prod.mk.inj eq
  have s := all v hv
  exact fixed_eq (V := (V : Set (List Bool))) (sub hv) (sub hw) s.maxi
    (all w hw).maxi s.fixed s.bound (g.full.trans_eq (g.len v (sub hv)).symm)
    (g.full.trans_eq (g.len w (sub hw)).symm) same tail

end CollatzConjecture.ChebSlice

/-!
# Covering the fixed records by bounded slices

The suffix contains exactly h ordinary odd steps, so the prefix doubles
fit inside the whole budget. The resulting lower bound on h permits a
cut in every maximal window of a fixed record.
-/

namespace CollatzConjecture.ChebSlice
open CrossWord CrossEnds CrossLog

variable {C ε : ℝ} {V : Finset (List Bool)} {H N a M h p : ℕ}
  {u : List Bool → ℤ} {v : List Bool}

private theorem odds_le (a : ℕ) (w : List Bool) : cnt a w ≤ w.length := by
  unfold cnt
  exact List.count_le_length.trans (by rw [List.length_drop]; omega)

theorem suffix_fit (g : ChebGroup.Group C ε V H N a M h p u) (hv : v ∈ V) :
    M+p+h ≤ N := by
  have whole := cnt_append a (v.take (M+p)) (v.drop (M+p))
  rw [List.take_append_drop, g.odds v hv, g.cut v hv] at whole
  have suffix := odds_le (a-(v.take (M+p)).length) (v.drop (M+p))
  rw [List.length_drop,g.len v hv] at suffix
  have len := g.full
  omega

theorem budget (g : ChebGroup.Group C ε V H N a M h p u) (hv : v ∈ V) :
    N ≤ 3*M ∧ (p:ℝ) + ((N:ℝ)-M-p-h) ≤ beta*((M:ℝ)+h) ∧
      (h:ℝ) ≤ 0.36*(M:ℝ) ∧ 3 ≤ h := by
  have fit := suffix_fit g hv
  have inside : M+h ≤ N := by omega
  have total : ((N-(M+h):ℕ):ℝ) ≤ beta*((M+h:ℕ):ℝ) := by
    have x := CrossScale.doubles (M := M+h) (C := 1) g.scale inside (by rw [one_mul])
    rw [mul_one] at x
    exact x
  have pre : (p:ℝ) ≤ beta*((M+h:ℕ):ℝ) :=
    (Nat.cast_le.mpr (show p ≤ N-(M+h) by omega)).trans total
  have lower := ChebPlaces.surplus g.long pre
  have large : (100:ℝ) ≤ M := by exact_mod_cast g.large
  have cap := g.budget.trans (mul_le_mul_of_nonneg_right g.high (Nat.cast_nonneg M))
  have rate : beta ≤ 1 := by
    change CrossNumerics.lam - 1 ≤ 1
    linarith only [CrossNumerics.lam_bounds.2]
  have high := total.trans (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _))
  rw [Nat.cast_sub inside, Nat.cast_add] at high total
  rw [Nat.cast_add] at cap
  refine ⟨?_,by linarith only [total],by linarith only [cap],?_⟩
  · exact_mod_cast (show (N:ℝ) ≤ 3*(M:ℝ) by linarith only [high,cap,large])
  · exact_mod_cast (show (3:ℝ) ≤ h by linarith only [lower,large])

private theorem left_count (a i e k : ℕ) (v : List Bool) :
    cnt (digL a i k) (left i e k v) = cnt (a-i) ((seg v i e).take k) := by
  unfold left digL cnt
  rcases le_total (a-i) k with hi|hi
  · rw [min_eq_left hi]
  · have len : ((seg v i e).take k).length ≤ k := by rw [List.length_take]; omega
    rw [min_eq_right hi, List.drop_eq_nil_of_le len, List.drop_eq_nil_of_le (len.trans hi)]

theorem cover (g : ChebGroup.Group C ε V H N a M h p u) (hv : v ∈ V)
    (fixed : ChebGroup.Fixed V a h (M+p) v) :
    ∃ i ≤ 3*M, ∃ e ≤ 3*M, ∃ k ≤ 3*M, ∃ r ≤ 3*M, ∃ t ≤ 3*M,
      Slice V a h M p i e k r t v := by
  obtain ⟨i,e,eq,maxi,stop⟩ := fixed
  obtain ⟨width,_,_,gap⟩ := budget g hv
  have len := (g.len v hv).le.trans width
  obtain ⟨k,split,save⟩ := WideCut.select gap maxi len
  have ie := maxi.1
  have ev := maxi.2.1
  rw [← left_count] at save
  refine ⟨i,by omega,e,by omega,k,by omega,
    cnt (digL a i k) (left i e k v),?_,cnt (digR a i e k) (right i e k v),?_,
    ie,eq,split,maxi,stop,rfl,rfl,save⟩
  · refine (odds_le _ _).trans ?_
    rw [left,List.length_take]
    omega
  · refine (odds_le _ _).trans ?_
    rw [right,List.length_drop,seg,List.length_take]
    omega

end CollatzConjecture.ChebSlice

/-!
# A fixed window has a small class

Applying the two injective projections to the same class leaves the
exterior unchanged. Its two costs are identical. Only the costs of
the second components need to be averaged.
-/
namespace CollatzConjecture.ChebSlice
open Finset ChebFixed CrossLog WideOuter

private theorem pair {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    {T : Finset ι} {f : ι → α} {g : ι → β}
    (inj : (T : Set ι).InjOn (fun i => (f i,g i))) :
    (T.card:ℝ) ≤ ((T.image f).card:ℝ)*((T.image g).card:ℝ) := by
  have sub : (T.image fun i => (f i,g i)) ⊆ T.image f ×ˢ T.image g := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem f hi,mem_image_of_mem g hi⟩
  have b := card_le_card sub
  rw [card_image_of_injOn inj,card_product] at b
  exact_mod_cast b

variable {C ε : ℝ} {V U : Finset (List Bool)} {H N a M h p i e k r t : ℕ}
    {u : List Bool → ℤ}

theorem slice_count (g : ChebGroup.Group C ε V H N a M h p u)
    (sub : U ⊆ V) (all : ∀ w ∈ U, Slice V a h M p i e k r t w) :
    (U.card:ℝ) ≤ 27*(3*(M:ℝ)+1)*(3:ℝ)^(0.999*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have data := all w hw
  obtain ⟨_,cash,cap,_⟩ := budget g (sub hw)
  refine ChebFixed.fixed (u := r) (d := (k:ℝ)-digL a i k-r) (t := digL a i k)
    (v := t) (e := ((e-i-k:ℕ):ℝ)-digR a i e k-t) (f := digR a i e k) (a := a)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    cap cash ?_ ?_ ?_
  · convert data.save using 1
    ring
  · have first := pair (f := outer (M+p) i e)
      (g := fun w => (left i e k w,right i e k w)) (first_inj g sub all)
    have smaller : ((U.image fun w => (left i e k w,right i e k w)).card:ℝ) ≤
        ((U.image (left i e k)).card:ℝ) * ((U.image (right i e k)).card:ℝ) := by
      have hsub : (U.image fun w => (left i e k w,right i e k w)) ⊆
          U.image (left i e k) ×ˢ U.image (right i e k) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
      have b := card_le_card hsub
      rw [card_product] at b
      exact_mod_cast b
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    exact first.trans (mul_le_mul (exterior g sub all)
      (smaller.trans (marked_cost g sub all)) (by positivity) (by positivity))
  · rw [Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    have second := pair (f := outer (M+p) i e) (g := fun w => w.drop (M+p))
      (second_inj g sub all)
    exact second.trans (mul_le_mul (exterior g sub all) (tail_cost g sub)
      (by positivity) (by positivity))

end CollatzConjecture.ChebSlice

/-!
# Combining all fixed slices and all initial ends
-/
namespace CollatzConjecture.ChebTotal
open Finset ChebGroup ChebSlice

theorem cover {ι κ : Type*} {T : Finset ι} {K : Finset κ} {B : ℝ}
    (R : κ → ι → Prop) (hit : ∀ v ∈ T, ∃ k ∈ K, R k v)
    (count : ∀ k ∈ K, ∀ U ⊆ T, (∀ v ∈ U, R k v) → (U.card:ℝ) ≤ B) :
    (T.card:ℝ) ≤ K.card * B := by
  classical
  let part := fun k => T.filter (R k)
  have sub : T ⊆ K.biUnion part := by
    intro v hv
    obtain ⟨k,hk,r⟩ := hit v hv
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hv,r⟩⟩
  have total := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ k ∈ K, ((part k).card:ℝ) := by exact_mod_cast total
    _ ≤ ∑ _k ∈ K, B := sum_le_sum fun k hk =>
      count k hk (part k) (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {C ε P ρ : ℝ} {V U : Finset (List Bool)} {H N a M h p : ℕ}
    {u : List Bool → ℤ}

theorem fixed (g : Group C ε V H N a M h p u) (pl : ChebPlan.Plan C ε P ρ)
    (sub : U ⊆ V) (all : ∀ v ∈ U, Fixed V a h (M+p) v) :
    (U.card:ℝ) ≤ 27*(3*(M:ℝ)+1)^6*(3:ℝ)^(ρ*(M:ℝ)) := by
  let I := range (3*M+1)
  let K := I ×ˢ I ×ˢ I ×ˢ I ×ˢ I
  let R := fun (z : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    Slice V a h M p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hit : ∀ v ∈ U, ∃ z ∈ K, R z v := by
    intro v hv
    obtain ⟨i,hi,e,he,k,hk,r,hr,t,ht,s⟩ := ChebSlice.cover g (sub hv) (all v hv)
    refine ⟨(i,e,k,r,t),?_,s⟩
    simp only [K,I,mem_product,mem_range]
    omega
  have estimate : (U.card:ℝ) ≤ K.card*(27*(3*(M:ℝ)+1)*(3:ℝ)^(0.999*(M:ℝ))) := by
    apply cover R hit
    rintro ⟨i,e,k,r,t⟩ _ F hF hf
    exact slice_count g (hF.trans sub) (i:=i) (e:=e) (k:=k) (r:=r) (t:=t) hf
  refine estimate.trans ?_
  simp only [K,I,card_product,card_range]
  push_cast
  have inc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (mul_le_mul_of_nonneg_right pl.minimum (Nat.cast_nonneg M))
  calc
    _ = 27*(3*(M:ℝ)+1)^6*(3:ℝ)^(0.999*(M:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left inc (by positivity)

theorem long (g : Group C ε V H N a M h p u) (pl : ChebPlan.Plan C ε P ρ) (height : H = 4*M+82) (big : 10^9 ≤ M) :
    (V.card:ℝ) ≤ (27*(3*(M:ℝ)+1)^6 + 75*M*(3*M+1))*(3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have lo := fixed g pl (filter_subset _ _) (U := V.filter (Fixed V a h (M+p)))
    (fun _ hv => (mem_filter.mp hv).2)
  have hi := g.nonfixed pl height big (filter_subset _ _) (U := V.filter fun w => ¬ Fixed V a h (M+p) w)
    (fun _ hv => (mem_filter.mp hv).2)
  have size : (N:ℝ) ≤ 3*(M:ℝ)+1 := by
    exact_mod_cast (show N ≤ 3*M+1 by have := (budget g hw).1; omega)
  have hi' := hi.trans (mul_le_mul_of_nonneg_right size (by positivity))
  have sum := add_le_add lo hi'
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at sum
  exact sum.trans_eq (by ring)

end CollatzConjecture.ChebTotal

/-!
# All supported lifts through the excess ratio 1.36

The stopping and encoding lemmas are independent of the excess ratio.
The larger cap affects the padding budget and the long-prefix count.
For smaller M the polynomial factor covers all lifts in the full range.
-/
namespace CollatzConjecture.ChebAll

open WideData Finset ChebPlan

section Stop
open CrossLog RiseShadow WideStop

private theorem prepare_stop {C ε P ρ : ℝ} {M u : ℕ} (pl : Plan C ε P ρ)
    (large : 100 ≤ M) (paid : Supported C M u) :
    ∃ (a d x y : ℕ) (w : List Bool),
      d < 2^a ∧ x+1+d=2^(4*M+82+a)*u ∧ Run x w y ∧
      (w.count true:ℝ) ≤ C*M ∧ 1 < gain a w ∧
      (w.count true ≤ M → ((a+w.count false:ℕ):ℝ) ≤ beta*w.count true-ε*M) ∧
      (∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤ 2^(beta+ε*(M:ℝ))*2^(a+j)) := by
  obtain ⟨hu,_,m,mq,q,j,y,height,_,rise,price,hit,lo,hi⟩ := paid
  obtain ⟨v,path,odds⟩ := RiseCount.reversePath j y
  rw [hit] at path
  rw [← odds] at lo hi
  have large' : 1 ≤ M := by omega
  have bound : 2*(v.count true-q) ≤ 3*M := by
    have b := hi.trans (mul_le_mul_of_nonneg_right pl.high (Nat.cast_nonneg M))
    exact_mod_cast (show 2*((v.count true-q:ℕ):ℝ) ≤ 3*M by
      linarith only [b,Nat.cast_nonneg (α := ℝ) M])
  have fee := (ReferencePrice.excessPrice (r:=v.count true-q)
    height hu rise path (by omega) bound large').mp price
  obtain ⟨q',mq',x,b,t,_,rise',head,cnt,front,tail,tc,dc⟩ :=
    ReferenceCancel.cancel rise path (by omega)
  have reach := (transfer_cleared (m:=m) head (by rw [cnt];exact rise')).mp front
  have eq : x+1+RiseShadow.dist b = 2^(4*M+82+b.count false)*u := by
    rw [reach.2,height,add_comm (4*M+82),pow_add 2 (b.count false),mul_assoc]
  have nice : 1 < gain (b.count false) t := by
    rw [gain,lt_div_iff₀ (by positivity),one_mul]
    have pow : (2:ℕ)^(b.count false+t.length) < 3^t.count true := by
      have len : b.count false+t.length = v.count true-q+v.count false := by
        have := List.count_true_add_count_false t
        omega
      rw [len,tc]
      have positive : 0 < (2:ℕ)^(v.count true-q+v.count false) := by positivity
      omega
    exact_mod_cast pow
  obtain ⟨w,z,run,le,f,early,cap⟩ := WideStop.stop pl.positive tail (by omega : M < t.count true) nice
  refine ⟨b.count false,_,x,z,w,reach.1.bound,eq,run,?_,f,early,cap⟩
  exact le_trans (by exact_mod_cast (le.trans_eq tc)) hi

private theorem pad_size {M r : ℕ} (cap : (r:ℝ) ≤ 1.36*M) : WidePad.size r ≤ 3*M := by
  have bound : 2*r ≤ 3*M := by
    have h : 2*(r:ℝ) ≤ 3*M := by linarith only [cap, Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast h
  apply le_trans _ bound
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^(WidePad.size r) ≤ 3^r := Nat.pow_log_le_self 2 (by positivity)
    _ ≤ (2^2)^r := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*r) := (pow_mul ..).symm

open CrossWord

/-- Pad the paid run and mark the prefix through its M-th ordinary odd.
The prefix parameter p counts both the artificial digits and the doubles
in this ordinary prefix. -/
private theorem make_late {C ε : ℝ} {M a u d x y : ℕ} {w : List Bool}
    (pos : 0 < u) (lt : u < 3^M) (hd : d < 2^a)
    (eq : x+1+d = 2^(4*M+82+a)*u) (run : RiseShadow.Run x w y)
    (more : M < w.count true) (bound : (w.count true:ℝ) ≤ C*M) (high : C ≤ 1.36)
    (paid : 1 < WideStop.gain a w)
    (cap : ∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤
      2^(CrossLog.beta+ε*(M:ℝ))*2^(a+j)) :
    ∃ h ≤ 3*M, ∃ p ≤ 3*M, a ≤ 3*M ∧ Late C ε M h p a u := by
  obtain ⟨h, hr⟩ := Nat.exists_eq_add_of_le more.le
  rw [hr] at bound
  have small := pad_size (bound.trans (mul_le_mul_of_nonneg_right high
    (Nat.cast_nonneg M)))
  rw [WideStop.gain, lt_div_iff₀ (by positivity), one_mul, hr] at paid
  obtain ⟨v, z, path, odds, size, limits⟩ := WidePad.pad run hr paid cap
  obtain ⟨D, len, _, legal⟩ := WideEncode.encode path eq hd
  obtain ⟨s, t, _, split, mark, _, _⟩ := RiseCount.split_run path
    (show M ≤ v.count true by omega)
  have digits : (D ++ v).drop a = v := by rw [← len, List.drop_left]
  have width : M + (a+s.count false) = (D ++ s).length := by
    rw [List.length_append, len, ← List.count_true_add_count_false s, mark]
    omega
  have fits : M + (a+s.count false) ≤ WidePad.size (M+h) := by
    rw [width, ← size, split, List.length_append, List.length_append, len]
    omega
  have total : v.count true ≤ v.length := List.count_le_length
  refine ⟨h, by omega, a+s.count false, by omega, by omega, pos, lt, by omega,
    bound, by omega, fits, D ++ v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, len, size]
  · rw [cnt, digits, odds]
  · rw [cnt, split, ← List.append_assoc, width, List.take_left,
      ← len, List.drop_left, mark]
  · rw [List.length_append, len, Nat.add_sub_cancel_left, ← odds]
    exact legal
  · rw [digits]
    exact limits

end Stop

variable {C ε P ρ : ℝ} {M u : ℕ} {U : Finset ℕ}

/-- The early-count lemma uses only ε and ρ. The old row remains admissible
at the smaller threshold and larger rate, independently of the late cap. -/
private theorem early_plan (pl : Plan C ε P ρ) : CrossPlan.Plan 1.35 ε 0.50175 ρ := by
  have row := CrossRow.row
  refine ⟨row.low, row.high, pl.positive, pl.minimum, pl.early, row.bias, row.strict,
    row.tail, row.constant, ?_⟩
  rw [pl.gain_eq, pl.rate_eq]
  have ha : 0 < CrossLog.alpha :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  linarith only [row.rate, ha]

private theorem classify (pl : Plan C ε P ρ) (hm : 100 ≤ M)
    (paid : Supported C M u) :
    (∃ r ≤ 3*M, ∃ b ≤ 3*M, ∃ a ≤ 3*M, Early ε M r b a u) ∨
    (∃ h ≤ 3*M, ∃ p ≤ 3*M, ∃ a ≤ 3*M, Late C ε M h p a u) := by
  obtain ⟨a,d,x,y,w,hd,eq,path,paid',high,early,cap⟩ := prepare_stop pl hm paid
  rcases le_or_gt (w.count true) M with low|more
  · have b := early_size low high
    exact Or.inl ⟨_,by omega,_,b,a,by omega,paid.2.1,low,by omega,early low,w,d,x,y,
      rfl,by omega,hd,eq,path⟩
  · obtain ⟨h,hh,p,hp,ha,late⟩ := make_late paid.1 paid.2.1 hd eq path more paid' pl.high high cap
    exact Or.inr ⟨h,hh,p,hp,a,ha,late⟩

private theorem triple {B : ℝ} {T : Finset ℕ} (A : ℕ → ℕ → ℕ → ℕ → Prop)
    (hit : ∀ v ∈ T, ∃ r ≤ 3*M, ∃ b ≤ 3*M, ∃ a ≤ 3*M, A r b a v)
    (count : ∀ r b a, ∀ W : Finset ℕ, (∀ v ∈ W, A r b a v) → (W.card:ℝ) ≤ B) :
    (T.card:ℝ) ≤ (3*(M:ℝ)+1)^3 * B := by
  let I := range (3*M+1)
  let K := I ×ˢ I ×ˢ I
  let R := fun z : ℕ × ℕ × ℕ => A z.1 z.2.1 z.2.2
  have cover : ∀ v ∈ T, ∃ k ∈ K, R k v := by
    intro v hv
    obtain ⟨r,hr,b,hb,a,ha,mem⟩ := hit v hv
    exact ⟨(r,b,a),by simp only [K,I,mem_product,mem_range]; omega,mem⟩
  have size : (K.card:ℝ) = (3*(M:ℝ)+1)^3 := by
    simp only [K,I,card_product,card_range]
    push_cast
    ring
  rw [← size]
  exact WideTotal.cover R cover (fun k _ W _ hw => count k.1 k.2.1 k.2.2 W hw)

private theorem polynomial (m : ℝ) (hm : 0 ≤ m) :
    (3*m+1)^3 + (3*m+1)^3*(1+27*(3*m+1)^6+75*m*(3*m+1)) ≤
      100*(3*m+1)^9 := by
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Split below the determinant threshold, spending at most one power
of three up to 10^7 and at most one hundred powers thereafter. -/
theorem small_height (hm : M < 10^9) :
    (3:ℝ)^M ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(0.9999999*(M:ℝ)) := by
  have step (n : ℕ) (exp : (M:ℝ) ≤ n + 0.9999999*M)
      (pref : (3:ℝ)^n ≤ 100*(3*(M:ℝ)+1)^9) :
      (3:ℝ)^M ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(0.9999999*(M:ℝ)) := by
    have power := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) exp
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ)<3), Real.rpow_natCast] at power
    exact power.trans (mul_le_mul_of_nonneg_right pref (by positivity))
  rcases le_or_gt M (10^7) with low | high
  · refine step 1 ?_ ?_
    · have hl : (M:ℝ) ≤ 10^7 := by exact_mod_cast low
      norm_num
      linarith only [hl]
    · have h := one_le_pow₀ (show (1:ℝ) ≤ 3*M+1 by simp) (n:=9)
      linarith only [h]
  · refine step 100 ?_ ?_
    · have hu : (M:ℝ) < 10^9 := by exact_mod_cast hm
      norm_num
      linarith only [hu]
    · have hl : (10:ℝ)^7 < M := by exact_mod_cast high
      have h : (3:ℝ)^15 ≤ 3*M+1 := by linarith only [hl]
      calc
        (3:ℝ)^100 ≤ 3^(15*9:ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
        _ = ((3:ℝ)^15)^9 := pow_mul _ _ _
        _ ≤ (3*(M:ℝ)+1)^9 := pow_le_pow_left₀ (by positivity) h _
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

section LateCount

open CrossLog CrossWord

variable {h p a : ℕ}

/-- The h remaining odd steps require at least h positions after the prefix. -/
private theorem late_gap {v : List Bool} (hm : 100 ≤ M) (long : 0.6405*(M:ℝ) < p)
    (full : M+p ≤ WidePad.size (M+h)) (len : v.length = WidePad.size (M+h))
    (odds : cnt a v = M+h) (cut : cnt a (v.take (M+p)) = M) : 2 ≤ h := by
  have whole := cnt_append a (v.take (M+p)) (v.drop (M+p))
  rw [List.take_append_drop, odds, cut] at whole
  have suffix : cnt (a-(v.take (M+p)).length) (v.drop (M+p)) ≤
      (v.drop (M+p)).length := by
    unfold cnt
    exact List.count_le_length.trans (by rw [List.length_drop]; omega)
  rw [List.length_drop,len] at suffix
  have inside : M+h ≤ WidePad.size (M+h) := by omega
  have bound := CrossScale.doubles (C := 1) (M := M+h)
    (WidePad.scale (M+h)).1 inside (by rw [one_mul])
  rw [mul_one] at bound
  exact WidePlaces.gap hm long ((Nat.cast_le.mpr
    (show p ≤ WidePad.size (M+h) - (M+h) by omega)).trans bound)

private theorem late_card (pl : Plan C ε P ρ) (big : 10^9 ≤ M)
    (all : ∀ u ∈ U, Late C ε M h p a u) :
    (U.card:ℝ) ≤ (1 + 27*(3*(M:ℝ)+1)^6 + 75*M*(3*M+1))*(3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  have hm : 100 ≤ M := by omega
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀,hu₀⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨_,_,_,budget,ap,full,_⟩ := all u₀ hu₀
  choose! v spec using fun i hi => (all i hi).2.2.2.2.2.2
  have small (i : ℕ) (hi : i ∈ U) : 0 < (i:ℤ) ∧ (i:ℤ) < 3^M :=
    ⟨by exact_mod_cast (all i hi).1, by exact_mod_cast (all i hi).2.1⟩
  have space (i : ℕ) (hi : i ∈ U) : M+p ≤ (v i).length :=
    full.trans_eq (spec i hi).1.symm
  have pref : (U : Set ℕ).InjOn (fun i => (v i).take (M+p)) := by
    intro i hi j hj eq
    have l := spec i hi
    have r := spec j hj
    have same := CrossUnique.lift (l.1.trans r.1.symm) (space i hi)
      (small i hi).1 (small i hi).2 (small j hj).1 (small j hj).2
      l.2.2.2.1 r.2.2.2.1 l.2.2.1 eq
    exact_mod_cast same
  rw [add_assoc 1]
  rcases le_or_gt (p:ℝ) (0.6405*(M:ℝ)) with short | long
  · have false_le (i : ℕ) (hi : i ∈ U) : ((v i).take (M+p)).count false ≤ p := by
      have sum := List.count_true_add_count_false ((v i).take (M+p))
      rw [List.length_take_of_le (space i hi)] at sum
      have odds := congrArg (List.count true) (List.take_append_drop a ((v i).take (M+p)))
      rw [List.count_append] at odds
      have cut := (spec i hi).2.2.1
      unfold cnt at cut
      omega
    have est := CrossShort.short pref
      (fun i hi => List.length_take_of_le (space i hi)) false_le short
    refine est.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (mul_le_mul_of_nonneg_right pl.minimum (Nat.cast_nonneg M))).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · have inj : (U : Set ℕ).InjOn v := by
      intro i hi j hj eq
      exact pref hi hj (congrArg (List.take (M+p)) eq)
    let back := fun w => Int.ofNat (Function.invFunOn v (U : Set ℕ) w)
    have recover (i : ℕ) (hi : i ∈ U) : back (v i) = (i:ℤ) :=
      congrArg (fun j : ℕ => (j:ℤ)) (inj.leftInvOn_invFunOn hi)
    obtain ⟨len,odds,cut,_⟩ := spec u₀ hu₀
    have gap := late_gap hm long full len odds cut
    have g : ChebGroup.Group C ε (U.image v) (4*M+82) (WidePad.size (M+h)) a M h p back := by
      refine ⟨hm,pl.high,gap,budget,(WidePad.scale _).1,(WidePad.scale _).2,long,ap,full,
        ?_,?_,?_,?_,?_,?_,?_⟩
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).2.1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).2.2.1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        rw [recover i hi]
        exact small i hi
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        rw [recover i hi]
        exact (spec i hi).2.2.2.1
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        exact (spec i hi).2.2.2.2
      · intro w hw z hz eq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        rw [recover i hi,recover j hj] at eq
        exact congrArg v (by exact_mod_cast eq : i = j)
    have est := ChebTotal.long g pl rfl big
    rw [card_image_of_injOn inj] at est
    exact est.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))

end LateCount

theorem general (pl : Plan C ε P ρ) (all : ∀ u ∈ U, Supported C M u) :
    (U.card:ℝ) ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(ρ*(M:ℝ)) := by
  classical
  by_cases big : 10^9 ≤ M
  · have hm : 100 ≤ M := by omega
    let first := fun u => ∃ r ≤ 3*M, ∃ b ≤ 3*M, ∃ a ≤ 3*M, Early ε M r b a u
    have small_part := triple (M:=M) (T:=U.filter first) (B:=(3:ℝ)^(ρ*(M:ℝ)))
      (Early ε M) (fun _ hu => (mem_filter.mp hu).2)
      (fun _ _ _ _ h => WideData.small (early_plan pl) h)
    have big_part := triple (M:=M) (T:=U.filter fun x => ¬ first x)
      (B:=(1+27*(3*(M:ℝ)+1)^6+75*M*(3*M+1))*(3:ℝ)^(ρ*(M:ℝ))) (Late C ε M)
      (fun _ hu => (classify pl hm (all _ (mem_filter.mp hu).1)).resolve_left (mem_filter.mp hu).2)
      (fun _ _ _ _ h => late_card pl big h)
    have both := add_le_add small_part big_part
    rw [← Nat.cast_add,card_filter_add_card_filter_not,← mul_assoc,← add_mul] at both
    exact both.trans (mul_le_mul_of_nonneg_right (polynomial _ (Nat.cast_nonneg M)) (by positivity))
  · have sub : U ⊆ range (3^M) := fun u hu => mem_range.mpr (all u hu).2.1
    have le := card_le_card sub
    rw [card_range] at le
    rw [pl.rate_eq]
    exact (show (U.card:ℝ) ≤ (3:ℝ)^M by exact_mod_cast le).trans
      (small_height (lt_of_not_ge big))

theorem at_136 (all : ∀ u ∈ U, Supported 1.36 M u) :
    (U.card:ℝ) ≤ 100*(3*(M:ℝ)+1)^9*(3:ℝ)^(0.9999999*(M:ℝ)) :=
  general ChebPlan.tuned all

end CollatzConjecture.ChebAll
