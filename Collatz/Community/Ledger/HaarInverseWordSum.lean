import Mathlib

/-! # The p-moment bound on inverse words (n-89277aaf97, first slice of lean-5f39031e3820)

An inverse word is a list of letters `D` (`false`, `x ↦ 2x`) and `I` (`true`,
`x ↦ (2x-1)/3`). A word with `a` letters and `b` letters `I` has slope
`σ = 2^a / 3^b` (`slope_eq`); for a Haar-uniform ternary input it is legal with
probability `3^(-b)` (`legal_eq`).

`word_moment_bound`: for `p ≥ 0`, `X ≥ 0` and `λ_p = (1 + 3^(p-1)) / 2^p < 1`,
the legality weights of ANY finite set of distinct inverse words of slope at
most `X` sum to at most `X^p / (1 - λ_p)`. This is the word-sum estimate of
n-89277aaf97 ("replace the indicator by `(X/σ)^p` and sum by length"), with no
measure theory. The measure model on `17 + 243ℤ₃`, the two early charts and
both tails of that note are not formalized here.
-/

namespace CollatzConjecture.HaarInverseWordSum
open Finset

noncomputable section

/-- Slope of an inverse word: `D` doubles, `I` multiplies by `2/3`. -/
def slope : List Bool → ℝ
  | [] => 1
  | false :: t => 2 * slope t
  | true :: t => 2 / 3 * slope t

/-- Legality weight of an inverse word: each `I` costs a factor `1/3`. -/
def legal : List Bool → ℝ
  | [] => 1
  | false :: t => legal t
  | true :: t => legal t / 3

/-- Letter-by-letter weight with factor `a` per `D` and `c` per `I`. -/
def wt (a c : ℝ) : List Bool → ℝ
  | [] => 1
  | false :: t => a * wt a c t
  | true :: t => c * wt a c t

/-- Partial geometric sums `1 + l + ... + l^N`, written recursively. -/
def geo (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + l * geo l n

theorem slope_pos : ∀ w, 0 < slope w
  | [] => by simp [slope]
  | false :: t => by
      simp only [slope]
      exact mul_pos (by norm_num) (slope_pos t)
  | true :: t => by
      simp only [slope]
      exact mul_pos (by norm_num) (slope_pos t)

theorem legal_nonneg : ∀ w, 0 ≤ legal w
  | [] => by simp [legal]
  | false :: t => by
      simp only [legal]
      exact legal_nonneg t
  | true :: t => by
      simp only [legal]
      exact div_nonneg (legal_nonneg t) (by norm_num)

theorem wt_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : ∀ w, 0 ≤ wt a c w
  | [] => by simp [wt]
  | false :: t => by
      simp only [wt]
      exact mul_nonneg ha (wt_nonneg ha hc t)
  | true :: t => by
      simp only [wt]
      exact mul_nonneg hc (wt_nonneg ha hc t)

/-- Closed form of the slope: `2^(length) / 3^(number of I)`. -/
theorem slope_eq : ∀ w, slope w = 2 ^ w.length / 3 ^ w.count true
  | [] => by simp [slope]
  | b :: t => by
      have h := slope_eq t
      cases b <;> simp [slope, h, List.count_cons, pow_succ] <;> ring

/-- Closed form of the legality weight: `3^(-(number of I))`. -/
theorem legal_eq : ∀ w, legal w = ((3 : ℝ) ^ w.count true)⁻¹
  | [] => by simp [legal]
  | b :: t => by
      have h := legal_eq t
      cases b <;> simp [legal, h, List.count_cons, pow_succ] <;> ring

/-- `legal w / slope w ^ p` factors letter by letter. -/
theorem legal_div_rpow (p : ℝ) :
    ∀ w, legal w / slope w ^ p = wt ((2 : ℝ) ^ p)⁻¹ ((3 : ℝ) ^ (p - 1) / 2 ^ p) w
  | [] => by simp [legal, slope, wt]
  | false :: t => by
      have h := legal_div_rpow p t
      simp only [legal, slope, wt]
      rw [← h, Real.mul_rpow (by norm_num) (slope_pos t).le]
      ring
  | true :: t => by
      have h := legal_div_rpow p t
      simp only [legal, slope, wt]
      rw [← h, Real.mul_rpow (by norm_num) (slope_pos t).le,
        Real.div_rpow (by norm_num) (by norm_num), Real.rpow_sub_one (by norm_num)]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

/-- Summing `wt` over any finite set of words of length at most `N`. -/
theorem sum_wt_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∀ (N : ℕ) (W : Finset (List Bool)), (∀ w ∈ W, w.length ≤ N) →
      ∑ w ∈ W, wt a c w ≤ geo (a + c) N
  | 0, W, hW => by
      have hsub : W ⊆ {[]} := by
        intro w hw
        have := hW w hw
        rcases w with _ | ⟨x, t⟩
        · simp
        · simp at this
      calc ∑ w ∈ W, wt a c w ≤ ∑ w ∈ ({[]} : Finset (List Bool)), wt a c w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun w _ _ => wt_nonneg ha hc w)
        _ = geo (a + c) 0 := by simp [wt, geo]
  | N + 1, W, hW => by
      classical
      have hTlen : ∀ t ∈ W.image List.tail, t.length ≤ N := by
        intro t ht
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
        have := hW w hw
        rw [List.length_tail]
        omega
      have ih := sum_wt_le ha hc N (W.image List.tail) hTlen
      have hsub : W ⊆ insert [] ((W.image List.tail).image (List.cons false) ∪ (W.image List.tail).image (List.cons true)) := by
        intro w hw
        rcases w with _ | ⟨x, t⟩
        · exact Finset.mem_insert_self _ _
        · have htT : t ∈ W.image List.tail := Finset.mem_image.mpr ⟨x :: t, hw, rfl⟩
          apply Finset.mem_insert_of_mem
          cases x
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, htT, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, htT, rfl⟩)
      have hnot : ([] : List Bool) ∉ (W.image List.tail).image (List.cons false) ∪ (W.image List.tail).image (List.cons true) := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
          simp at ht
        · obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
          simp at ht
      have hdisj : Disjoint ((W.image List.tail).image (List.cons false)) ((W.image List.tail).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro w hU hV
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hV
        simp at hs
      have hUsum : ∑ w ∈ (W.image List.tail).image (List.cons false), wt a c w = a * ∑ t ∈ W.image List.tail, wt a c t := by
        rw [Finset.sum_image (fun x _ y _ h => List.cons_injective h), Finset.mul_sum]
        simp only [wt]
      have hVsum : ∑ w ∈ (W.image List.tail).image (List.cons true), wt a c w = c * ∑ t ∈ W.image List.tail, wt a c t := by
        rw [Finset.sum_image (fun x _ y _ h => List.cons_injective h), Finset.mul_sum]
        simp only [wt]
      have hT0 : 0 ≤ ∑ t ∈ W.image List.tail, wt a c t :=
        Finset.sum_nonneg (fun t _ => wt_nonneg ha hc t)
      calc ∑ w ∈ W, wt a c w ≤ ∑ w ∈ insert [] ((W.image List.tail).image (List.cons false) ∪ (W.image List.tail).image (List.cons true)), wt a c w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun w _ _ => wt_nonneg ha hc w)
        _ = 1 + (a * ∑ t ∈ W.image List.tail, wt a c t + c * ∑ t ∈ W.image List.tail, wt a c t) := by
            simp only [Finset.sum_insert hnot, Finset.sum_union hdisj, hUsum, hVsum, wt]
        _ ≤ geo (a + c) (N + 1) := by
            simp only [geo]
            nlinarith [mul_le_mul_of_nonneg_left ih ha, mul_le_mul_of_nonneg_left ih hc]

theorem geo_le {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 1) : ∀ N, geo l N ≤ 1 / (1 - l)
  | 0 => by
      simp only [geo]
      rw [le_div_iff₀ (by linarith)]
      linarith
  | N + 1 => by
      have ih := geo_le h0 h1 N
      have hpos : 0 < 1 - l := by linarith
      have e : (1 - l) * (1 / (1 - l)) = 1 := mul_one_div_cancel (ne_of_gt hpos)
      simp only [geo]
      nlinarith [mul_le_mul_of_nonneg_left ih h0]

/-- **The p-moment word bound.** Any finite set of distinct inverse words of
slope at most `X` has total legality weight at most `X^p / (1 - λ_p)`, where
`λ_p = (1 + 3^(p-1)) / 2^p < 1`. -/
theorem word_moment_bound (p X : ℝ) (hp : 0 ≤ p) (hX : 0 ≤ X)
    (hl : (1 + (3 : ℝ) ^ (p - 1)) / 2 ^ p < 1) (W : Finset (List Bool))
    (hW : ∀ w ∈ W, slope w ≤ X) :
    ∑ w ∈ W, legal w ≤ X ^ p / (1 - (1 + (3 : ℝ) ^ (p - 1)) / 2 ^ p) := by
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have h3 : (0 : ℝ) < 3 ^ (p - 1) := by positivity
  have ha : 0 ≤ ((2 : ℝ) ^ p)⁻¹ := (inv_pos.mpr h2).le
  have hc : 0 ≤ (3 : ℝ) ^ (p - 1) / 2 ^ p := (div_pos h3 h2).le
  have hac : ((2 : ℝ) ^ p)⁻¹ + (3 : ℝ) ^ (p - 1) / 2 ^ p
      = (1 + (3 : ℝ) ^ (p - 1)) / 2 ^ p := by ring
  have hXp : 0 ≤ X ^ p := Real.rpow_nonneg hX p
  have point : ∀ w ∈ W,
      legal w ≤ X ^ p * wt ((2 : ℝ) ^ p)⁻¹ ((3 : ℝ) ^ (p - 1) / 2 ^ p) w := by
    intro w hw
    have hs := slope_pos w
    have h1 : 1 ≤ X / slope w := (one_le_div hs).mpr (hW w hw)
    have hge : 1 ≤ (X / slope w) ^ p := Real.one_le_rpow h1 hp
    rw [← legal_div_rpow p w]
    calc legal w = legal w * 1 := (mul_one _).symm
      _ ≤ legal w * (X / slope w) ^ p :=
          mul_le_mul_of_nonneg_left hge (legal_nonneg w)
      _ = X ^ p * (legal w / slope w ^ p) := by
          rw [Real.div_rpow hX hs.le]
          ring
  have hlen : ∀ w ∈ W, w.length ≤ W.sup List.length := fun w hw => Finset.le_sup hw
  have hsum := sum_wt_le ha hc (W.sup List.length) W hlen
  have hgeo := geo_le (l := ((2 : ℝ) ^ p)⁻¹ + (3 : ℝ) ^ (p - 1) / 2 ^ p)
    (by linarith) (by rw [hac]; exact hl) (W.sup List.length)
  have hfin := hsum.trans hgeo
  rw [hac] at hfin
  calc ∑ w ∈ W, legal w
        ≤ ∑ w ∈ W, X ^ p * wt ((2 : ℝ) ^ p)⁻¹ ((3 : ℝ) ^ (p - 1) / 2 ^ p) w :=
          Finset.sum_le_sum point
    _ = X ^ p * ∑ w ∈ W, wt ((2 : ℝ) ^ p)⁻¹ ((3 : ℝ) ^ (p - 1) / 2 ^ p) w := by
          rw [Finset.mul_sum]
    _ ≤ X ^ p * (1 / (1 - (1 + (3 : ℝ) ^ (p - 1)) / 2 ^ p)) :=
          mul_le_mul_of_nonneg_left hfin hXp
    _ = X ^ p / (1 - (1 + (3 : ℝ) ^ (p - 1)) / 2 ^ p) := by ring


end

/-! ## Verifier constants of `haar_refined.py` (n-8a97228c61, statements of n-a8c268c199)

Every bound is reduced to one inequality between natural numbers, checked by
`norm_num`; no big numeral enters `linarith`. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 1000

theorem rpow_pow_eq {x a : ℝ} (hx : 0 ≤ x) (k m : ℕ) (h : a * k = m) :
    (x ^ a) ^ k = x ^ m := by
  rw [← Real.rpow_mul_natCast hx, h, Real.rpow_natCast]

theorem three_rpow_4950 : (3 : ℝ) ^ ((49 : ℝ) / 50) < 293481 / 100000 := by
  have hN : (3 ^ 49 * 100000 ^ 50 : ℕ) < 293481 ^ 50 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 50 (by norm_num)
  rw [rpow_pow_eq (by norm_num) 50 49 (by norm_num), div_pow, lt_div_iff₀ (by positivity)]
  exact_mod_cast hN

theorem two_rpow_9950 : (394490 / 100000 : ℝ) < (2 : ℝ) ^ ((99 : ℝ) / 50) := by
  have hN : (394490 ^ 50 : ℕ) < 2 ^ 99 * 100000 ^ 50 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 50 (Real.rpow_nonneg (by norm_num) _)
  rw [rpow_pow_eq (by norm_num) 50 99 (by norm_num), div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast hN

/-- `λ_{99/50} < 399/400`. -/
theorem lam_9950_lt : (1 + (3 : ℝ) ^ ((99 : ℝ) / 50 - 1)) / 2 ^ ((99 : ℝ) / 50) < 399 / 400 := by
  have e : (99 : ℝ) / 50 - 1 = 49 / 50 := by norm_num
  rw [e]
  have a := three_rpow_4950
  have b := two_rpow_9950
  have hb : (0 : ℝ) < 2 ^ ((99 : ℝ) / 50) := by positivity
  rw [div_lt_iff₀ hb]
  linarith

/-- `1 / (1 - λ_{99/50}) < 400`. -/
theorem resolvent_9950 : 1 / (1 - (1 + (3 : ℝ) ^ ((99 : ℝ) / 50 - 1)) / 2 ^ ((99 : ℝ) / 50)) < 400 := by
  have h := lam_9950_lt
  have hp : 0 < 1 - (1 + (3 : ℝ) ^ ((99 : ℝ) / 50 - 1)) / 2 ^ ((99 : ℝ) / 50) := by linarith
  rw [div_lt_iff₀ hp]
  linarith

/-- `2^(4/5) (2/3)^(99/50) < 781/1000`. -/
theorem late_base_one : (2 : ℝ) ^ ((4 : ℝ) / 5) * (2 / 3) ^ ((99 : ℝ) / 50) < 781 / 1000 := by
  have hN : (2 ^ 200 * 2 ^ 495 * 1000 ^ 250 : ℕ) < 781 ^ 250 * 3 ^ 495 := by norm_num
  apply lt_of_pow_lt_pow_left₀ 250 (by norm_num)
  rw [mul_pow, rpow_pow_eq (by norm_num) 250 200 (by norm_num),
    rpow_pow_eq (by norm_num) 250 495 (by norm_num)]
  have e : (2 : ℝ) ^ 200 * (2 / 3) ^ 495 = (2 ^ 200 * 2 ^ 495) / 3 ^ 495 := by
    rw [div_pow]; ring
  rw [e, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hN

/-- `3 (2/3)^(99/50) (1/2)^(98/125) < 781/1000`. -/
theorem late_base_two :
    3 * (2 / 3 : ℝ) ^ ((99 : ℝ) / 50) * (1 / 2) ^ ((98 : ℝ) / 125) < 781 / 1000 := by
  have hN : (3 ^ 250 * 2 ^ 495 * 1000 ^ 250 : ℕ) < 781 ^ 250 * (3 ^ 495 * 2 ^ 196) := by
    norm_num
  apply lt_of_pow_lt_pow_left₀ 250 (by norm_num)
  rw [mul_pow, mul_pow, rpow_pow_eq (by norm_num) 250 495 (by norm_num),
    rpow_pow_eq (by norm_num) 250 196 (by norm_num)]
  have e : (3 : ℝ) ^ 250 * (2 / 3) ^ 495 * (1 / 2) ^ 196
      = (3 ^ 250 * 2 ^ 495) / (3 ^ 495 * 2 ^ 196) := by
    rw [div_pow, div_pow, one_pow]; ring
  rw [e, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hN

/-- `40 · 400 · 243 · (781/1000)^80 < 10042 · 10^(-6)`. -/
theorem late_constant : 40 * 400 * 243 * (781 / 1000 : ℝ) ^ 80 < 10042 / 1000000 := by
  have hN : (40 * 400 * 243 * 781 ^ 80 * 1000000 : ℕ) < 10042 * 1000 ^ 80 := by norm_num
  have e : 40 * 400 * 243 * (781 / 1000 : ℝ) ^ 80 = (40 * 400 * 243 * 781 ^ 80) / 1000 ^ 80 := by
    rw [div_pow]; ring
  rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast hN

/-! ## The early-chart exponent p = 3/2 -/

/-- `λ_{3/2} = (1 + 3^(1/2)) / 2^(3/2)` written with square roots. -/
theorem lam_three_halves_eq :
    (1 + (3 : ℝ) ^ ((3 : ℝ) / 2 - 1)) / 2 ^ ((3 : ℝ) / 2) = (1 + √3) / (2 * √2) := by
  have h1 : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow 2]
  rw [h1, h2, Real.sqrt_eq_rpow 3]

/-- The early-chart exponent of n-89277aaf97: `λ_{3/2} < 1` and
`1 / (1 - λ_{3/2}) < 100/3`. -/
theorem lam_three_halves_bounds :
    (1 + (3 : ℝ) ^ ((3 : ℝ) / 2 - 1)) / 2 ^ ((3 : ℝ) / 2) < 1 ∧
      1 / (1 - (1 + (3 : ℝ) ^ ((3 : ℝ) / 2 - 1)) / 2 ^ ((3 : ℝ) / 2)) < 100 / 3 := by
  rw [lam_three_halves_eq]
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have p2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  -- numeric brackets: 1.732 < √3 < 1.7321 and 1.4142 < √2 < 1.4143
  have u3 : √3 < 17321 / 10000 := by nlinarith [s3, p3]
  have l2 : 14142 / 10000 < √2 := by nlinarith [s2, p2]
  have hd : 0 < 2 * √2 := by linarith
  have key : (1 + √3) / (2 * √2) < 9661 / 10000 := by
    rw [div_lt_iff₀ hd]
    nlinarith
  refine ⟨by linarith, ?_⟩
  have hpos : 0 < 1 - (1 + √3) / (2 * √2) := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith





/-! ## Legality of an inverse word is one residue class (slice of lean-5f39031e3820)

`run w x` applies the inverse word `w` (head first) to the integer `x`:
`D` (`false`) sends `x ↦ 2x`; `I` (`true`) is defined only when `x ≡ 2 (mod 3)`
and then sends `x ↦ (2x-1)/3` (written `2*(x/3)+1`, equal by `step_I`).

`legal_class`: for every word `w` the inputs on which `w` is defined are exactly
one residue class modulo `3^(number of I in w)`. Hence in any range of
`3^M` consecutive integers (`M ≥ #I`) the legal inputs are a `3^(-#I)` share,
which is the `legal` weight of the word-sum bound (`legal_eq`).
-/


/-- Apply an inverse word to an integer; `none` once a letter `I` is illegal. -/
def run : List Bool → ℤ → Option ℤ
  | [], x => some x
  | false :: t, x => run t (2 * x)
  | true :: t, x => if x % 3 = 2 then run t (2 * (x / 3) + 1) else none

theorem step_I (x : ℤ) (h : x % 3 = 2) : 2 * (x / 3) + 1 = (2 * x - 1) / 3 := by
  omega

theorem half_dvd (M u c y : ℤ) (hu : 2 * u = M + 1) :
    M ∣ 2 * y - c ↔ M ∣ y - u * c := by
  constructor
  · intro h
    have e : y - u * c = u * (2 * y - c) - M * y := by linear_combination (-y) * hu
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h u) (dvd_mul_right M y)
  · intro h
    have e : 2 * y - c = 2 * (y - u * c) + M * c := by linear_combination c * hu
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h 2) (dvd_mul_right M c)

/-- **Legality is one residue class.** The inputs on which an inverse word is
defined are exactly one class modulo `3^(number of I)`. -/
theorem legal_class : ∀ w : List Bool, ∃ r : ℤ, ∀ x : ℤ,
    (run w x).isSome = true ↔ (3 : ℤ) ^ w.count true ∣ x - r
  | [] => ⟨0, fun x => by simp [run]⟩
  | false :: t => by
      obtain ⟨r, hr⟩ := legal_class t
      obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ t.count true) := Odd.pow ⟨1, by norm_num⟩
      refine ⟨(k + 1) * r, fun x => ?_⟩
      have hc : (false :: t).count true = t.count true := by simp
      rw [hc]
      simp only [run]
      rw [hr]
      exact half_dvd _ _ _ _ (by rw [hk]; ring)
  | true :: t => by
      obtain ⟨r, hr⟩ := legal_class t
      obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ t.count true) := Odd.pow ⟨1, by norm_num⟩
      refine ⟨3 * ((k + 1) * (r - 1)) + 2, fun x => ?_⟩
      have hc : (true :: t).count true = t.count true + 1 := by simp
      have hu : 2 * (k + 1) = (3 : ℤ) ^ t.count true + 1 := by rw [hk]; ring
      have key := half_dvd ((3 : ℤ) ^ t.count true) (k + 1) (r - 1) (x / 3) hu
      rw [hc, pow_succ]
      simp only [run]
      generalize (k + 1) * (r - 1) = s at key ⊢
      split_ifs with h
      · rw [hr]
        have e1 : 2 * (x / 3) + 1 - r = 2 * (x / 3) - (r - 1) := by ring
        have e2 : x - (3 * s + 2) = 3 * (x / 3 - s) := by omega
        rw [e1, e2, key, mul_comm ((3 : ℤ) ^ t.count true) 3]
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).symm
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hd
        apply h
        have h3 : (3 : ℤ) ∣ x - (3 * s + 2) := dvd_trans (dvd_mul_left 3 _) hd
        omega

theorem count_block (m ρ : ℕ) (hρ : ρ < m) :
    ∀ q, Nat.count (fun n => n % m = ρ) (m * q) = q
  | 0 => by simp
  | q + 1 => by
      rw [mul_add_one, Nat.count_add, count_block m ρ hρ q]
      congr 1
      have ec : Nat.count (fun k => (m * q + k) % m = ρ) m
          = Nat.count (fun k => k % m = ρ) m := by
        simp only [Nat.count_eq_card_filter_range]
        apply congrArg Finset.card
        exact Finset.filter_congr (fun k _ => by rw [Nat.add_comm, Nat.add_mul_mod_self_left])
      rw [ec, Nat.count_eq_card_filter_range]
      have hs : (Finset.range m).filter (fun k => k % m = ρ) = {ρ} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, h⟩
          rw [Nat.mod_eq_of_lt hk] at h
          exact h
        · rintro rfl
          exact ⟨hρ, Nat.mod_eq_of_lt hρ⟩
      rw [hs, Finset.card_singleton]

/-- **Residue count.** Among `0, 1, ..., 3^M - 1` (with `M ≥ #I`), exactly
`3^(M - #I)` inputs are legal for `w`: a `3^(-#I)` share, the `legal` weight. -/
theorem legal_count (w : List Bool) (M : ℕ) (hM : w.count true ≤ M) :
    Nat.count (fun n : ℕ => (run w n).isSome = true) (3 ^ M) = 3 ^ (M - w.count true) := by
  obtain ⟨r, hr⟩ := legal_class w
  set b := w.count true with hb
  have hm : (0 : ℤ) < 3 ^ b := by positivity
  have h0 : 0 ≤ r % 3 ^ b := Int.emod_nonneg r hm.ne'
  have hlt : r % 3 ^ b < 3 ^ b := Int.emod_lt_of_pos r hm
  have hρ : (r % 3 ^ b).toNat < 3 ^ b := by
    have h' : ((r % 3 ^ b).toNat : ℤ) < ((3 ^ b : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]
      push_cast
      exact hlt
    exact_mod_cast h'
  have hpred : ∀ n : ℕ, ((run w n).isSome = true ↔ n % 3 ^ b = (r % 3 ^ b).toNat) := by
    intro n
    rw [hr, ← Int.modEq_iff_dvd]
    unfold Int.ModEq
    constructor
    · intro h
      have h' : ((n % 3 ^ b : ℕ) : ℤ) = r % 3 ^ b := by
        push_cast
        exact h.symm
      rw [← h']
      first
        | exact (Int.toNat_natCast _).symm
        | exact (Int.toNat_ofNat _).symm
        | simp
    · intro h
      have h' : ((n % 3 ^ b : ℕ) : ℤ) = ((r % 3 ^ b).toNat : ℤ) := by rw [h]
      rw [Int.toNat_of_nonneg h0] at h'
      push_cast at h'
      exact h'.symm
  have hcount : Nat.count (fun n : ℕ => (run w n).isSome = true) (3 ^ M)
      = Nat.count (fun n : ℕ => n % 3 ^ b = (r % 3 ^ b).toNat) (3 ^ M) := by
    simp only [Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    exact Finset.filter_congr (fun n _ => hpred n)
  have e : 3 ^ M = 3 ^ b * 3 ^ (M - b) := by rw [← pow_add, Nat.add_sub_cancel' hM]
  rw [hcount, e]
  exact count_block _ _ hρ _




end CollatzConjecture.HaarInverseWordSum
