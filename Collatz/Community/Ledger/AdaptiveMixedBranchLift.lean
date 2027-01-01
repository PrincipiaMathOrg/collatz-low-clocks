import Collatz.Community.Ledger.AdaptiveMixedSourceRule
import Collatz.Ledger.OddMergerObstruction

/-! A numerical mixed meeting at a given cofactor lifts to an affine branch
at the least dyadic precision permitted by its forward clocks, provided its
transported representatives fit the same source stride. -/

namespace CollatzConjecture.AdaptiveMixedBranchLift

open Function TriplingOneFamilySparseRequests
open AdaptiveMixedSourceRule

/-- Mixed meeting data at one actual cofactor, with the transported slope
comparison written before cancellation. -/
structure Receipt (arm stride source sourceStride : ℕ) where
  forward : ℕ
  backward : ℕ
  base : ℕ
  positive : 0 < base
  smaller : base < source
  meeting : shortcutStep^[forward] arm = shortcutStep^[backward] base
  fits : 2^backward * stride * shortcutSlope forward arm ≤
    2^forward * sourceStride * shortcutSlope backward base

def neededDepth (clock stride : ℕ) : ℕ := clock - stride.factorization 2

private theorem factorization_two_mul {x y : ℕ} (xp : 0 < x) (yp : 0 < y) :
    (x*y).factorization 2 = x.factorization 2 + y.factorization 2 := by
  rw [Nat.factorization_mul xp.ne' yp.ne', Finsupp.add_apply]

private theorem factorization_two_power (d : ℕ) : (2^d : ℕ).factorization 2 = d := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
  simp

private theorem factorization_two_slope (k n : ℕ) : (shortcutSlope k n).factorization 2 = 0 := by
  rw [shortcutSlope_eq_three_pow, Nat.factorization_pow, Finsupp.smul_apply]
  have zero : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [zero]
  simp

private theorem slope_positive (k n : ℕ) : 0 < shortcutSlope k n := by
  rw [shortcutSlope_eq_three_pow]
  positivity

private theorem forward_divides {i b d : ℕ} (bp : 0 < b)
    (enough : neededDepth i b ≤ d) : 2^i ∣ b * 2^d := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr
  rw [factorization_two_mul bp (by positivity), factorization_two_power]
  unfold neededDepth at enough
  omega

/-- The dyadic parts of all periods eligible for these forward clocks are
bounded below by the two-clock requirement. -/
theorem minimal_depth {i j b c period : ℕ}
    (bp : 0 < b) (cp : 0 < c) (pp : 0 < period)
    (first : 2^i ∣ b*period) (second : 2^j ∣ c*period) :
    max (neededDepth i b) (neededDepth j c) ≤ period.factorization 2 := by
  have left := (Nat.prime_two.pow_dvd_iff_le_factorization
    ((Nat.mul_pos bp pp).ne')).mp first
  have right := (Nat.prime_two.pow_dvd_iff_le_factorization
    ((Nat.mul_pos cp pp).ne')).mp second
  rw [factorization_two_mul bp pp] at left
  rw [factorization_two_mul cp pp] at right
  apply max_le <;> unfold neededDepth <;> omega

def transported {a b n s : ℕ} (w : Receipt a b n s) (d oddFactor : ℕ) :
    MixedAffineSourceRule.Arm :=
  ⟨w.forward, w.backward, w.base,
    2^w.backward * shortcutSlope w.forward a * (b*2^d / 2^w.forward) * oddFactor⟩

private theorem transported_ok {a b n s : ℕ} (w : Receipt a b n s) (d oddFactor : ℕ)
    (bp : 0 < b) (enough : neededDepth w.forward b ≤ d)
    {r : RequestRay} {period : ℕ}
    (periodEq : period = 2^d * shortcutSlope w.backward w.base * oddFactor)
    (src : r.sourceBase = n) (stride : r.sourceStride = s*period) :
    MixedAffineSourceRule.armOK r a (b*period) (transported w d oddFactor) = true := by
  let q := b*2^d / 2^w.forward
  let L := 2^w.backward * shortcutSlope w.forward a * q * oddFactor
  have scaled : 2^w.forward * q = b*2^d :=
    Nat.mul_div_cancel' (forward_divides bp enough)
  have expanded : b * period = (q * shortcutSlope w.backward w.base * oddFactor) * 2^w.forward := by
    calc
      b * period = (b*2^d) * (shortcutSlope w.backward w.base * oddFactor) := by
        rw [periodEq]
        ring
      _ = (2^w.forward*q) * (shortcutSlope w.backward w.base * oddFactor) := by rw [scaled]
      _ = _ := by ring
  have expandedL : L = (shortcutSlope w.forward a * q * oddFactor) * 2^w.backward := by
    dsimp only [L]
    ring
  have feeScaled : (2^w.forward * shortcutSlope w.backward w.base) * L ≤
      (2^w.forward * shortcutSlope w.backward w.base) * (s*period) := by
    calc
      (2^w.forward * shortcutSlope w.backward w.base) * L =
          (2^w.backward * b * shortcutSlope w.forward a) * period := by
        rw [periodEq]
        dsimp only [L]
        calc
          _ = 2^w.backward * shortcutSlope w.forward a * (2^w.forward*q) *
              shortcutSlope w.backward w.base * oddFactor := by ring
          _ = _ := by rw [scaled]; ring
      _ ≤ (2^w.forward * s * shortcutSlope w.backward w.base) * period :=
        Nat.mul_le_mul_right period w.fits
      _ = _ := by ring
  have price : L ≤ s*period :=
    Nat.le_of_mul_le_mul_left feeScaled (Nat.mul_pos (by positivity) (slope_positive ..))
  apply decide_eq_true
  change 0 < w.base ∧ w.base < r.sourceBase ∧ L ≤ r.sourceStride ∧
    2^w.forward ∣ b*period ∧ 2^w.backward ∣ L ∧
    shortcutStep^[w.forward] a = shortcutStep^[w.backward] w.base ∧
    shortcutSlope w.forward a * ((b*period)/2^w.forward) =
      shortcutSlope w.backward w.base * (L/2^w.backward)
  refine ⟨w.positive, src.symm ▸ w.smaller, stride.symm ▸ price, ?_, ?_, w.meeting, ?_⟩
  · exact ⟨_, expanded.trans (Nat.mul_comm ..)⟩
  · exact ⟨_, expandedL.trans (Nat.mul_comm ..)⟩
  · rw [Nat.div_eq_of_eq_mul_left (by positivity) expanded,
      Nat.div_eq_of_eq_mul_left (by positivity) expandedL]
    ring

private theorem odd_padding_factorization (t : ℕ) : (2*t+1).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

/-- The generated period clears the inverse slopes using only odd padding
beyond the dyadic precision required by the forward clocks. -/
def lift {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride) :
    Branch :=
  let d := max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride))
  let ql := shortcutSlope lo.backward lo.base
  let qh := shortcutSlope hi.backward hi.base
  let odd := 2*t+1
  ⟨r, t, 2^d*ql*qh*odd, transported lo d (qh*odd), transported hi d (ql*odd)⟩

theorem lift_period_positive {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride) :
    0 < (lift lo hi).period := by
  dsimp only [lift]
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by positivity) (slope_positive ..)) (slope_positive ..))
    (by omega)

theorem lift_factorization {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride) :
    (lift lo hi).period.factorization 2 =
      max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride)) := by
  let d := max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride))
  let ql := shortcutSlope lo.backward lo.base
  let qh := shortcutSlope hi.backward hi.base
  have powp : 0 < (2^d : ℕ) := by positivity
  have qlp : 0 < ql := slope_positive ..
  have qhp : 0 < qh := slope_positive ..
  change (2^d*ql*qh*(2*t+1)).factorization 2 = d
  rw [factorization_two_mul (Nat.mul_pos (Nat.mul_pos powp qlp) qhp) (by omega),
    factorization_two_mul (Nat.mul_pos powp qlp) qhp, factorization_two_mul powp qlp,
    factorization_two_power, odd_padding_factorization]
  have h1 : ql.factorization 2 = 0 := factorization_two_slope ..
  have h2 : qh.factorization 2 = 0 := factorization_two_slope ..
  omega

theorem lift_offset_lt {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride) :
    t < (lift lo hi).period := by
  let d := max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride))
  let ql := shortcutSlope lo.backward lo.base
  let qh := shortcutSlope hi.backward hi.base
  have pad : 1 ≤ 2^d*ql*qh := (show 0 < 2^d*ql*qh from
    Nat.mul_pos (Nat.mul_pos (by positivity) (slope_positive ..)) (slope_positive ..))
  have lifted := Nat.mul_le_mul_right (2*t+1) pad
  rw [Nat.one_mul] at lifted
  change t < (2^d*ql*qh)*(2*t+1)
  omega

theorem lift_valid {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride)
    (parentPos : 0 < parent r t) (stridePos : 0 < r.parentStride) :
    (lift lo hi).valid = true := by
  let d := max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride))
  let ql := shortcutSlope lo.backward lo.base
  let qh := shortcutSlope hi.backward hi.base
  let odd := 2*t+1
  let D := 2^d*ql*qh*odd
  have offset : t < D := lift_offset_lt lo hi
  have left := transported_ok lo d (qh*odd) stridePos (Nat.le_max_left ..)
    (r := reindex r t D) (period := D) (by dsimp only [D]; ring) rfl rfl
  have right := transported_ok hi d (ql*odd) (by omega) (Nat.le_max_right ..)
    (r := reindex r t D) (period := D) (by dsimp only [D]; ring) rfl rfl
  change (decide (t < D) && MixedAffineSourceRule.valid
    ⟨reindex r t D, transported lo d (qh*odd), transported hi d (ql*odd)⟩) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true offset, ?_⟩
  change ((decide (0 < parent r t) &&
    MixedAffineSourceRule.armOK (reindex r t D) (parent r t) (r.parentStride*D)
      (transported lo d (qh*odd))) &&
    MixedAffineSourceRule.armOK (reindex r t D) (9*parent r t-1) (9*(r.parentStride*D))
      (transported hi d (ql*odd))) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true parentPos, left⟩, ?_⟩
  rw [← mul_assoc 9 r.parentStride D]
  exact right

/-- Cofinal full-horizon source liveness on the generated branch is exactly
the noncontraction test through its forced source precision. -/
theorem cofinal_source_iff {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride)
    (sourceStridePos : 0 < r.sourceStride) :
    (∀ bound, ∃ u, bound < source r (t + (lift lo hi).period*u) ∧
      FullHorizonOccupancy.Live (source r (t + (lift lo hi).period*u))) ↔
      ∀ i ≤ r.sourceStride.factorization 2 +
          max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride)),
        2^i ≤ shortcutSlope i (source r t) := by
  let D := (lift lo hi).period
  let n := source r t
  let s := r.sourceStride * D
  have sp : 0 < s := Nat.mul_pos sourceStridePos (lift_period_positive lo hi)
  have depth : s.factorization 2 = r.sourceStride.factorization 2 +
      max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride)) := by
    dsimp only [s]
    rw [factorization_two_mul sourceStridePos (lift_period_positive lo hi), lift_factorization]
  have shape (u : ℕ) : source r (t + D*u) = n + s*u := by
    dsimp only [n,s]
    unfold source
    ring
  rw [← depth]
  change (∀ bound, ∃ u, bound < source r (t + D*u) ∧
      FullHorizonOccupancy.Live (source r (t + D*u))) ↔
      ∀ i ≤ s.factorization 2, 2^i ≤ shortcutSlope i n
  rw [← FullHorizonOccupancy.progression_iff n s sp]
  constructor
  · intro h bound
    obtain ⟨u, far, live⟩ := h bound
    rw [shape] at far live
    refine ⟨n+s*u, far, ?_, live⟩
    change (n+s*u)%s = n%s
    rw [Nat.add_mul_mod_self_left]
  · intro h bound
    obtain ⟨x, far, residue, live⟩ := h (max bound n)
    have above : n ≤ x := (Nat.le_max_right ..).trans far.le
    obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' above).mp residue.symm
    have xEq : x = n+s*u := by omega
    refine ⟨u, ?_, ?_⟩
    · rw [shape, ← xEq]
      exact (Nat.le_max_left ..).trans_lt far
    · rw [shape, ← xEq]
      exact live

/-- A witnessed hit of 1 gives a numerical receipt fitting the transported
source stride whenever the arm is at least its original stride. -/
theorem fit_of_hit_one {a b n s clock : ℕ}
    (h : shortcutStep^[clock] a = 1) (source : 1 < n) (arm : b ≤ a) (stride : 0 < s) :
    Nonempty (Receipt a b n s) := by
  have slope := shortcutSlope_mul_le_shortcutIterate clock a
  rw [h, Nat.mul_one] at slope
  have fit : shortcutSlope clock a * b ≤ 2^clock * s :=
    ((Nat.mul_le_mul_left _ arm).trans slope).trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^clock) stride)
  refine ⟨⟨clock, 0, 1, by decide, source, h, ?_⟩⟩
  change 1*b*shortcutSlope clock a ≤ 2^clock * s * 1
  simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_comm b] using fit

#print axioms minimal_depth
#print axioms lift_valid
#print axioms cofinal_source_iff
#print axioms fit_of_hit_one

end CollatzConjecture.AdaptiveMixedBranchLift
