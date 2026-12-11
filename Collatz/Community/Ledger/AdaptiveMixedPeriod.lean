import Collatz.Community.Ledger.AdaptiveMixedBranchLift

/-! The admissible periods of fixed numerical mixed receipts are exactly the
multiples of one dyadic and ternary product. -/

namespace CollatzConjecture.AdaptiveMixedPeriod

open Function TriplingOneFamilySparseRequests
open AdaptiveMixedSourceRule AdaptiveMixedBranchLift

def ternaryDepth {a b n s : ℕ} (w : Receipt a b n s) : ℕ :=
  shortcutOddCount w.backward w.base - shortcutOddCount w.forward a - b.factorization 3

private theorem val_mul {x y : ℕ} (p : ℕ) (xp : 0 < x) (yp : 0 < y) :
    (x*y).factorization p = x.factorization p + y.factorization p := by
  rw [Nat.factorization_mul xp.ne' yp.ne', Finsupp.add_apply]

private theorem ternary_pow (e : ℕ) : (3^e : ℕ).factorization 3 = e := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_three]
  simp

private theorem dyadic_pow_ternary (e : ℕ) : (2^e : ℕ).factorization 3 = 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ (2 : ℕ))]
  simp

private theorem div_dyadic_preserves_ternary {b D i : ℕ}
    (bp : 0 < b) (dp : 0 < D) (forward : 2^i ∣ b*D) :
    (b*D / 2^i).factorization 3 = b.factorization 3 + D.factorization 3 := by
  let m := b*D / 2^i
  have eqM : 2^i*m = b*D := Nat.mul_div_cancel' forward
  have mp : 0 < m := by
    by_contra! h
    change m ≤ 0 at h
    have zero : m = 0 := Nat.eq_zero_of_le_zero h
    rw [zero, Nat.mul_zero] at eqM
    exact (Nat.mul_pos bp dp).ne' eqM.symm
  have factored := congrArg (fun x : ℕ => x.factorization 3) eqM
  rw [val_mul 3 (by positivity) mp, dyadic_pow_ternary, Nat.zero_add,
    val_mul 3 bp dp] at factored
  exact factored

private theorem forward_iff {b D i : ℕ} (bp : 0 < b) (dp : 0 < D) :
    (2^i ∣ b*D) ↔ neededDepth i b ≤ D.factorization 2 := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos bp dp).ne', val_mul 2 bp dp]
  unfold neededDepth
  omega

private theorem backward_iff {a b n s D : ℕ} (w : Receipt a b n s)
    (bp : 0 < b) (dp : 0 < D) (forward : 2^w.forward ∣ b*D) :
    (shortcutSlope w.backward w.base ∣ shortcutSlope w.forward a * (b*D / 2^w.forward)) ↔
      ternaryDepth w ≤ D.factorization 3 := by
  let m := b*D / 2^w.forward
  have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos bp dp) forward) (by positivity)
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow]
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_pos (by positivity) mp).ne',
    val_mul 3 (by positivity) mp, ternary_pow, div_dyadic_preserves_ternary bp dp forward]
  unfold ternaryDepth
  omega

/-- For fixed clocks and representative base, the two prime-factor guards
are both necessary and sufficient to lift the receipt to period D. -/
theorem arm_exists_iff {a b n s D : ℕ} (w : Receipt a b n s) (bp : 0 < b) (dp : 0 < D)
    {r : RequestRay} (sourceBase : r.sourceBase = n) (sourceStride : r.sourceStride = s*D) :
    (∃ L, MixedAffineSourceRule.armOK r a (b*D) ⟨w.forward,w.backward,w.base,L⟩ = true) ↔
      neededDepth w.forward b ≤ D.factorization 2 ∧ ternaryDepth w ≤ D.factorization 3 := by
  constructor
  · rintro ⟨L, valid⟩
    have info : 0 < w.base ∧ w.base < r.sourceBase ∧ L ≤ r.sourceStride ∧
        2^w.forward ∣ b*D ∧ 2^w.backward ∣ L ∧
        shortcutStep^[w.forward] a = shortcutStep^[w.backward] w.base ∧
        shortcutSlope w.forward a * (b*D / 2^w.forward) =
          shortcutSlope w.backward w.base * (L / 2^w.backward) :=
      of_decide_eq_true valid
    obtain ⟨_,_,_,fwd,_,_,heq⟩ := info
    exact ⟨(forward_iff bp dp).mp fwd, (backward_iff w bp dp fwd).mp ⟨_,heq⟩⟩
  · rintro ⟨dyadic, ternary⟩
    have fwd := (forward_iff bp dp).mpr dyadic
    have rev := (backward_iff w bp dp fwd).mpr ternary
    let P := shortcutSlope w.forward a
    let Q := shortcutSlope w.backward w.base
    let m := b*D / 2^w.forward
    let z := (P*m) / Q
    let L := 2^w.backward*z
    have qp : 0 < Q := by
      dsimp only [Q]
      rw [shortcutSlope_eq_three_pow]
      positivity
    have mEq : 2^w.forward*m = b*D := Nat.mul_div_cancel' fwd
    have zEq : Q*z = P*m := Nat.mul_div_cancel' rev
    have scale : (2^w.forward*Q)*L = (2^w.backward*b*P)*D := by
      dsimp only [L]
      calc
        _ = 2^w.backward*2^w.forward*(Q*z) := by ring
        _ = 2^w.backward*P*(2^w.forward*m) := by rw [zEq]; ring
        _ = _ := by rw [mEq]; ring
    have feeScaled : (2^w.forward*Q)*L ≤ (2^w.forward*Q)*(s*D) := by
      rw [scale]
      calc
        _ ≤ (2^w.forward*s*Q)*D := Nat.mul_le_mul_right D w.fits
        _ = _ := by ring
    have fee : L ≤ s*D :=
      Nat.le_of_mul_le_mul_left feeScaled (Nat.mul_pos (by positivity) qp)
    refine ⟨L, decide_eq_true ?_⟩
    change 0 < w.base ∧ w.base < r.sourceBase ∧ L ≤ r.sourceStride ∧
      2^w.forward ∣ b*D ∧ 2^w.backward ∣ L ∧
      shortcutStep^[w.forward] a = shortcutStep^[w.backward] w.base ∧
      P*m = Q*(L/2^w.backward)
    refine ⟨w.positive, sourceBase.symm ▸ w.smaller, sourceStride.symm ▸ fee, fwd,
      Nat.dvd_mul_right _ _, w.meeting, ?_⟩
    have quotient : L/2^w.backward = z := Nat.mul_div_cancel_left _ (by positivity)
    rw [quotient, zEq]

def periodDivisor {r : RequestRay} {t : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride) : ℕ :=
  2^(max (neededDepth lo.forward r.parentStride) (neededDepth hi.forward (9*r.parentStride))) *
    3^(max (ternaryDepth lo) (ternaryDepth hi))

private theorem joint_divisibility {p q D : ℕ} (dp : 0 < D) :
    (2^p*3^q ∣ D) ↔ p ≤ D.factorization 2 ∧ q ≤ D.factorization 3 := by
  have coprime : Nat.Coprime (2^p) (3^q) := (by decide : Nat.Coprime 2 3).pow p q
  have h2 := Nat.prime_two.pow_dvd_iff_le_factorization (k := p) dp.ne'
  have h3 := Nat.prime_three.pow_dvd_iff_le_factorization (k := q) dp.ne'
  constructor
  · intro h
    exact ⟨h2.mp ((Nat.dvd_mul_right ..).trans h),
      h3.mp ((Nat.dvd_mul_left ..).trans h)⟩
  · rintro ⟨h,qh⟩
    exact coprime.mul_dvd_of_dvd_of_dvd (h2.mpr h) (h3.mpr qh)

/-- The least divisor shared by every admissible canonical period is exact
for the supplied meeting clocks and representative bases. -/
theorem valid_period_iff {r : RequestRay} {t D : ℕ}
    (lo : Receipt (parent r t) r.parentStride (source r t) r.sourceStride)
    (hi : Receipt (9*parent r t-1) (9*r.parentStride) (source r t) r.sourceStride)
    (offset : t < D) (parentPos : 0 < parent r t) (stridePos : 0 < r.parentStride) :
    (∃ L R, Branch.valid
      ⟨r,t,D,⟨lo.forward,lo.backward,lo.base,L⟩,⟨hi.forward,hi.backward,hi.base,R⟩⟩ = true) ↔
        periodDivisor lo hi ∣ D := by
  have pos : 0 < D := Nat.zero_lt_of_lt offset
  let refined := reindex r t D
  have loIff := arm_exists_iff lo stridePos pos (r := refined) rfl rfl
  have hiIff := arm_exists_iff hi (by omega : 0 < 9*r.parentStride) pos
    (r := refined) rfl rfl
  constructor
  · rintro ⟨L,R,h⟩
    have data := (Bool.and_eq_true_iff.mp h).2
    have forLo := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp data).1).2
    have forHi := (Bool.and_eq_true_iff.mp data).2
    change MixedAffineSourceRule.armOK refined (parent r t) (r.parentStride*D)
      ⟨lo.forward,lo.backward,lo.base,L⟩ = true at forLo
    change MixedAffineSourceRule.armOK refined (9*parent r t-1) (9*(r.parentStride*D))
      ⟨hi.forward,hi.backward,hi.base,R⟩ = true at forHi
    rw [← mul_assoc 9 r.parentStride D] at forHi
    obtain ⟨lo2,lo3⟩ := loIff.mp ⟨L,forLo⟩
    obtain ⟨hi2,hi3⟩ := hiIff.mp ⟨R,forHi⟩
    exact (joint_divisibility pos).mpr ⟨max_le lo2 hi2, max_le lo3 hi3⟩
  · intro divides
    obtain ⟨p,q⟩ := (joint_divisibility pos).mp divides
    obtain ⟨L,forLo⟩ := loIff.mpr
      ⟨(Nat.le_max_left ..).trans p, (Nat.le_max_left ..).trans q⟩
    obtain ⟨R,forHi⟩ := hiIff.mpr
      ⟨(Nat.le_max_right ..).trans p, (Nat.le_max_right ..).trans q⟩
    refine ⟨L,R,Bool.and_eq_true_iff.mpr ⟨decide_eq_true offset, ?_⟩⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true parentPos, forLo⟩, ?_⟩
    change MixedAffineSourceRule.armOK refined (9*parent r t-1) (9*(r.parentStride*D))
      ⟨hi.forward,hi.backward,hi.base,R⟩ = true
    rw [← mul_assoc 9 r.parentStride D]
    exact forHi

namespace Row1398

private abbrev ray := AdaptiveMixedSourceRule.Row1398.ray

private def lowerZero : Receipt (parent ray 0) ray.parentStride
    (source ray 0) ray.sourceStride :=
  ⟨16,14,389863,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def upperZero : Receipt (9*parent ray 0-1) (9*ray.parentStride)
    (source ray 0) ray.sourceStride :=
  ⟨20,1,526911,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def lowerOne : Receipt (parent ray 1) ray.parentStride
    (source ray 1) ray.sourceStride :=
  ⟨24,5,999303,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def upperOne : Receipt (9*parent ray 1-1) (9*ray.parentStride)
    (source ray 1) ray.sourceStride :=
  ⟨20,1,999303,by decide,by decide,by decide +kernel,by decide +kernel⟩

theorem period_zero : periodDivisor lowerZero upperZero = 3 := by decide +kernel

theorem period_one : periodDivisor lowerOne upperOne = 4 := by decide +kernel

end Row1398

#print axioms arm_exists_iff
#print axioms valid_period_iff
#print axioms Row1398.period_zero
#print axioms Row1398.period_one

end CollatzConjecture.AdaptiveMixedPeriod
