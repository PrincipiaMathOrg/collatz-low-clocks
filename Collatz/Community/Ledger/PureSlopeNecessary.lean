import Collatz.Community.Ledger.PureSlopeSharpPump

namespace CollatzConjecture.PureSlopeNecessary
open PureSlopeSharpPump

set_option exponentiation.threshold 900

/-- The rational affine size test forces a strict slope under an explicit grade bound. -/
theorem slopeNecessary (a m d n M F C : ℕ)
    (positiveD : 0<d) (rowSlope : 4*2^d<3^m)
    (offsetBound : F≤9*3^(m+n))
    (guard : (9*3^m)*M^4≤64*2^a)
    (affine : 3^(m+n)*C+F=2^(d+n)*2^a)
    (paid : M*C<2^a-12) :
    M*2^(d+n)<3^(m+n) := by
  by_contra! failed
  let P : ℕ := 3^(m+n)
  let X : ℕ := 2^a
  let L : ℕ := M*2^(d+n)
  change P≤L at failed
  have jump : 0<d+n := by omega
  have evenPow : 2∣(2:ℕ)^(d+n) := by
    refine ⟨2^(d+n-1),?_⟩
    calc
      _ = 2^(d+n-1+1) := congrArg (fun j : ℕ => 2^j) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have evenL : L%2=0 := Nat.mod_eq_zero_of_dvd (evenPow.mul_left M)
  have oddP : P%2=1 := by
    have odd := (show Nat.ModEq 2 3 1 by decide).pow (m+n)
    simpa only [P, Nat.ModEq, one_pow, show (1 : ℕ) % 2 = 1 by decide] using odd
  have slopeGap : P+1≤L := by
    by_contra! bad
    have same : P=L := by omega
    rw [same,evenL] at oddP
    omega
  have below : P*(M*C)<P*X :=
    Nat.mul_lt_mul_of_pos_left (paid.trans_le (Nat.sub_le _ _)) (by dsimp [P]; positivity)
  have multiply : P*(M*C)+M*F=L*X := by
    calc
      _ = M*(P*C+F) := by ring
      _ = M*(2^(d+n)*X) := by rw [show P*C+F=2^(d+n)*X from affine]
      _ = _ := by dsimp [L]; ring
  have Xle : P*X+X≤L*X := by
    calc
      _ = (P+1)*X := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ slopeGap
  have Xlt : X<M*F := by omega
  have baseStrict : (4*3^n)*2^d < (M*2^n)*2^d := by
    calc
      _ = (4*2^d)*3^n := by ring
      _ < 3^m*3^n := Nat.mul_lt_mul_of_pos_right rowSlope (by positivity)
      _ = P := by dsimp [P]; rw [pow_add]
      _ ≤ L := failed
      _ = _ := by dsimp [L]; rw [pow_add]; ring
  have four : 4*3^n<M*2^n := by
    by_contra! bad
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ bad)) baseStrict
  have cmp : (2^n)^3≤((3:ℕ)^n)^2 := by
    calc
      _ = ((2:ℕ)^3)^n := by simp only [←pow_mul, Nat.mul_comm]
      _ ≤ ((3:ℕ)^2)^n := Nat.pow_le_pow_left (by decide) n
      _ = _ := by simp only [←pow_mul, Nat.mul_comm]
  have sixteen : 16*2^n<M^2 := by
    have pos : 0<M*2^n := (show 0<4*3^n by positivity).trans four
    have sq : (4*3^n)^2 < (M*2^n)^2 := by
      simp only [pow_two]
      exact (Nat.mul_le_mul_right (4*3^n) four.le).trans_lt
        (Nat.mul_lt_mul_of_pos_left four pos)
    have key : (16*2^n)*(2^n)^2 < M^2*(2^n)^2 := by
      calc
        _ = 16*(2^n)^3 := by ring
        _ ≤ 16*(3^n)^2 := Nat.mul_le_mul_left _ cmp
        _ = (4*3^n)^2 := by ring
        _ < (M*2^n)^2 := sq
        _ = _ := by ring
    by_contra! bad
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ bad)) key
  have sixtyFour : 64*3^n<M^3 := by
    calc
      _ = 16*(4*3^n) := by ring
      _ < 16*(M*2^n) := Nat.mul_lt_mul_of_pos_left four (by decide)
      _ = M*(16*2^n) := by ring
      _ ≤ M*M^2 := Nat.mul_le_mul_left _ sixteen.le
      _ = _ := by ring
  have upper : 64*(M*F)≤(9*3^m)*M^4 := by
    calc
      _ ≤ 64*(M*(9*3^(m+n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ offsetBound)
      _ = ((9*3^m)*M)*(64*3^n) := by rw [pow_add]; ring
      _ ≤ ((9*3^m)*M)*M^3 := Nat.mul_le_mul_left _ sixtyFour.le
      _ = _ := by ring
  have bad := upper.trans guard
  exact (Nat.not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_left Xlt (by decide : 0<(64:ℕ)))

theorem strictAffineSizeIff (a m d n M F C : ℕ)
    (aMin : 812≤a) (mCap : m≤507) (positiveD : 0<d)
    (lo : 3^(m+n)≤F) (hi : F≤9*3^(m+n))
    (rowSlope : 4*2^d<3^m) (guard : (9*3^m)*M^4≤64*2^a)
    (affine : 3^(m+n)*C+F=2^(d+n)*2^a) :
    M*C<2^a-12 ↔ M*2^(d+n)<3^(m+n) :=
  ⟨slopeNecessary a m d n M F C positiveD rowSlope hi guard affine,
    fun slope => strictAffineSize a m d n M F C aMin mCap lo rowSlope slope affine⟩

theorem bankSizeIff (a m d n M F C : ℕ)
    (aMin : 812≤a) (mCap : m≤30) (positiveD : 0<d)
    (factorCap : M≤2^191) (lo : 3^(m+n)≤F) (hi : F≤9*3^(m+n))
    (rowSlope : 4*2^d<3^m) (affine : 3^(m+n)*C+F=2^(d+n)*2^a) :
    M*C<2^a-12 ↔ M*2^(d+n)<3^(m+n) := by
  have guard : (9*3^m)*M^4≤64*2^a := by
    calc
      _ ≤ (9*3^30)*(2^191)^4 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) mCap))
        (Nat.pow_le_pow_left factorCap _)
      _ ≤ 64*2^812 := by decide +kernel
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) aMin)
  exact strictAffineSizeIff a m d n M F C aMin (by omega) positiveD lo hi rowSlope guard affine

#print axioms slopeNecessary
#print axioms strictAffineSizeIff
#print axioms bankSizeIff
end CollatzConjecture.PureSlopeNecessary
