import Mathlib.Tactic

namespace CollatzConjecture.OneFamilyCashFractionalSearchBound

/-- Backward from a putative integer entry, a reversed I takes
a / 2^d to (3a - 2^d) / 2^(d+1). -/
inductive OddBlock : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (d a : ℕ) : OddBlock 0 d a a
  | step {k d a z : ℕ} : 2^d<3*a →
      OddBlock k (d+1) (3*a-2^d) z → OddBlock (k+1) d a z

theorem odd_block_delta {k d a z : ℕ} (block : OddBlock k d a z) :
    (z:ℤ)-2^(d+k)=3^k*((a:ℤ)-2^d) := by
  induction block with
  | nil => simp
  | @step k d a z positive next ih =>
    rw [show d+(k+1)=d+1+k by omega,ih,Nat.cast_sub positive.le,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,pow_succ _ d,pow_succ _ k]
    ring

/-- Before all remaining D moves are undone, a legal forward magnitude is
at most 2^F. A nonzero dyadic offset from one therefore bounds every
consecutive reversed odd block. -/
theorem odd_block_short {k d a z F : ℕ} (block : OddBlock k d a z)
    (off : a≠2^d) (positive : 0<z) (cap : z≤2^(d+k+F)) : k<2*(d+F) := by
  have capZ : (z:ℤ)≤2^(d+k+F) := by exact_mod_cast cap
  have loZ : (0:ℤ)<z := by exact_mod_cast positive
  have offZ : (a:ℤ)≠2^d := by exact_mod_cast off
  have centerPos : 0<(2:ℤ)^(d+k) := by positivity
  have larger : (2:ℤ)^(d+k)≤2^(d+k+F) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have upper : |(z:ℤ)-2^(d+k)|<(2:ℤ)^(d+k+F) := by
    apply abs_lt.mpr
    constructor <;> omega
  have absId : |(z:ℤ)-2^(d+k)|=3^k*|(a:ℤ)-2^d| := by
    rw [odd_block_delta block,abs_mul,abs_of_pos (by positivity : 0<(3:ℤ)^k)]
  have delta : (1:ℤ)≤|(a:ℤ)-2^d| := by
    have pos := abs_pos.mpr (sub_ne_zero.mpr offZ)
    omega
  rw [absId] at upper
  have smallPow : (3:ℤ)^k<2^(d+k+F) := by
    calc
      3^k = 3^k*1 := by ring
      _ ≤ 3^k*|(a:ℤ)-2^d| := mul_le_mul_of_nonneg_left delta (by positivity)
      _ < 2^(d+k+F) := upper
  by_contra long
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt long)
  have reverse : (2:ℤ)^(d+(2*(d+F)+n)+F)≤3^(2*(d+F)+n) := calc
    2^(d+(2*(d+F)+n)+F) = (8:ℤ)^(d+F)*2^n := by
      rw [show d+(2*(d+F)+n)+F=3*(d+F)+n by omega,pow_add,pow_mul]
      norm_num
    _ ≤ (9:ℤ)^(d+F)*3^n := by gcongr <;> norm_num
    _ = 3^(2*(d+F)+n) := by
      rw [pow_add (3:ℤ) (2*(d+F)) n, pow_mul (3:ℤ) 2 (d+F)]
      norm_num
  exact (not_lt_of_ge reverse) smallPow

/-- A reverse search path consists of consecutive odd blocks separated by
at most F halving moves. The numbers record remaining halves, binary depth,
and numerator at the first and last state. -/
inductive ReverseSearch : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | last {F d a k z : ℕ} :
      OddBlock k d a z → a≠2^d → 0<z → z≤2^(d+k+F) →
        ReverseSearch F d a (d+k) z
  | more {F d a k b t z : ℕ} :
      OddBlock k d a b → a≠2^d → 0<b → b≤2^(d+k+(F+1)) →
        ReverseSearch F (d+k+1) b t z → ReverseSearch (F+1) d a t z

theorem reverse_search_clock_bound {F d a t z : ℕ} (trace : ReverseSearch F d a t z) :
    t<3^(F+1)*(d+F) := by
  induction trace with
  | @last F d a k z block off positive cap =>
    have short := odd_block_short block off positive cap
    have next : d+k<3*(d+F) := by omega
    exact next.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0<3) (show 1≤F+1 by omega)))
  | @more F d a k b t z block off positive cap trace ih =>
    have short := odd_block_short block off positive cap
    have next : d+k+1+F≤3*(d+(F+1)) := by omega
    apply ih.trans_le
    rw [pow_succ]
    calc
      3^(F+1)*(d+k+1+F) ≤ 3^(F+1)*(3*(d+(F+1))) := Nat.mul_le_mul_left _ next
      _ = _ := by ring

theorem finite_at_fixed_half_count {F a t z : ℕ} (trace : ReverseSearch F 0 a t z) :
    t<3^(F+1)*F := by simpa only [zero_add] using reverse_search_clock_bound trace

#print axioms odd_block_short
#print axioms finite_at_fixed_half_count
end CollatzConjecture.OneFamilyCashFractionalSearchBound
