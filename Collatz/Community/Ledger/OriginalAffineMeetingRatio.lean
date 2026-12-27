import Collatz.Community.Ledger.OriginalTernarySlopeMeeting

/-! # Exact slope ratios for common-clock meeting cylinders

For two positive strides, the intercepts pose no obstruction. Equality
on one dyadic cylinder forces a power-of-three ratio. Conversely that
ratio gives a contact inside any prescribed parameter cylinder, including
when both strides have a common dyadic factor.
-/
namespace CollatzConjecture.OriginalAffineMeetingRatio

open Function OriginalParallelRayMeeting OriginalTernarySlopeMeeting
local notation "T" => shortcutStep
set_option Elab.async false

private theorem push (e o a w t : ℕ) :
    T^[e] (a+(2^e*w)*3^o*t)=T^[e] a+w*3^(o+shortcutOddCount e a)*t := by
  rw [show a+(2^e*w)*3^o*t=a+2^e*(w*3^o*t) by ring,shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow,pow_add];ring

/-- Any common positive integral factor of the strides is allowed. -/
theorem common (a b u v k : ℕ) (pos : 0<k) :
    Sync a (k*3^u) b (k*3^v) := by
  obtain ⟨e,w,odd,rfl⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨j,c,hit⟩:=odd_common (T^[e] a) (T^[e] b)
    (u+shortcutOddCount e a) (v+shortcutOddCount e b) w odd
  refine ⟨j+e,c,fun t=>?_⟩
  rw [iterate_add_apply,iterate_add_apply,push,push,
    show c+2^(j+e)*t=c+2^j*(2^e*t) by rw [pow_add];ring]
  exact hit _

/-- Two parameters on the cylinder already force equality of its two
translated shortcut coefficients. -/
theorem slope_necessary {a A b B : ℕ} (h : Sync a A b B) :
    ∃ m n : ℕ, 3^m*A=3^n*B := by
  obtain ⟨r,c,hit⟩:=h
  have origin := hit 0
  simp only [Nat.mul_zero,Nat.add_zero] at origin
  have step := hit 1
  simp only [Nat.mul_one] at step
  rw [show a+A*(c+2^r)=a+A*c+2^r*A by ring,
    show b+B*(c+2^r)=b+B*c+2^r*B by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,origin] at step
  exact ⟨_,_,by simpa only [shortcutSlope_eq_three_pow] using Nat.add_left_cancel step⟩

private theorem ratio {A B m n : ℕ} (eqn : 3^m*A=3^n*B) (less : m≤n) :
    ∃ d, A=B*3^d := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le less
  refine ⟨d,Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^m) ?_⟩
  rw [eqn,pow_add];ring

/-- A fixed clock works on a whole dyadic subray exactly when one stride
is the other multiplied by a nonnegative power of three. -/
theorem criterion {a A b B : ℕ} (ap : 0<A) (bp : 0<B) :
    Sync a A b B ↔ (∃ d, A=B*3^d) ∨ (∃ d, B=A*3^d) := by
  constructor
  · intro h
    obtain ⟨m,n,eqn⟩:=slope_necessary h
    rcases Nat.le_total m n with le|le
    · exact Or.inl (ratio eqn le)
    · exact Or.inr (ratio eqn.symm le)
  · rintro (⟨d,rfl⟩|⟨d,rfl⟩)
    · simpa only [pow_zero,Nat.mul_one] using common a b d 0 B bp
    · simpa only [pow_zero,Nat.mul_one] using common a b 0 d A ap

/-- The same criterion applies on every chosen binary prefix of the
parameter. -/
theorem inside {a A b B : ℕ} (ap : 0<A) (bp : 0<B) (c l : ℕ) :
    Sync (a+A*c) (A*2^l) (b+B*c) (B*2^l) ↔ Sync a A b B := by
  rw [criterion (by positivity) (by positivity),criterion ap bp]
  have cancel (x y : ℕ) : (∃ d, x*2^l=(y*2^l)*3^d) ↔ ∃ d, x=y*3^d := by
    constructor
    · rintro ⟨d,eqn⟩
      refine ⟨d,Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^l) ?_⟩
      rw [eqn];ring
    · rintro ⟨d,rfl⟩;exact ⟨d,by ring⟩
  rw [cancel,cancel]

#print axioms common
#print axioms criterion
#print axioms inside
end CollatzConjecture.OriginalAffineMeetingRatio
