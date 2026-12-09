import Mathlib

/-!
# Why a parent divisible by three cannot buy the tripling comparison cheaply

The comparison clause of the tripling rank contract applies at parents `v` with `v % 9 = 1`
(uniformly in the cofactor it needs `9` dividing the stride). The clock-two mixed point
`n % 3 = 0`, `n % 2^50 = 2^50 - 1` has `n % 9 ∈ {3, 6}`, so it is never itself in that class, and
the free letters of `Collatz/Ledger/TriplingIntervalRoute` have to move it there first.

These lemmas say exactly how much ternary information the free letters can carry.
`collapse_*` : the forward shortcut letter `v ↦ (3v+1)/2` replaces the mod 9 class of the value by a
function of its mod 3 class alone, so no amount of iteration recovers a finer invariant.
`three_never_unit` : a value divisible by three is in no doubling of the comparison class.
`doubling_five`, `doubling_eight` : from the two residues the collapse can produce, reaching the
comparison class needs exactly `d ≡ 1` resp. `d ≡ 3 (mod 6)` doublings.

Together with the scale bookkeeping (each forward letter multiplies the scale by `3/2`, each
doubling by `2`) this gives the first-purchase prices `2*(3/2) = 3` and `8*(3/2)^2 = 18` reported in
the research notes, and in particular no purchase at the original parent's own price.
-/

namespace CollatzConjecture.ClockTwoTernaryAdmissibility

/-- The forward letter sends every odd multiple of three to the residue `5` mod `9`. -/
theorem collapse_zero {v : ℕ} (odd : v%2=1) (tri : v%3=0) : ((3*v+1)/2)%9=5 := by omega

/-- The forward letter sends every odd `v ≡ 1 (mod 3)` to the residue `2` mod `9`. -/
theorem collapse_one {v : ℕ} (odd : v%2=1) (tri : v%3=1) : ((3*v+1)/2)%9=2 := by omega

/-- The forward letter sends every odd `v ≡ 2 (mod 3)` to the residue `8` mod `9`. -/
theorem collapse_two {v : ℕ} (odd : v%2=1) (tri : v%3=2) : ((3*v+1)/2)%9=8 := by omega

/-- A value divisible by three is in no doubling of the comparison class `1 mod 9`. -/
theorem three_never_unit {d m : ℕ} (h : m%3=0) : (2^d*m)%9 ≠ 1 := by
  have h3 : 3 ∣ 2^d*m := Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h) _
  omega

theorem two_pow_mod_nine (d : ℕ) : 2^d%9=2^(d%6)%9 := by
  conv_lhs => rw [← Nat.div_add_mod d 6]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- From the residue `5` the comparison class is reached only after `d ≡ 1 (mod 6)` doublings. -/
theorem doubling_five {d : ℕ} (h : (2^d*5)%9=1) : d%6=1 := by
  have e : 2^d%9 = 2^(d%6)%9 := two_pow_mod_nine d
  rw [Nat.mul_mod, e] at h
  rcases (show d%6=0 ∨ d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 by omega) with h'|h'|h'|h'|h'|h'
  all_goals rw [h'] at h
  all_goals first | exact h' | (norm_num at h)

/-- From the residue `8` the comparison class is reached only after `d ≡ 3 (mod 6)` doublings. -/
theorem doubling_eight {d : ℕ} (h : (2^d*8)%9=1) : d%6=3 := by
  have e : 2^d%9 = 2^(d%6)%9 := two_pow_mod_nine d
  rw [Nat.mul_mod, e] at h
  rcases (show d%6=0 ∨ d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 by omega) with h'|h'|h'|h'|h'|h'
  all_goals rw [h'] at h
  all_goals first | exact h' | (norm_num at h)

/-- The clock-two mixed point itself is divisible by three, hence never in the comparison class. -/
theorem mixed_point_not_in_class {n d : ℕ} (tri : n%3=0) : (2^d*n)%9 ≠ 1 :=
  three_never_unit tri

#print axioms collapse_zero
#print axioms three_never_unit
#print axioms doubling_five
#print axioms doubling_eight

end CollatzConjecture.ClockTwoTernaryAdmissibility
