import Collatz.Community.Ledger.Row314Ray29FourteenOdds
import Collatz.Community.Ledger.Ray29PowerResidues

namespace CollatzConjecture.Row314Ray29FourteenBoundary

open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (First)
open CollatzRay29GradeOneClocks (port)
open Row314Ray29FourteenOdds (odds)

/-- Exact membership at a prescribed physical clock, with the discrete
logarithm and the placement on the original natural ray both made explicit. -/
theorem clock (t h : ℕ) :
    (First (ray29 t) h ∧ odds h (ray29 t) ≤ 14) ↔
    ∃ l : ℕ, h=24+(193162587111+(2*3^24)*l) ∧
       port t=2^(193162587111+(2*3^24)*l) := by
  rw [Row314Ray29FourteenOdds.atClock]
  constructor
  · rintro ⟨j,hj,eq⟩
    have rem : (2^j : ℕ)%3^25=1426592066453%3^25 := by
      rw [← eq]
      change (1426592066453+3^25*t)%3^25=_
      exact Nat.add_mul_mod_self_left _ _ _
    obtain ⟨l,rfl⟩ := (Ray29PowerResidues.exponent_iff j).mp rem
    exact ⟨l,hj,eq⟩
  · rintro ⟨l,hj,eq⟩
    exact ⟨_,hj,eq⟩

/-- Physical support of the boundary contribution, without a first-hit clock as input. -/
theorem membership (t : ℕ) :
    (∃ h, First (ray29 t) h ∧ odds h (ray29 t) ≤ 14) ↔
      ∃ l : ℕ, port t=2^(193162587111+(2*3^24)*l) := by
  constructor
  · rintro ⟨h,first⟩
    obtain ⟨l,_,eq⟩ := (clock t h).mp first
    exact ⟨l,eq⟩
  · rintro ⟨l,eq⟩
    exact ⟨_,(clock t _).mpr ⟨l,rfl,eq⟩⟩

private theorem place (x : ℕ) (large : 1426592066453 ≤ x)
    (rem : x%847288609443=579303457010) :
    ∃! t, port t=x := by
  have dm := Nat.mod_add_div x 847288609443
  refine ⟨x/847288609443-1,?_,?_⟩
  · change 1426592066453+847288609443*(x/847288609443-1)=x
    omega
  · intro t eq
    change 1426592066453+847288609443*t=x at eq
    omega

/-- Every listed exponent is attained by exactly one natural physical index. -/
theorem realized (l : ℕ) :
    ∃! t, port t=2^(193162587111+(2*3^24)*l) := by
  let j := 193162587111+(2*3^24)*l
  have hj : 41 ≤ j := by change 41 ≤ 193162587111+_; omega
  have lower : 2^41 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hj
  have rem := (Ray29PowerResidues.exponent_iff j).mpr ⟨l,rfl⟩
  apply place (2^j)
  · exact Nat.le_trans (by decide +kernel : 1426592066453 ≤ 2^41) lower
  · exact rem

#print axioms realized
#print axioms clock
#print axioms membership

end CollatzConjecture.Row314Ray29FourteenBoundary
