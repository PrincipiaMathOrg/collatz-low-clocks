import Mathlib

/-!
# The order-three projection of lifted cycle forcing

If three class sums of lifted states are integral, unequal forcing totals
have spread at least the sum of the two block weights. The order-three
determinant also gives an exact congruence for the two state differences.
-/

namespace CollatzConjecture.CycleOrderThree

def spread (x y z : ℤ) : ℤ := max x (max y z) - min x (min y z)

def modulus (A B : ℤ) : ℤ := A^2 + A*B + B^2

private def crosses (x y : ℤ) : Prop :=
  (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)

private theorem crossing {x y z : ℤ} (total : x+y+z = 0)
    (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    crosses x y ∨ crosses y z ∨ crosses z x := by
  unfold crosses
  omega

private theorem weighted_gap {A B x y : ℤ} (hA : 0 < A) (hB : 0 < B)
    (changeSign : crosses x y) : A+B ≤ |A*y-B*x| := by
  rcases changeSign with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have left : B*1 ≤ B*x := mul_le_mul_of_nonneg_left (by omega) hB.le
    have right : A*y ≤ A*(-1) := mul_le_mul_of_nonneg_left (by omega) hA.le
    rw [mul_one] at left
    rw [mul_neg, mul_one] at right
    exact (by omega : A+B ≤ -(A*y-B*x)).trans (neg_le_abs _)
  · have left : A*1 ≤ A*y := mul_le_mul_of_nonneg_left (by omega) hA.le
    have right : B*x ≤ B*(-1) := mul_le_mul_of_nonneg_left (by omega) hB.le
    rw [mul_one] at left
    rw [mul_neg, mul_one] at right
    exact (by omega : A+B ≤ A*y-B*x).trans (le_abs_self _)

private theorem span_pairs (x y z : ℤ) :
    |y-x| ≤ spread x y z ∧ |z-y| ≤ spread x y z ∧ |x-z| ≤ spread x y z := by
  let lo := min x (min y z)
  let hi := max x (max y z)
  have lx : lo ≤ x := min_le_left _ _
  have ly : lo ≤ y := (min_le_right x (min y z)).trans (min_le_left _ _)
  have lz : lo ≤ z := (min_le_right x (min y z)).trans (min_le_right _ _)
  have hx : x ≤ hi := le_max_left _ _
  have hy : y ≤ hi := (le_max_left y z).trans (le_max_right _ _)
  have hz : z ≤ hi := (le_max_right y z).trans (le_max_right _ _)
  change |y-x| ≤ hi-lo ∧ |z-y| ≤ hi-lo ∧ |x-z| ≤ hi-lo
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩ <;> omega

/-- A nonconstant integral projection forces a full A+B spread. -/
theorem spread_lower {A B x y z u v w : ℤ} (hA : 0 < A) (hB : 0 < B)
    (h0 : A*y-B*x = u) (h1 : A*z-B*y = v) (h2 : A*x-B*z = w)
    (nonconstant : u ≠ v ∨ v ≠ w) : A+B ≤ spread u v w := by
  have nz : y-x ≠ 0 ∨ z-y ≠ 0 ∨ x-z ≠ 0 := by
    by_contra! zero
    have hxy : y=x := by omega
    have hxz : z=x := by omega
    simp only [hxy,hxz] at h0 h1 h2
    exact nonconstant.elim (fun h => h (h0.symm.trans h1)) (fun h => h (h1.symm.trans h2))
  obtain ⟨d0,d1,d2⟩ := span_pairs u v w
  rcases crossing (by ring : (y-x)+(z-y)+(x-z)=0) nz with flip | flip | flip
  · have d : A*(z-y)-B*(y-x)=v-u := by linear_combination h1-h0
    have gap := weighted_gap hA hB flip
    rw [d] at gap
    exact gap.trans d0
  · have d : A*(x-z)-B*(z-y)=w-v := by linear_combination h2-h1
    have gap := weighted_gap hA hB flip
    rw [d] at gap
    exact gap.trans d1
  · have d : A*(y-x)-B*(x-z)=u-w := by linear_combination h0-h2
    have gap := weighted_gap hA hB flip
    rw [d] at gap
    exact gap.trans d2

/-- The threshold excludes every integer solution of the projected recurrence. -/
theorem no_integral_projection {A B u v w : ℤ} (hA : 0 < A) (hB : 0 < B)
    (nonconstant : u ≠ v ∨ v ≠ w) (short : spread u v w < A+B) :
    ¬∃ x y z : ℤ, A*y-B*x=u ∧ A*z-B*y=v ∧ A*x-B*z=w := by
  rintro ⟨x,y,z,h0,h1,h2⟩
  exact (not_le_of_gt short) (spread_lower hA hB h0 h1 h2 nonconstant)

/-- This spread is attained by the difference profile from states (1, 0, 0). -/
theorem spread_sharp {A B : ℤ} (hA : 0 < A) (hB : 0 < B) :
    spread (-B) 0 A = A+B := by
  simp only [spread, max_eq_right hA.le, min_eq_left hA.le,
    max_eq_right (show -B≤A by omega), min_eq_left (show -B≤0 by omega)]
  omega

/-- Exact integral feasibility for the two nonconstant state coordinates. -/
theorem difference_integrality_iff {A B u v : ℤ} (hA : 0 < A) (hB : 0 < B)
    (coprime : IsCoprime A (modulus A B)) :
    (∃ x y : ℤ, u=A*y-(A+B)*x ∧ v=-A*x-B*y) ↔ modulus A B ∣ B*u+A*v := by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    refine ⟨-x,?_⟩
    rw [hx,hy]
    unfold modulus
    ring
  · rintro ⟨x,hx⟩
    have hm : modulus A B ≠ 0 := by
      have positive : 0 < modulus A B := by unfold modulus; positivity
      exact ne_of_gt positive
    let n := A*u-(A+B)*v
    have hmultiple : A*n = modulus A B*(u-(A+B)*x) := by
      calc
        _ = modulus A B*u-(A+B)*(B*u+A*v) := by dsimp [n,modulus]; ring
        _ = _ := by rw [hx]; ring
    obtain ⟨a,b,bezout⟩ := coprime
    let y := a*(u-(A+B)*x)+b*n
    have hy : n = modulus A B*y := by
      calc
        _ = (a*A+b*modulus A B)*n := by rw [bezout,one_mul]
        _ = a*(A*n)+b*modulus A B*n := by ring
        _ = _ := by rw [hmultiple]; dsimp [y]; ring
    refine ⟨-x,y,?_,?_⟩
    · apply mul_left_cancel₀ hm
      calc
        _ = A*n+(A+B)*(B*u+A*v) := by dsimp [n,modulus]; ring
        _ = _ := by rw [hx,hy]; ring
    · apply mul_left_cancel₀ hm
      calc
        _ = A*(B*u+A*v)-B*n := by dsimp [n,modulus]; ring
        _ = _ := by rw [hx,hy]; ring

/-- The order-one and order-three residue tests together recover the
three integral class sums. -/
theorem projection_integrality_iff {A B u v w : ℤ} (hA : 0 < A) (hB : 0 < B)
    (coprime : IsCoprime A (modulus A B)) (three : IsCoprime (3:ℤ) (A-B)) :
    (∃ x y z : ℤ, A*y-B*x=u ∧ A*z-B*y=v ∧ A*x-B*z=w) ↔
      (modulus A B ∣ B*(u-w)+A*(v-w)) ∧ (A-B ∣ u+v+w) := by
  constructor
  · rintro ⟨x,y,z,h0,h1,h2⟩
    constructor
    · refine (difference_integrality_iff hA hB coprime).mp ⟨x-z,y-z,?_,?_⟩
      · linear_combination h2-h0
      · linear_combination h2-h1
    · refine ⟨x+y+z,?_⟩
      linear_combination -h0-h1-h2
  · rintro ⟨diff,⟨m,hm⟩⟩
    obtain ⟨X,Y,hx,hy⟩ := (difference_integrality_iff hA hB coprime).mpr diff
    let base := w-A*X
    have budget : 3*base = (A-B)*(m-X-Y) := by
      dsimp only [base]
      linear_combination hm-hx-hy
    obtain ⟨a,b,bezout⟩ := three
    let z := a*(m-X-Y)+b*base
    have hz : base = (A-B)*z := by
      calc
        _ = (a*3+b*(A-B))*base := by rw [bezout,one_mul]
        _ = a*(3*base)+b*(A-B)*base := by ring
        _ = _ := by rw [budget]; dsimp only [z]; ring
    dsimp only [base] at hz
    refine ⟨z+X,z+Y,z,?_,?_,?_⟩
    · linear_combination -hz-hx
    · linear_combination -hz-hy
    · linear_combination -hz

/-- Adding an admissible load to a smallest bin preserves a bound on spread. -/
theorem add_to_smallest {x y z amount bound : ℤ}
    (hxy : x≤y) (hxz : x≤z) (hn : 0≤amount) (ha : amount≤bound)
    (hy : y-x≤bound) (hz : z-x≤bound) :
    spread (x+amount) y z ≤ bound := by
  have floor : x ≤ min (x+amount) (min y z) := le_min (by omega) (le_min hxy hxz)
  have ceiling : max (x+amount) (max y z) ≤ x+bound :=
    max_le (by omega) (max_le (by omega) (by omega))
  unfold spread
  omega

private theorem two_three : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩

/-- The projected residue tests apply with the two actual block weights. -/
theorem power_projection_iff {p q : ℕ} (hq : 0<q) {u v w : ℤ} :
    let A := (2:ℤ)^p
    let B := (3:ℤ)^q
    (∃ x y z : ℤ, A*y-B*x=u ∧ A*z-B*y=v ∧ A*x-B*z=w) ↔
      (modulus A B ∣ B*(u-w)+A*(v-w)) ∧ (A-B ∣ u+v+w) := by
  let A := (2:ℤ)^p
  let B := (3:ℤ)^q
  have powCoprime : IsCoprime A B := two_three.pow_left.pow_right
  have modCoprime : IsCoprime A (modulus A B) := by
    obtain ⟨a,b,h⟩ := (powCoprime.pow_right : IsCoprime A (B^2))
    refine ⟨a-b*(A+B),b,?_⟩
    unfold modulus
    linear_combination h
  have threeCoprime : IsCoprime (3:ℤ) (A-B) := by
    obtain ⟨a,b,h⟩ := (two_three.symm.pow_right : IsCoprime (3:ℤ) A)
    obtain ⟨r,hr⟩ : ∃ r : ℕ, q=r+1 := ⟨q-1,by omega⟩
    refine ⟨a+b*3^r,b,?_⟩
    have bform : B=3^r*3 := by dsimp only [B]; rw [hr,pow_succ]
    rw [bform]
    linear_combination h
  exact projection_integrality_iff (by positivity) (by positivity) modCoprime threeCoprime

#print axioms projection_integrality_iff
#print axioms add_to_smallest
#print axioms power_projection_iff

#print axioms spread_lower
#print axioms no_integral_projection
#print axioms spread_sharp
#print axioms difference_integrality_iff

end CollatzConjecture.CycleOrderThree
