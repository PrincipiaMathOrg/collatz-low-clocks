import Mathlib.Tactic.Ring

namespace CollatzConjecture.BorcherdsForestSelector

/-- The previous divisor sum at a prime power, with value zero at exponent zero. -/
private def geom (p : ℤ) : ℕ → ℤ
  | 0 => 0
  | a+1 => p * geom p a + 1

private theorem lastTerm (p : ℤ) (a : ℕ) : geom p (a+1) - geom p a = p^a := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    calc
      geom p (a+1+1) - geom p (a+1) = p * (geom p (a+1) - geom p a) := by
        simp only [geom]
        ring
      _ = p^(a+1) := by rw [ih, pow_succ]; ring

/-- At a positive gap, k contains the signed coefficient at primes other than 2 and 3.
    At 2 and 3 use the literal four divisor-sum oldforms at 1,2,3,6. -/
def readings (a b : ℕ) (k : ℤ) : ℤ × ℤ :=
  let term := fun i j => k * geom 2 i * geom 3 j
  (term (a+1) (b+1) - term a (b+1) - term (a+1) b + term a b,
   term (a+1) (b+1) - 2 * term a (b+1) - 3 * term (a+1) b + 6 * term a b)

theorem readings_eq (a b : ℕ) (k : ℤ) :
    readings a b k = (k * 2^a * 3^b, k) := by
  apply Prod.ext
  · calc
      (readings a b k).1 = k * (geom 2 (a+1) - geom 2 a) *
          (geom 3 (b+1) - geom 3 b) := by unfold readings; dsimp; ring
      _ = _ := by rw [lastTerm, lastTerm]
  · change k * geom 2 (a+1) * geom 3 (b+1) - _ - _ + _ = k
    simp only [geom]
    ring

/-- Signed divisibility test for physical charge coefficients. -/
def accepts (M : ℤ) (v : ℤ × ℤ) : Prop := v.2 ≠ 0 ∧ M*v.2 ∣ v.1

theorem positive_gap (a b : ℕ) (M k : ℤ) (hk : k ≠ 0) :
    accepts M (readings a b k) ↔ M ∣ (2:ℤ)^a * 3^b := by
  rw [readings_eq]
  constructor
  · rintro ⟨_, c, hc⟩
    refine ⟨c, mul_left_cancel₀ hk ?_⟩
    change k * 2^a * 3^b = M * k * c at hc
    calc
      k*((2:ℤ)^a*3^b) = k*2^a*3^b := by ring
      _ = M*k*c := hc
      _ = k*(M*c) := by ring
  · rintro ⟨c,hc⟩
    refine ⟨hk,c,?_⟩
    change k*2^a*3^b = M*k*c
    calc
      k*2^a*3^b = k*((2:ℤ)^a*3^b) := by ring
      _ = M*k*c := by rw [hc]; ring

theorem vacuum_and_earlier (M : ℤ) :
    accepts M (0,-32) ∧ ¬ accepts M (0,0) := by
  constructor
  · exact ⟨by decide, dvd_zero _⟩
  · exact fun h => h.1 rfl

/-- Physical degree above a least charge, including the zero-gap buyer. -/
theorem on_ray (A s t r m : ℕ) (hs : 0 < s) :
    (A + s*r ≤ A + s*t ∧ s*m ∣ (A+s*t)-(A+s*r)) ↔
      ∃ j, t = r + m*j := by
  constructor
  · rintro ⟨le, j, eq⟩
    refine ⟨j,Nat.eq_of_mul_eq_mul_left hs ?_⟩
    have sum := Nat.sub_add_cancel le
    rw [eq] at sum
    calc
      s*t = s*m*j + s*r := by omega
      _ = s*(r+m*j) := by ring
  · rintro ⟨j,rfl⟩
    have eq : A+s*(r+m*j) = A+s*r+s*m*j := by ring
    rw [eq]
    exact ⟨by omega, j, by omega⟩

/-- A proved charge-to-leaf equivalence composes with the original wallet at each leaf.
    The parameter and all premises of each local proof stay inside the leaf predicate. -/
theorem discharge {ι : Type} (piece read : ι → ℕ → Prop) (goal : ℕ → Prop)
    (cover : ∀ t, ∃ i, piece i t)
    (selects : ∀ i t, read i t ↔ piece i t)
    (paid : ∀ i t, piece i t → goal t) (t : ℕ) :
    ∃ i, read i t ∧ goal t := by
  obtain ⟨i,h⟩ := cover t
  exact ⟨i,(selects i t).2 h,paid i t h⟩

#print axioms readings_eq
#print axioms positive_gap
#print axioms vacuum_and_earlier
#print axioms on_ray
end CollatzConjecture.BorcherdsForestSelector
