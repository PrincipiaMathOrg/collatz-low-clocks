import Mathlib
import Collatz.Community.Routes.CyclotomicZeroForcing

/-!
# Common factors across zero-forcing frequency stretches

Audit N12 of norm-comparison.md. Coprimality of powers of 2 and 3 forces
both cleared endpoints to be multiples of one element of their subring.
No unique factorization or cancellation inside the subring is required.
The route import exposes the registered statement for build-server comparison;
the proofs below use only the ring and field laws from Mathlib.
-/

namespace CollatzConjecture.CyclotomicZeroForcing

section Ring
variable {R : Type*} [CommRing R]

/-- A coprime homogeneous relation has a common factor, even in a ring with zero divisors. -/
theorem coprime_common_factor (a c X Y : R) (hcop : IsCoprime a c)
    (hrel : a * Y = c * X) :
    ∃ α : R, X = a * α ∧ Y = c * α := by
  obtain ⟨u, v, hunit⟩ := hcop
  refine ⟨u * X + v * Y, ?_, ?_⟩
  · linear_combination -X * hunit - v * hrel
  · linear_combination -Y * hunit + u * hrel

/-- A nonzero first endpoint makes the common factor nonzero. -/
theorem nonzero_coprime_common_factor (a c X Y : R) (hcop : IsCoprime a c)
    (hrel : a * Y = c * X) (hX : X ≠ 0) :
    ∃ α : R, α ≠ 0 ∧ X = a * α ∧ Y = c * α := by
  obtain ⟨α, hstart, hend⟩ := coprime_common_factor a c X Y hcop hrel
  refine ⟨α, ?_, hstart, hend⟩
  intro hzero
  exact hX (by simpa [hzero] using hstart)

/-- The Bezout identity -2 + 3 = 1 supplies all dyadic/ternary power pairs. -/
theorem two_three_powers_coprime (E L : ℕ) :
    IsCoprime ((2 : R) ^ E) ((3 : R) ^ L) := by
  have h23 : IsCoprime (2 : R) 3 := ⟨-1, 1, by ring⟩
  exact h23.pow_left.pow_right

/-- Compose a finite homogeneous stretch with arbitrary natural dyadic increments. -/
theorem homogeneous_endpoint (e : ℕ → ℕ) (Y : ℕ → R) (L : ℕ)
    (hrec : ∀ t < L, (2 : R) ^ (e t) * Y (t + 1) = 3 * Y t) :
    (2 : R) ^ (∑ t ∈ Finset.range L, e t) * Y L =
      (3 : R) ^ L * Y 0 := by
  revert hrec
  induction L with
  | zero => intro hrec; simp
  | succ L ih =>
    intro hrec
    have hprev := ih (fun t ht => hrec t (Nat.lt_succ_of_lt ht))
    have hlast := hrec L (Nat.lt_succ_self L)
    rw [Finset.sum_range_succ, pow_add, pow_succ]
    calc
      (2 : R) ^ (∑ t ∈ Finset.range L, e t) * (2 : R) ^ (e L) * Y (L + 1) =
          (2 : R) ^ (∑ t ∈ Finset.range L, e t) *
            ((2 : R) ^ (e L) * Y (L + 1)) := by ring
      _ = (2 : R) ^ (∑ t ∈ Finset.range L, e t) * (3 * Y L) := by rw [hlast]
      _ = 3 * ((2 : R) ^ (∑ t ∈ Finset.range L, e t) * Y L) := by ring
      _ = 3 * ((3 : R) ^ L * Y 0) := by rw [hprev]
      _ = _ := by ring

/-- Vanishing forcing gives the homogeneous endpoint relation. -/
theorem endpoint_of_zero_forcing (e : ℕ → ℕ) (Y V : ℕ → R) (L : ℕ)
    (hrec : ∀ t < L, (2 : R) ^ (e t) * Y (t + 1) = 3 * Y t + V t)
    (hzero : ∀ t < L, V t = 0) :
    (2 : R) ^ (∑ t ∈ Finset.range L, e t) * Y L =
      (3 : R) ^ L * Y 0 := by
  apply homogeneous_endpoint e Y L
  intro t ht
  simpa only [hzero t ht, add_zero] using hrec t ht

end Ring

/-- The exact cleared-endpoint assertion of audited claim N12, for any subring. -/
theorem exists_nonzero_common_factor
    {K : Type*} [Field K] (A : Subring K) (E L : ℕ) (b x y : K)
    (hb : b ≠ 0) (hx : x ≠ 0)
    (hstart : b * x ∈ A) (hend : b * y ∈ A)
    (hrel : (2 : K) ^ E * y = (3 : K) ^ L * x) :
    ∃ α : A, α ≠ 0 ∧
      b * x = (2 : K) ^ E * (α : K) ∧
      b * y = (3 : K) ^ L * (α : K) := by
  let X : A := ⟨b * x, hstart⟩
  let Y : A := ⟨b * y, hend⟩
  have hscaled : (2 : K) ^ E * (b * y) = (3 : K) ^ L * (b * x) := by
    linear_combination b * hrel
  have htwo : ((2 : A) : K) = (2 : K) := map_natCast A.subtype 2
  have hthree : ((3 : A) : K) = (3 : K) := map_natCast A.subtype 3
  have hrelA : (2 : A) ^ E * Y = (3 : A) ^ L * X := by
    apply Subtype.ext
    simpa [X, Y, htwo, hthree] using hscaled
  have hX : X ≠ 0 := by
    intro hz
    have hzK := congrArg (fun z : A => (z : K)) hz
    exact (mul_ne_zero hb hx) (by simpa [X] using hzK)
  obtain ⟨α, hα, hαstart, hαend⟩ :=
    nonzero_coprime_common_factor ((2 : A) ^ E) ((3 : A) ^ L) X Y
      (two_three_powers_coprime E L) hrelA hX
  refine ⟨α, hα, ?_, ?_⟩
  · simpa [X, htwo] using congrArg (fun z : A => (z : K)) hαstart
  · simpa [Y, hthree] using congrArg (fun z : A => (z : K)) hαend

/-- The finite recurrence and endpoint integrality together produce the common factor. -/
theorem common_factor_of_zero_forcing
    {K : Type*} [Field K] (A : Subring K) (e : ℕ → ℕ) (Y V : ℕ → K)
    (L : ℕ) (b : K) (hb : b ≠ 0) (hactive : Y 0 ≠ 0)
    (hstart : b * Y 0 ∈ A) (hend : b * Y L ∈ A)
    (hrec : ∀ t < L, (2 : K) ^ (e t) * Y (t + 1) = 3 * Y t + V t)
    (hzero : ∀ t < L, V t = 0) :
    ∃ α : A, α ≠ 0 ∧
      b * Y 0 = (2 : K) ^ (∑ t ∈ Finset.range L, e t) * (α : K) ∧
      b * Y L = (3 : K) ^ L * (α : K) := by
  exact exists_nonzero_common_factor A (∑ t ∈ Finset.range L, e t) L b (Y 0) (Y L)
    hb hactive hstart hend (endpoint_of_zero_forcing e Y V L hrec hzero)

#print axioms coprime_common_factor
#print axioms nonzero_coprime_common_factor
#print axioms two_three_powers_coprime
#print axioms homogeneous_endpoint
#print axioms endpoint_of_zero_forcing
#print axioms exists_nonzero_common_factor
#print axioms common_factor_of_zero_forcing

end CollatzConjecture.CyclotomicZeroForcing
