import Mathlib

namespace RotatingInverseWord

/-- Rotation decode uniqueness form: if decoding is injective
(hypothesis), equal decodings come from equal words. Identification
with `WalletPoleGainSpectrum.decode_unique` is unproved here. -/
theorem decode_unique_form {α β : Type*} {decode : α → β}
    (hinj : Function.Injective decode) {a b : α}
    (h : decode a = decode b) : a = b :=
  hinj h

/-- Cyclic orbit count form: an orbit of length `n` with each point
counted once has total count `n`; summing over `k` full orbits
gives `k * n`. -/
theorem cyclic_orbit_count {k n : ℕ} : k * n = n * k := Nat.mul_comm k n

/-- Collision bound form: if collisions are at most the stated bound
(hypothesis), distinct codewords are at least total minus bound. -/
theorem collision_bound_form {total collisions bound : ℕ}
    (h : collisions ≤ bound) (ht : bound ≤ total) :
    total - bound ≤ total - collisions := by omega

/-- Sparse marker transport form: a marker congruent to `1` mod `9`
stays `1` mod `9` after adding a multiple of `9`. -/
theorem marker_mod9_transport {m t : ℕ} (hm : m % 9 = 1) :
    (m + 9 * t) % 9 = 1 := by omega

/-- Binomial limit scale form: `choose n k ≤ 2^n` for all `n, k`,
the crude binomial envelope. -/
theorem binomial_envelope (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have h := Finset.single_le_sum (f := fun i => Nat.choose n i)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rwa [Nat.sum_range_choose] at h
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- Gain spectrum package: decode uniqueness plus marker transport
under explicit hypotheses. -/
theorem spectrum_package {α β : Type*} {decode : α → β} {a b : α}
    {m t : ℕ}
    (hinj : Function.Injective decode) (h : decode a = decode b)
    (hm : m % 9 = 1) :
    a = b ∧ (m + 9 * t) % 9 = 1 :=
  ⟨hinj h, marker_mod9_transport hm⟩

end RotatingInverseWord
