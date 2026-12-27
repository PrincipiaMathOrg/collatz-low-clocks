import Mathlib

/- Optimal paired clocks beyond M on N = 16, staged valuation core
(part lean-123fedb21fbc; note n-9c72ecec28).

Setup from the part: positive `x`, `3^11 * x + 473632 = 2^M * s`,
`M ≥ 32`, `s` positive odd.  Since `473632 = 32 * 14801` with
`14801` odd and `2^M * s` is divisible by `2^32`, the difference
`3^11 * x = 2^M * s - 473632` has exact 2-adic valuation `5`;
as `3^11` is odd, `v₂(x) = 5` exactly, in particular
`x ≡ 32 [ZMOD 64]`.  Also the K = 3 return classes
`H ≡ 4 or 6 [ZMOD 8]` are classified.

NOT established here: no raw merger by M + K, the sharp earliest
return criteria, fixed e,r obstruction, cofinality, paying
refinements, and any transfer to noDivergentOrbit /
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.PairedClockValuation

/-- `473632 = 32 * 14801` with `14801` odd: exact valuation 5. -/
theorem const_factor : (473632 : ℤ) = 32 * 14801 ∧ ¬ (2 ∣ (14801 : ℤ)) := by
  norm_num

/-- From `3^11 * x + 473632 = 2^M * s` with `M ≥ 32` and `s` odd,
`x = 32 * t` with `t` odd. -/
theorem exists_odd_factor {x s : ℤ} {M : ℕ}
    (hM : 32 ≤ M) (hs : ¬ (2 ∣ s))
    (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s) :
    ∃ t : ℤ, x = 32 * t ∧ ¬ (2 ∣ t) := by
  -- 2^M * s = 32 * (2^(M-5) * s), and 2^(M-5) * s is even.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M = k + 32 := ⟨M - 32, by omega⟩
  subst hk
  have hpow : (2 : ℤ) ^ (k + 32) * s = 32 * (2 ^ (k + 27) * s) := by
    rw [pow_add, pow_add]
    norm_num
    ring
  rw [hpow] at heq
  -- 3^11 * x = 32 * (2^(k+27) * s - 14801), bracket odd.
  have hodd : ¬ (2 ∣ (2 : ℤ) ^ (k + 27) * s - 14801) := by
    intro hdvd
    have heven : (2 : ℤ) ∣ 2 ^ (k + 27) * s := by
      apply Dvd.dvd.mul_right _ s
      exact ⟨2 ^ (k + 26), by rw [pow_succ]; ring⟩
    have : (2 : ℤ) ∣ 14801 := by
      have h := dvd_sub heven hdvd
      convert h using 1
      ring
    norm_num at this
  have hx32 : (32 : ℤ) ∣ 3 ^ 11 * x := by
    refine ⟨2 ^ (k + 27) * s - 14801, ?_⟩
    linarith [heq]
  -- 32 coprime to 3^11, so 32 ∣ x.
  have hcop : IsCoprime (32 : ℤ) (3 ^ 11) := by norm_num
  obtain ⟨t, ht⟩ : (32 : ℤ) ∣ x := hcop.dvd_of_dvd_mul_left hx32
  refine ⟨t, ht, ?_⟩
  intro ht2
  obtain ⟨u, hu⟩ := ht2
  -- Then 3^11 * x is divisible by 64, but equals 32 * odd.
  have h64 : (64 : ℤ) ∣ 3 ^ 11 * x := by
    refine ⟨3 ^ 11 * u, ?_⟩
    rw [ht, hu]; ring
  have hval : 3 ^ 11 * x = 32 * (2 ^ (k + 27) * s - 14801) := by
    linarith [heq]
  rw [hval] at h64
  obtain ⟨v, hv⟩ := h64
  have : (2 : ℤ) ^ (k + 27) * s - 14801 = 2 * v := by linarith [hv]
  exact hodd ⟨v, this⟩

/-- In particular `x ≡ 32 [ZMOD 64]`: `32 ∣ x` but `64 ∤ x`. -/
theorem x_mod64 {x s : ℤ} {M : ℕ}
    (hM : 32 ≤ M) (hs : ¬ (2 ∣ s))
    (heq : 3 ^ 11 * x + 473632 = 2 ^ M * s) :
    x ≡ 32 [ZMOD 64] := by
  obtain ⟨t, ht, htodd⟩ := exists_odd_factor hM hs heq
  obtain ⟨u, hu⟩ : ∃ u : ℤ, t = 2 * u + 1 := by
    rcases Int.even_or_odd t with he | ho
    · obtain ⟨u, hu⟩ := he; exact absurd ⟨u, by omega⟩ htodd
    · obtain ⟨u, hu⟩ := ho
      exact ⟨u, by omega⟩
  rw [ht, hu]
  unfold Int.ModEq
  omega

/-- The K = 3 return classes: `H ≡ 4 or 6 [ZMOD 8]` iff `H` is
even and `H ≢ 0, 2 [ZMOD 8]`. -/
theorem return_class_iff {H : ℤ} :
    (H ≡ 4 [ZMOD 8] ∨ H ≡ 6 [ZMOD 8]) ↔
      (2 ∣ H) ∧ ¬ (H ≡ 0 [ZMOD 8]) ∧ ¬ (H ≡ 2 [ZMOD 8]) := by
  constructor
  · rintro (h | h)
    · refine ⟨⟨4 * (H / 8) + 2, by unfold Int.ModEq at h; omega⟩, ?_, ?_⟩ <;>
        · intro h0; unfold Int.ModEq at h h0; omega
    · refine ⟨⟨4 * (H / 8) + 3, by unfold Int.ModEq at h; omega⟩, ?_, ?_⟩ <;>
        · intro h0; unfold Int.ModEq at h h0; omega
  · rintro ⟨h2, h0, h2'⟩
    obtain ⟨c, hc⟩ := h2
    have hmod : H % 8 = 0 ∨ H % 8 = 2 ∨ H % 8 = 4 ∨ H % 8 = 6 := by
      omega
    rcases hmod with h | h | h | h
    · exact absurd (by unfold Int.ModEq; omega) h0
    · exact absurd (by unfold Int.ModEq; omega) h2'
    · exact Or.inl (by unfold Int.ModEq; omega)
    · exact Or.inr (by unfold Int.ModEq; omega)

/-- Horizon arithmetic used by the sharp criteria: the paying
horizons `M + 7K + 46` and `M + 13K + 61` strictly exceed the
obstruction horizon `M + K` for `K ≥ 1`, and `M + 13K + 61`
exceeds `M + 7K + 46`. -/
theorem horizon_order {M K : ℕ} (hK : 1 ≤ K) :
    M + K < M + 7 * K + 46 ∧ M + 7 * K + 46 < M + 13 * K + 61 := by
  omega

end CollatzConjecture.PairedClockValuation
