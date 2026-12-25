import Collatz.Community.Ledger.MersenneCrossed52FiberCore

/- Exact prefix cash boundary, integer core slice
   (lean-1e58de8b651e), formalizing the exact-boundary
   algebra of n-0f5300f6d4: with K = 196609,
   2^h * w = 17 + 243 * k, the window hypothesis
   (27 * K * 3^q + 2 * 2^q) * 2^n < w * 2^q, an affine
   representation 2^i * Y = 3^(h+2+o) * w + D of the
   i-th shortcut iterate Y, and the signed intercept
   bounds -2^i <= D and 2^q * D <= 2^i * (3^q - 2^q)
   (the cleared-denominator form of
   -1 <= c <= (3/2)^o - 1 for o <= q), the direct
   payment test K * Y <= 10 + 144 * k holds iff
   27 * K * 3^(h+2+o) < 16 * 2^(h+i).
   NOT established: deriving the affine representation
   and intercept bounds from shortcutStep iteration,
   the LowerCash150 lower arm, or the
   TriplingOneFamilySparseRequests.interval
   identification. Collatz is not proved; the
   remainder is released open. -/

namespace ExactPrefixCashCore

/-- The boundary bracket is odd, hence nonzero: an even
    term minus an odd term. -/
theorem bracket_odd (h i o : ℕ) :
    Odd ((16 * 2 ^ (h + i) : ℤ) - 27 * 196609 * 3 ^ (h + 2 + o)) := by
  have heven : Even ((16 * 2 ^ (h + i) : ℤ)) :=
    ⟨8 * 2 ^ (h + i), by ring⟩
  have hodd : Odd ((27 * 196609 * 3 ^ (h + 2 + o) : ℤ)) := by
    apply Odd.mul
    · decide
    · exact Odd.pow (by decide)
  have := (hodd.sub_even heven).neg
  rwa [neg_sub] at this

set_option maxHeartbeats 0 in
/-- Exact direct-payment boundary: under the window
    hypothesis, the affine representation of the
    iterate, and the signed intercept bounds, the
    payment test is exactly the integer boundary
    crossing, for every prefix odd count o. -/
theorem exact_boundary {h w k n q i o Y : ℕ} {D : ℤ}
    (hv : 2 ^ h * w = 17 + 243 * k)
    (hwin : (27 * 196609 * 3 ^ q + 2 * 2 ^ q) * 2 ^ n < w * 2 ^ q)
    (hi : i ≤ n)
    (hrep : (2 ^ i : ℤ) * Y = 3 ^ (h + 2 + o) * w + D)
    (hDlo : -(2 ^ i : ℤ) ≤ D)
    (hDhi : (2 ^ q : ℤ) * D ≤ 2 ^ i * (3 ^ q - 2 ^ q)) :
    196609 * Y ≤ 10 + 144 * k ↔
      27 * 196609 * 3 ^ (h + 2 + o) < 16 * 2 ^ (h + i) := by
  -- Positivity facts.
  have hwpos : 0 < w := by
    by_contra hw
    have : w = 0 := Nat.eq_zero_of_not_pos hw
    simp [this] at hwin
  have h2i : (0 : ℤ) < 2 ^ i := by positivity
  have h2q : (0 : ℤ) < 2 ^ q := by positivity
  have h2n : (0 : ℤ) < 2 ^ n := by positivity
  have h3q : (0 : ℤ) < 3 ^ q := by positivity
  have h2iq : (2 : ℤ) ^ i ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) hi
  have h32q : (2 : ℤ) ^ q ≤ 3 ^ q :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) q
  -- Cast hypotheses.
  have hvz : (2 ^ h : ℤ) * w = 17 + 243 * k := by exact_mod_cast hv
  have hwinz : ((27 * 196609 * 3 ^ q + 2 * 2 ^ q) * 2 ^ n : ℤ)
      < w * 2 ^ q := by exact_mod_cast hwin
  -- The bracket and remainder.
  set A : ℤ := 16 * 2 ^ (h + i) - 27 * 196609 * 3 ^ (h + 2 + o) with hA
  set R : ℤ := 2 ^ (i + 1) + 27 * 196609 * D with hR
  have hAodd : Odd A := bracket_odd h i o
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0] at hAodd
    exact (by decide : ¬ Odd (0 : ℤ)) hAodd
  -- Key identity: 27 * 2^i * (B - K * Y) = A * w - R.
  have hB : (27 : ℤ) * (10 + 144 * k) = 16 * (2 ^ h * w) - 2 := by
    rw [hvz]; ring
  have hpow : (2 : ℤ) ^ (h + i) = 2 ^ h * 2 ^ i := pow_add 2 h i
  have hkey : 27 * 2 ^ i * ((10 + 144 * k : ℤ) - 196609 * Y)
      = A * w - R := by
    have h1 : 27 * 2 ^ i * ((10 + 144 * k : ℤ) - 196609 * Y)
        = 2 ^ i * (27 * (10 + 144 * k))
          - 27 * 196609 * (2 ^ i * Y) := by ring
    rw [h1, hB, hrep]
    rw [hA, hR, hpow]
    ring
  -- Remainder bound: -w < R < w.
  have hfactor : (0 : ℤ) < 27 * 196609 * 3 ^ q + 2 * 2 ^ q := by
    positivity
  have hRhi : R < w := by
    have step1 : (2 ^ q : ℤ) * R
        ≤ 2 ^ i * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) := by
      have hmul := mul_le_mul_of_nonneg_left hDhi
        (by norm_num : (0 : ℤ) ≤ 27 * 196609)
      have hpowiq : (2 : ℤ) ^ (i + 1) * 2 ^ q
          = 2 ^ i * (2 * 2 ^ q) := by
        rw [pow_succ]; ring
      nlinarith [hmul, hpowiq, h2i, h2q]
    have step2 : (2 ^ i : ℤ) * (27 * 196609 * 3 ^ q + 2 * 2 ^ q)
        ≤ 2 ^ n * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) :=
      mul_le_mul_of_nonneg_right h2iq (le_of_lt hfactor)
    have step3 : (2 ^ q : ℤ) * R < 2 ^ q * w := by
      calc (2 ^ q : ℤ) * R
          ≤ 2 ^ n * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) :=
            le_trans step1 step2
        _ = (27 * 196609 * 3 ^ q + 2 * 2 ^ q) * 2 ^ n := by ring
        _ < w * 2 ^ q := hwinz
        _ = 2 ^ q * w := by ring
    exact lt_of_mul_lt_mul_left step3 (le_of_lt h2q)
  have hRlo : -w < R := by
    have hRge : (2 : ℤ) ^ (i + 1) - 27 * 196609 * 2 ^ i ≤ R := by
      rw [hR]
      nlinarith [hDlo]
    have hpowiq : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by
      rw [pow_succ]; ring
    have hnegR : -R ≤ 2 ^ i * (27 * 196609 - 2) := by
      rw [hpowiq] at hRge
      linarith
    have hcoeff : (2 ^ q : ℤ) * (27 * 196609 - 2)
        ≤ 27 * 196609 * 3 ^ q + 2 * 2 ^ q := by
      nlinarith [h32q, h2q]
    have step1 : (2 ^ q : ℤ) * (-R)
        ≤ 2 ^ n * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) := by
      calc (2 ^ q : ℤ) * (-R)
          ≤ 2 ^ q * (2 ^ i * (27 * 196609 - 2)) :=
            mul_le_mul_of_nonneg_left hnegR (le_of_lt h2q)
        _ = 2 ^ i * (2 ^ q * (27 * 196609 - 2)) := by ring
        _ ≤ 2 ^ i * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) :=
            mul_le_mul_of_nonneg_left hcoeff (le_of_lt h2i)
        _ ≤ 2 ^ n * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) :=
            mul_le_mul_of_nonneg_right h2iq (le_of_lt hfactor)
    have step2 : (2 ^ q : ℤ) * (-R) < 2 ^ q * w := by
      calc (2 ^ q : ℤ) * (-R)
          ≤ 2 ^ n * (27 * 196609 * 3 ^ q + 2 * 2 ^ q) := step1
        _ = (27 * 196609 * 3 ^ q + 2 * 2 ^ q) * 2 ^ n := by ring
        _ < w * 2 ^ q := hwinz
        _ = 2 ^ q * w := by ring
    have := lt_of_mul_lt_mul_left step2 (le_of_lt h2q)
    linarith
  -- Sign argument.
  constructor
  · intro hpay
    have hdiff : (0 : ℤ) ≤ (10 + 144 * k : ℤ) - 196609 * Y := by
      have hcast : ((196609 * Y : ℕ) : ℤ) ≤ ((10 + 144 * k : ℕ) : ℤ) := by
        exact_mod_cast hpay
      push_cast at hcast
      linarith
    have hge : R ≤ A * w := by
      have hnonneg : (0 : ℤ)
          ≤ 27 * 2 ^ i * ((10 + 144 * k : ℤ) - 196609 * Y) := by
        positivity
      rw [hkey] at hnonneg
      linarith
    have hApos : 0 < A := by
      by_contra hA
      have hAle : A ≤ -1 := by omega
      have : A * w ≤ -w := by
        have hwz : (0 : ℤ) < w := by exact_mod_cast hwpos
        nlinarith [hAle, hwz]
      linarith
    have hcast : ((27 * 196609 * 3 ^ (h + 2 + o) : ℕ) : ℤ)
        < ((16 * 2 ^ (h + i) : ℕ) : ℤ) := by
      push_cast
      rw [hA] at hApos
      linarith
    exact_mod_cast hcast
  · intro hcross
    have hApos : 0 < A := by
      have hcast : ((27 * 196609 * 3 ^ (h + 2 + o) : ℕ) : ℤ)
          < ((16 * 2 ^ (h + i) : ℕ) : ℤ) := by exact_mod_cast hcross
      push_cast at hcast
      rw [hA]
      linarith
    have hgt : R < A * w := by
      have hwz : (0 : ℤ) < w := by exact_mod_cast hwpos
      have hAge : (1 : ℤ) ≤ A := hApos
      nlinarith [hRhi, hAge, hwz]
    have hdiff : (0 : ℤ) < (10 + 144 * k : ℤ) - 196609 * Y := by
      have hpos : (0 : ℤ)
          < 27 * 2 ^ i * ((10 + 144 * k : ℤ) - 196609 * Y) := by
        rw [hkey]; linarith
      by_contra hle
      have hle : (10 + 144 * k : ℤ) - 196609 * Y ≤ 0 :=
        le_of_not_gt hle
      have : 27 * 2 ^ i * ((10 + 144 * k : ℤ) - 196609 * Y) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos _ hle
        positivity
      linarith
    have hcast : ((196609 * Y : ℕ) : ℤ) ≤ ((10 + 144 * k : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hcast

end ExactPrefixCashCore
