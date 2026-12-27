import Collatz.Community.Ledger.Mersenne729DonorCore

/- Quantitative least-word transport (lean-f6e6057ef98f), staged core.
   Bound composition only: a pair of positive affine forms with data
   below 2^E has a least-word equality in d <= 48 * E low bits
   (WalletPairShortest.upper, taken as hypothesis here); after d bits
   the remaining intercept/slope bit-length bound grows by at most
   2 * d; merging a third form therefore costs at most 4704 * E bits
   in total. NOT established here: WalletPairDistance.bounds or
   WalletPairShortest.upper themselves, the physical affine word
   transport, the genuine fee, the nonempty binary cylinder, or the
   original-row application. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.LeastWordTransportCore

/-- Second-stage exponent bound: after a first merge in `d1 <= 48 * E`
    bits, the grown exponent is at most `97 * E`. -/
theorem grown_exponent_le {E d1 : ℕ} (hd1 : d1 ≤ 48 * E) :
    E + 2 * d1 ≤ 97 * E := by omega

/-- Total bound for three forms: first pair `d1 <= 48 * E`, grown
    exponent `E2 <= E + 2 * d1`, second pair `d2 <= 48 * E2`, hence
    `d1 + d2 <= 4704 * E`. -/
theorem three_form_total_le {E d1 E2 d2 : ℕ}
    (hd1 : d1 ≤ 48 * E) (hE2 : E2 ≤ E + 2 * d1) (hd2 : d2 ≤ 48 * E2) :
    d1 + d2 ≤ 4704 * E := by
  have h1 : E2 ≤ 97 * E := by omega
  have h2 : d2 ≤ 4656 * E := by
    calc d2 ≤ 48 * E2 := hd2
      _ ≤ 48 * (97 * E) := by exact Nat.mul_le_mul_left 48 h1
      _ = 4656 * E := by ring
  omega

/-- Bit-length growth interface: multiplying a quantity below `2^E`
    by a factor below `2^(2*d)` stays below `2^(E + 2*d)`. This is
    the abstract form of "intercept and slope bounds increase in bit
    length by at most 2d after d bits". -/
theorem mul_lt_pow_add {x f E d : ℕ}
    (hx : x < 2 ^ E) (hf : f < 2 ^ (2 * d)) :
    x * f < 2 ^ (E + 2 * d) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  rcases Nat.eq_zero_or_pos f with rfl | hf0
  · simp
  calc x * f < 2 ^ E * 2 ^ (2 * d) :=
        mul_lt_mul'' hx hf (Nat.zero_le _) (Nat.zero_le _)
    _ = 2 ^ (E + 2 * d) := by rw [← pow_add]

/-- Normalized pair data: `k <= E` gives `3^k <= 3^E`, and the
    hypothesis `|c| + 3^k < 2^(2*E+2)` is monotone in the exponent. -/
theorem normalized_mono {E k : ℕ} (hk : k ≤ E) : 3 ^ k ≤ 3 ^ E :=
  Nat.pow_le_pow_right (by norm_num) hk

/-- All-lift composition interface: equality of two affine forms on
    a cylinder, transported through a second equality, is transitive;
    the total number of low bits fixed is the sum of the two stages,
    bounded by `4704 * E` under the pair bounds above. -/
theorem all_lift_total {E d1 E2 d2 : ℕ} {a b c : ℕ → ℕ}
    (hab : ∀ t, a t = b t) (hbc : ∀ t, b t = c t)
    (hd1 : d1 ≤ 48 * E) (hE2 : E2 ≤ E + 2 * d1) (hd2 : d2 ≤ 48 * E2) :
    (∀ t, a t = c t) ∧ d1 + d2 ≤ 4704 * E :=
  ⟨fun t => (hab t).trans (hbc t), three_form_total_le hd1 hE2 hd2⟩

/-- Sharpness arithmetic of the constants: 48 + 48 * 97 = 4704. -/
theorem constant_arithmetic : 48 + 48 * 97 = 4704 := by norm_num

end CollatzConjecture.LeastWordTransportCore
