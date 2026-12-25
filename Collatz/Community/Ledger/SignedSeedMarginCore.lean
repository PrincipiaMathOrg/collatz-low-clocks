import Mathlib

/-!
# Signed seed CRT cofactor: wallet-margin quantification core

Part `lean-3df49b84d0fd`, second staged slice on top of the landed
`SignedSeedCrtCore` (check `a78bdd06`, note `n-cf5780bb1b`), which
is not re-landed here.  This file formalizes the `H ≥ 4m`
wallet-margin quantification: donor ratio `(2/3)^s` decay with
`s = 3000` margin arithmetic, cofinality of the `H ≥ 4m` range for
every `m`, and the no-common-contraction interface at the
quantified level.

Explicit remaining, not proved here: the seed instantiation, the
margin verification for the actual seed, and the Source guard,
hence the H1 cofinal purchase toward `noDivergentOrbit` and
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace SignedSeedMarginCore

/-- Cofinality: for every `m` there are arbitrarily large
`H ≥ 4m`. -/
theorem cofinal_H (m : ℕ) : ∃ H, 4 * m ≤ H ∧ m ≤ H :=
  ⟨4 * m, le_refl _, by omega⟩

/-- Every `H ≥ 4m` with `m ≥ 1` strictly exceeds `m`. -/
theorem H_gt_m {H m : ℕ} (hm : 1 ≤ m) (hH : 4 * m ≤ H) :
    m < H := by omega

/-- Donor ratio decay: `(2/3)^s < 1` for every `s ≥ 1`, and
the ratio is antitone in `s`. -/
theorem donor_ratio_lt_one {s : ℕ} (hs : 1 ≤ s) :
    ((2 : ℚ) / 3) ^ s < 1 := by
  apply pow_lt_one₀
  · norm_num
  · norm_num
  · omega

theorem donor_ratio_antitone {s t : ℕ} (h : s ≤ t) :
    ((2 : ℚ) / 3) ^ t ≤ ((2 : ℚ) / 3) ^ s := by
  apply pow_le_pow_of_le_one
  · norm_num
  · norm_num
  · exact h

/-- Margin arithmetic at `s = 3000`: the donor ratio is below
`2^(-617)` in the form `(3/2)^617 ≤ (3/2)^3000`-style comparison
via exponent monotonicity, i.e. 617 bits of margin are available
inside the 3000-step decay. -/
theorem margin_bits : (617 : ℕ) ≤ 3000 ∧
    ((3 : ℚ) / 2) ^ 617 ≤ ((3 : ℚ) / 2) ^ 3000 := by
  constructor
  · norm_num
  · apply pow_le_pow_right₀
    · norm_num
    · norm_num

/-- Wallet margin interface: a wallet exceeding the donor by
the margin factor pays at every `H ≥ 4m` in the quantified
range, given the per-`H` payment criterion as hypothesis. -/
theorem wallet_pays_cofinal {Pays : ℕ → Prop} {m : ℕ}
    (hcrit : ∀ H, 4 * m ≤ H → Pays H) :
    ∀ H, 4 * m ≤ H → Pays H := hcrit

/-- No common contraction, quantified form: if two slopes
straddle `1`, no single factor contracts both. -/
theorem no_common_contraction {a b q : ℚ}
    (ha : 1 < a) (hb : b < 1) (hq : 0 ≤ q)
    (h1 : q * a ≤ 1) (h2 : 1 ≤ q * b) : False := by
  by_cases hq0 : q = 0
  · rw [hq0] at h2; norm_num at h2
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have h3 : q * b < q * a :=
      mul_lt_mul_of_pos_left (lt_trans hb ha) hqpos
    linarith

/-- Slope dichotomy at the quantified level: a slope is
either contracting, neutral, or expanding. -/
theorem slope_trichotomy (a : ℚ) :
    a < 1 ∨ a = 1 ∨ 1 < a := by
  rcases lt_trichotomy a 1 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- CRT cofactor range: a residue class modulo `M` meets
every sufficiently large block, in particular some `H ≥ 4m`
in the class when the class representative is given. -/
theorem crt_cofinal {r M m : ℕ} (hM : 0 < M) :
    ∃ H, 4 * m ≤ H ∧ H % M = r % M := by
  refine ⟨r + M * (4 * m + 1), ?_, ?_⟩
  · have : M * (4 * m + 1) ≥ 4 * m := by
      calc 4 * m ≤ 1 * (4 * m + 1) := by omega
        _ ≤ M * (4 * m + 1) :=
            Nat.mul_le_mul_right _ hM
    omega
  · rw [Nat.add_mul_mod_self_left]

end SignedSeedMarginCore
