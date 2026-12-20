import Mathlib

namespace CollatzConjecture.PairedSignReturnCriterion

/-- The two paired-sign residue classes mod `3^a`: `(g, φ₁) = (1,1)` and
`(-1,2)`.  Identification of "on line `a`" with membership in this pair is
the explicit unproved input; this file formalizes the residue arithmetic. -/
def signPair (a : ℕ) : Finset (ZMod (3 ^ a) × ZMod (3 ^ a)) :=
  {(1, 1), (-1, 2)}

theorem mem_signPair {a : ℕ} {g phi : ZMod (3 ^ a)} :
    (g, phi) ∈ signPair a ↔ (g = 1 ∧ phi = 1) ∨ (g = -1 ∧ phi = 2) := by
  simp [signPair, Prod.ext_iff]

/-- For `a ≥ 1` the two sign pairs are genuinely distinct mod `3^a`:
already mod `3`, `-1 ≡ 2 ≠ 1`. -/
theorem sign_pairs_distinct {a : ℕ} (ha : 1 ≤ a) :
    ((1 : ZMod (3 ^ a)), (1 : ZMod (3 ^ a))) ≠ (-1, 2) := by
  intro h
  have h1 : (1 : ZMod (3 ^ a)) = -1 := congrArg Prod.fst h
  have hmod : (3 : ℕ) ∣ 3 ^ a := dvd_pow_self 3 (by omega)
  have hcast := congrArg (ZMod.castHom hmod (ZMod 3)) h1
  simp only [map_one, map_neg] at hcast
  exact (by decide : (1 : ZMod 3) ≠ -1) hcast

theorem signPair_card {a : ℕ} (ha : 1 ≤ a) : (signPair a).card = 2 := by
  rw [signPair, Finset.card_pair]
  exact sign_pairs_distinct ha

/-- Slope criterion: the slope `3^p / 2^t` is smaller than `1` iff
`3^p < 2^t`, exactly, with no logarithms. -/
theorem slope_lt_one_iff (p t : ℕ) :
    (3 : ℝ) ^ p / 2 ^ t < 1 ↔ 3 ^ p < 2 ^ t := by
  rw [div_lt_one (by positivity : (0 : ℝ) < 2 ^ t)]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem slope_eq_one_iff (p t : ℕ) :
    (3 : ℝ) ^ p / 2 ^ t = 1 ↔ 3 ^ p = 2 ^ t := by
  rw [div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ t ≠ 0)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- In particular slope `1` never occurs for `p ≥ 1`: `3^p` is odd and
`2^t` with `t ≥ 1` is even, and `3^p > 1 = 2^0`. -/
theorem slope_ne_one {p t : ℕ} (hp : 1 ≤ p) :
    (3 : ℝ) ^ p / 2 ^ t ≠ 1 := by
  intro h
  rw [slope_eq_one_iff] at h
  have hodd : Odd (3 ^ p) := Odd.pow (by decide)
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp at h; omega
  · have heven : Even (2 ^ t) := by
      obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      rw [hk, pow_succ]; exact ⟨2 ^ k, by ring⟩
    rw [h] at hodd
    exact Nat.not_odd_iff_even.mpr heven hodd

/-- The cycle word `(10)^r` as a list of bits: length `2r`, exactly `r`
ones and `r` zeros. -/
def cycleWord (r : ℕ) : List ℕ := (List.replicate r [1, 0]).flatten

theorem cycleWord_length (r : ℕ) : (cycleWord r).length = 2 * r := by
  simp [cycleWord]; ring

theorem cycleWord_sum (r : ℕ) : (cycleWord r).sum = r := by
  induction r with
  | zero => simp [cycleWord]
  | succ r ih =>
      simp [cycleWord, List.replicate_succ] at ih ⊢
      omega

theorem cycleWord_zero (r : ℕ) : cycleWord (r + 1) = [1, 0] ++ cycleWord r := by
  simp [cycleWord, List.replicate_succ]

/-- Consumer interface: on-line membership given by the sign-pair criterion.
The actual line/return identification and `m'` formulas' derivation from the
orbit are explicit unproved inputs. -/
theorem onLine_of_signPair {a : ℕ} {g phi : ZMod (3 ^ a)}
    (h : (g, phi) ∈ signPair a) :
    (g = 1 ∧ phi = 1) ∨ (g = -1 ∧ phi = 2) :=
  mem_signPair.mp h

end CollatzConjecture.PairedSignReturnCriterion
