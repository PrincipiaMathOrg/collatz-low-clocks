import Collatz.Community.Ledger.ForcedPrefixDichotomy

/-!
# Block-jump soundness for the `B`-step shortcut map (n-5cc8edbe64)

For `r = x mod 2^B`:
* `parity_of_residue`, `oddCount_of_residue`: the parity word of the first `B` shortcut steps of
  `x`, and its odd count `o`, depend only on `r`;
* `affine_endpoint`: `2^B · T^B x = 3^o · x + C_B(r)` with
  `C_B(r) = 2^B·T^B r − 3^o·r ≥ 0` (`blockConst`), i.e. `T^B x = (3^o x + C)/2^B`;
* `intermediate_ge`: every intermediate `T^i x` (`i ≤ B`) is `≥ ⌊x / 2^B⌋`, so
  `x ≥ 6·2^B` keeps all intermediates `> 5` (`intermediate_gt_five`).
-/

namespace CollatzConjecture.BlockJumpSoundness

open CollatzConjecture ForcedPrefixDichotomy

/-- The additive constant of the length-`B` block starting at residue `r`. -/
def blockConst (B r : ℕ) : ℕ := 2 ^ B * shortcutStep^[B] r - 3 ^ shortcutOddCount B r * r

theorem decomp (B x : ℕ) : x = x % 2 ^ B + 2 ^ B * (x / 2 ^ B) := (Nat.mod_add_div x _).symm

theorem parity_of_residue (B x i : ℕ) (hi : i < B) :
    (Even (shortcutStep^[i] x) ↔ Even (shortcutStep^[i] (x % 2 ^ B))) := by
  have := parity_block B (x % 2 ^ B) (x / 2 ^ B) i hi
  rwa [← decomp B x] at this

theorem oddCount_of_residue (B x : ℕ) :
    shortcutOddCount B x = shortcutOddCount B (x % 2 ^ B) := by
  have := oddCount_block B (x % 2 ^ B) (x / 2 ^ B)
  rwa [← decomp B x] at this

theorem endpoint_aux (B r t : ℕ) :
    2 ^ B * shortcutStep^[B] (r + 2 ^ B * t) =
      3 ^ shortcutOddCount B r * (r + 2 ^ B * t) + blockConst B r := by
  rw [iterate_block]
  have hle := shortcutSlope_mul_le_shortcutIterate B r
  rw [shortcutSlope_eq_three_pow] at hle
  unfold blockConst
  generalize 3 ^ shortcutOddCount B r = P at hle ⊢
  generalize shortcutStep^[B] r = A at hle ⊢
  have e1 : 2 ^ B * (A + P * t) = 2 ^ B * A + P * (2 ^ B * t) := by ring
  have e2 : P * (r + 2 ^ B * t) = P * r + P * (2 ^ B * t) := by ring
  rw [e1, e2]
  generalize 2 ^ B * A = Q at hle ⊢
  generalize P * r = R at hle ⊢
  generalize P * (2 ^ B * t) = W
  omega

theorem affine_endpoint (B x : ℕ) :
    2 ^ B * shortcutStep^[B] x =
      3 ^ shortcutOddCount B (x % 2 ^ B) * x + blockConst B (x % 2 ^ B) := by
  have := endpoint_aux B (x % 2 ^ B) (x / 2 ^ B)
  rwa [← decomp B x] at this

theorem intermediate_aux (B r t i : ℕ) (hi : i ≤ B) : t ≤ shortcutStep^[i] (r + 2 ^ B * t) := by
  have hp : 2 ^ B = 2 ^ i * 2 ^ (B - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [hp, mul_assoc, shortcutIterate_add_pow]
  have h1 := shortcutSlope_pos i r
  have h2 : 0 < 2 ^ (B - i) := by positivity
  calc t ≤ 2 ^ (B - i) * t := Nat.le_mul_of_pos_left t h2
    _ ≤ shortcutSlope i r * (2 ^ (B - i) * t) := Nat.le_mul_of_pos_left _ h1
    _ ≤ _ := Nat.le_add_left _ _

theorem intermediate_ge (B x i : ℕ) (hi : i ≤ B) : x / 2 ^ B ≤ shortcutStep^[i] x := by
  have := intermediate_aux B (x % 2 ^ B) (x / 2 ^ B) i hi
  rwa [← decomp B x] at this

theorem intermediate_gt_five (B x i : ℕ) (hi : i ≤ B) (hx : 6 * 2 ^ B ≤ x) :
    5 < shortcutStep^[i] x := by
  have h6 : 6 ≤ x / 2 ^ B := (Nat.le_div_iff_mul_le (by positivity)).mpr hx
  have := intermediate_ge B x i hi
  omega

end CollatzConjecture.BlockJumpSoundness
