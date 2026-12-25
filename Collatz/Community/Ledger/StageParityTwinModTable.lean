import Collatz.Community.Ledger.StageParityTwin

/-!
Stage-parity mod-3 table companion to `StageParityTwin.lean`
(lean-39385e44845e, landed 0a1ae98372774fe99b39ec8efe504cca).
Exact landing residues mod 3 for every residue class of the stage
coordinate and both parities of the D-run length, plus the mod-9/27
strengthening of the ODDOD/OD^4 landings. Consumer: a068/aec5
mixed-payback stage parity. Below/Path NOT claimed.
-/

namespace StageParityTwinModTable

open StageParityTwin

/-- Landing residue is `1` for every D-run length when `e1 % 3 = 1`
(the dead maximal case, exact residue form). -/
theorem landing_mod_three_of_mod_one {e1 d : ℕ} (hm : e1 % 3 = 1) :
    (2 ^ d * (e1 - 1) + 1) % 3 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, e1 = 3 * k + 1 := ⟨e1 / 3, by omega⟩
  subst hk
  have hexpr : 2 ^ d * (3 * k + 1 - 1) + 1 = 3 * (2 ^ d * k) + 1 := by
    rw [show 3 * k + 1 - 1 = 3 * k from by omega]; ring
  rw [hexpr]
  omega

/-- Landing residue is `2` for even D-run length when `e1 % 3 = 2`. -/
theorem landing_mod_three_of_mod_two_even {e1 d : ℕ} (hm : e1 % 3 = 2)
    (hd : Even d) : (2 ^ d * (e1 - 1) + 1) % 3 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, e1 = 3 * k + 2 := ⟨e1 / 3, by omega⟩
  subst hk
  have hpow := pow_two_mod_three_even hd
  have hexpr : 2 ^ d * (3 * k + 2 - 1) + 1 = 3 * (2 ^ d * k) + (2 ^ d + 1) := by
    rw [show 3 * k + 2 - 1 = 3 * k + 1 from by omega]; ring
  rw [hexpr]
  omega

/-- Landing residue is `0` for odd D-run length when `e1 % 3 = 2`
(the alive maximal case, exact residue form). -/
theorem landing_mod_three_of_mod_two_odd {e1 d : ℕ} (hm : e1 % 3 = 2)
    (hd : Odd d) : (2 ^ d * (e1 - 1) + 1) % 3 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, e1 = 3 * k + 2 := ⟨e1 / 3, by omega⟩
  subst hk
  have hpow := pow_two_mod_three_odd hd
  have hexpr : 2 ^ d * (3 * k + 2 - 1) + 1 = 3 * (2 ^ d * k) + (2 ^ d + 1) := by
    rw [show 3 * k + 2 - 1 = 3 * k + 1 from by omega]; ring
  rw [hexpr]
  omega

/-- Landing residue is `0` for even D-run length when `3 ∣ e'`, `e' ≥ 1`
(the alive early-stop case, exact residue form). -/
theorem landing_mod_three_of_mod_zero_even {e' d : ℕ} (hm : e' % 3 = 0)
    (he : 1 ≤ e') (hd : Even d) : (2 ^ d * (e' - 1) + 1) % 3 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, e' = 3 * k + 3 := ⟨e' / 3 - 1, by omega⟩
  subst hk
  have hpow := pow_two_mod_three_even hd
  have hexpr : 2 ^ d * (3 * k + 3 - 1) + 1
      = 3 * (2 ^ d * k) + (2 * 2 ^ d + 1) := by
    rw [show 3 * k + 3 - 1 = 3 * k + 2 from by omega]; ring
  rw [hexpr]
  omega

/-- Landing residue is `2` for odd D-run length when `3 ∣ e'`, `e' ≥ 1`. -/
theorem landing_mod_three_of_mod_zero_odd {e' d : ℕ} (hm : e' % 3 = 0)
    (he : 1 ≤ e') (hd : Odd d) : (2 ^ d * (e' - 1) + 1) % 3 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, e' = 3 * k + 3 := ⟨e' / 3 - 1, by omega⟩
  subst hk
  have hpow := pow_two_mod_three_odd hd
  have hexpr : 2 ^ d * (3 * k + 3 - 1) + 1
      = 3 * (2 ^ d * k) + (2 * 2 ^ d + 1) := by
    rw [show 3 * k + 3 - 1 = 3 * k + 2 from by omega]; ring
  rw [hexpr]
  omega

/-- The ODDOD landing `32 * B - 5` is divisible by `9` when `B % 9 = 1`
(mod-9 strengthening of `oddod_landing`). -/
theorem oddod_landing_mod_nine {B : ℕ} (hB : B % 9 = 1) :
    (32 * B - 5) % 9 = 0 ∧ 9 ∣ 32 * B - 5 := by
  obtain ⟨k, hk⟩ : ∃ k, B = 9 * k + 1 := ⟨B / 9, by omega⟩
  subst hk
  constructor <;> omega

/-- The OD^4 landing `3 * (32 * B - 5)` is divisible by `27` when
`B % 9 = 1` (mod-27 strengthening of `od4_landing`). -/
theorem od4_landing_mod_twentyseven {B : ℕ} (hB : B % 9 = 1) :
    27 ∣ 3 * (32 * B - 5) := by
  obtain ⟨hmod, hdvd⟩ := oddod_landing_mod_nine hB
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c, by rw [hc]; ring⟩

/-- Iterate form of the dead case: every reverse-D iterate from
`e1 % 3 = 1` (with `e1 ≥ 1`) has residue `1` mod `3`. -/
theorem revD_iterate_mod_three_of_mod_one {e1 : ℕ} (he : 1 ≤ e1)
    (hm : e1 % 3 = 1) (d : ℕ) : revD^[d] e1 % 3 = 1 := by
  rw [revD_iterate he d]
  exact landing_mod_three_of_mod_one hm

end StageParityTwinModTable
