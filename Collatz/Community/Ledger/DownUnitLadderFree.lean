import Collatz.Community.Ledger.ForwardNineModEighteen
import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.TowerJumpMod3

/-!
# DownUnit ladder: the free half and the exact remainder, at every height `H`

Part lean-34f34bd8b0ba (source note n-d618daadc5, Theorems A and B). `T = shortcutStep`.

`DownUnit H P` (from `ForwardThreeModSix`) says `P (2^h W - 1) → P W` for all `W > 0`, `3 ∤ W`,
`h ≥ H`. The step `DownUnit (H + 1) → DownUnit H` only has to be shown at the single height
`h = H`, and there:

* even `W = 2V` drops directly (`2^H W - 1 = 2^(H+1) V - 1`);
* odd `W` with crest `3^H W ≡ 3 (mod 4)` drops for free: `free_meet` shows the towers at heights
  `H` and `H + 1` over `W` meet after `H + 2` and `H + 3` steps;
* odd `W` with crest `≡ 1 (mod 4)` drops whenever the tower at height `H` meets any higher tower
  over `W` (`step_of_meet`).

What remains is exactly `LadderRes H W` (odd, `3 ∤ W`, crest `≡ 1 mod 4`, and no meeting with any
higher tower). `downUnit_iff_succ_and_res` states this for every `H`, and
`collatz_iff_downUnit_and_res` chains it to Collatz through
`ForwardThreeModSix.collatz_iff_downUnit_three`. The rule on `LadderRes` stays open.
-/

namespace CollatzConjecture.DownUnitLadderFree

open Function ForwardThreeModSix

/-- **Free meeting.** For odd `W` with crest `3^H W ≡ 3 (mod 4)`, the towers over `W` at heights
`H` and `H + 1` meet: `T^(H+2) (2^H W - 1) = T^(H+3) (2^(H+1) W - 1)`. -/
theorem free_meet (H W : ℕ) (hW : W % 2 = 1) (hc : (3 ^ H * W) % 4 = 3) :
    shortcutStep^[H + 2] (2 ^ H * W - 1) = shortcutStep^[H + 3] (2 ^ (H + 1) * W - 1) := by
  have hW0 : 0 < W := by omega
  rw [show H + 2 = 2 + H by omega, Function.iterate_add_apply,
    TowerJumpMod3.odd_run_carry H W hW0,
    show H + 3 = 2 + (H + 1) by omega, Function.iterate_add_apply,
    TowerJumpMod3.odd_run_carry (H + 1) W hW0, ForwardFreeHalving.two_meet _ hc,
    show 3 ^ (H + 1) * W = 3 * (3 ^ H * W) by ring]

/-- **A meeting with a higher tower drops the tower at height `H`.** -/
theorem step_of_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (H d W i j : ℕ)
    (hd : 1 ≤ d) (hW : 0 < W) (h3 : W % 3 ≠ 0) (du : DownUnit (H + 1) P)
    (hm : shortcutStep^[i] (2 ^ H * W - 1) = shortcutStep^[j] (2 ^ (H + d) * W - 1)) :
    P (2 ^ H * W - 1) → P W := by
  intro h
  have a := (OneFamilyChainEndToEnd.label_iterate inv i _).mp h
  rw [hm] at a
  exact du W (H + d) hW h3 (by omega) ((OneFamilyChainEndToEnd.label_iterate inv j _).mpr a)

/-- The exact remainder at height `H`: odd ternary units with crest `≡ 1 (mod 4)` whose tower at
height `H` meets no higher tower over the same `W`. -/
def LadderRes (H W : ℕ) : Prop :=
  W % 2 = 1 ∧ W % 3 ≠ 0 ∧ (3 ^ H * W) % 4 = 1 ∧
    ∀ d i j : ℕ, 1 ≤ d → shortcutStep^[i] (2 ^ H * W - 1) ≠ shortcutStep^[j] (2 ^ (H + d) * W - 1)

private theorem even_half (V : ℕ) : shortcutStep (2 * V) = V := by
  unfold shortcutStep
  rw [if_pos (by rw [Nat.even_iff]; omega)]
  omega

private theorem crest_odd (H W : ℕ) (hW : W % 2 = 1) : (3 ^ H * W) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod, hW]
  norm_num

/-- **Theorem A/B at every height.** `DownUnit H` is `DownUnit (H + 1)` plus the rule on the exact
remainder `LadderRes H`. -/
theorem downUnit_iff_succ_and_res {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (H : ℕ) :
    DownUnit H P ↔
      (DownUnit (H + 1) P ∧ ∀ W, LadderRes H W → P (2 ^ H * W - 1) → P W) := by
  constructor
  · intro du
    refine ⟨fun W h hW h3 hh good => du W h hW h3 (by omega) good, ?_⟩
    rintro W ⟨hodd, h3, _, _⟩ good
    exact du W H (by omega) h3 le_rfl good
  · rintro ⟨du, res⟩ W h hW h3 hh good
    by_cases hh' : H + 1 ≤ h
    · exact du W h hW h3 hh' good
    obtain rfl : h = H := by omega
    by_cases hev : W % 2 = 0
    · obtain ⟨V, rfl⟩ : ∃ V, W = 2 * V := ⟨W / 2, by omega⟩
      have hV : 0 < V := by omega
      have hV3 : V % 3 ≠ 0 := by omega
      have e : 2 ^ h * (2 * V) - 1 = 2 ^ (h + 1) * V - 1 := by rw [pow_succ]; ring_nf
      rw [e] at good
      have pV := du V (h + 1) hV hV3 le_rfl good
      exact (inv (2 * V)).mpr (by rw [even_half]; exact pV)
    have hodd : W % 2 = 1 := by omega
    have hc2 := crest_odd h W hodd
    rcases (by omega : (3 ^ h * W) % 4 = 3 ∨ (3 ^ h * W) % 4 = 1) with hc | hc
    · exact step_of_meet inv h 1 W (h + 2) (h + 3) le_rfl hW h3 du (free_meet h W hodd hc) good
    · by_cases hm : ∃ d i j : ℕ, 1 ≤ d ∧
          shortcutStep^[i] (2 ^ h * W - 1) = shortcutStep^[j] (2 ^ (h + d) * W - 1)
      · obtain ⟨d, i, j, hd, hij⟩ := hm
        exact step_of_meet inv h d W i j hd hW h3 du hij good
      · push Not at hm
        exact res W ⟨hodd, h3, hc, hm⟩ good

private theorem aux {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    DownUnit 3 P ↔
      (DownUnit (3 + k) P ∧ ∀ H', 3 ≤ H' → H' < 3 + k →
        ∀ W, LadderRes H' W → P (2 ^ H' * W - 1) → P W) := by
  induction k with
  | zero => exact ⟨fun h => ⟨h, fun H' h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩
  | succ k ih =>
    rw [ih, downUnit_iff_succ_and_res inv (3 + k)]
    constructor
    · rintro ⟨⟨hd, hr⟩, hs⟩
      refine ⟨hd, fun H' h1 h2 => ?_⟩
      rcases Nat.lt_or_ge H' (3 + k) with hlt | hge
      · exact hs H' h1 hlt
      · obtain rfl : H' = 3 + k := by omega
        exact hr
    · rintro ⟨hd, hs⟩
      exact ⟨⟨hd, hs (3 + k) (by omega) (by omega)⟩, fun H' h1 h2 => hs H' h1 (by omega)⟩

/-- **`DownUnit 3` is `DownUnit H` plus the rule on `LadderRes H'` for `3 ≤ H' < H`.** -/
theorem downUnit_three_iff_res {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (H : ℕ)
    (hH : 3 ≤ H) :
    DownUnit 3 P ↔
      (DownUnit H P ∧ ∀ H', 3 ≤ H' → H' < H → ∀ W, LadderRes H' W → P (2 ^ H' * W - 1) → P W) := by
  obtain ⟨k, rfl⟩ : ∃ k, H = 3 + k := ⟨H - 3, by omega⟩
  exact aux inv k

/-- **Collatz ⇔ `DownUnit H ReachesOne` plus the rule on `LadderRes H'` for `3 ≤ H' < H`.** -/
theorem collatz_iff_downUnit_and_res (H : ℕ) (hH : 3 ≤ H) :
    (∀ n, 0 < n → ReachesOne n) ↔
      (DownUnit H ReachesOne ∧ ∀ H', 3 ≤ H' → H' < H → ∀ W, LadderRes H' W →
        ReachesOne (2 ^ H' * W - 1) → ReachesOne W) := by
  rw [ForwardThreeModSix.collatz_iff_downUnit_three,
    downUnit_three_iff_res OneFamilyChainEndToEnd.reachesOne_shortcut_invariant H hH]

end CollatzConjecture.DownUnitLadderFree
