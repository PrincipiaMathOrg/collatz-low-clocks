import Mathlib
import Collatz.Community.Ledger.HalvingCRT

/-!
# The budget hypothesis of `HalvingCRT.halving_crt_mem_S` is essentially sharp

`HalvingCRT.halving_crt_mem_S` (and `UnboundedClockSurvival.survives_size`) need
`2 ^ (h - 2 + size w) ≤ 3 ^ (h - 3 + prec h / 2)`; at `h = 230`, `prec 230 = 157` and this
allows `size w ≤ 255`. Here is an explicit member of the halving-family CRT class at
`h = 230` with `size w = 263` (all other hypotheses hold: shape, run, `prec h + 11 ≤ size w`)
whose row-#13203 source `x = 2 ^ 228 * w - 1` falls strictly below itself at step 484,
inside its bit length 491. So the source is not live for `size x` steps, the conclusion
of `survives_size` fails, and the hypothesis of
`TriplingPositivePoleOriginalRequest.original_support` fails for its ray index `a`.

The member is the CRT base lifted so that the 98 shortcut steps after the forced
`h - 2 + prec h` steps are all halvings. Every `w' ≡ w (mod 243 · 2 ^ 255)` has the same
first 484 steps, so the failure holds for an infinite subclass (one member of every size
`≥ 263`). This does not decide whether the parent lies in `S` through another row of
`paperRequests`.
-/

namespace CollatzConjecture.HalvingCRTBudgetSharp

open Function

set_option exponentiation.threshold 1000

/-- Local copy of the shortcut map for kernel evaluation (see n-a9596e7b08). -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_eq : T = shortcutStep := eq_shortcutStep_of_mod_two fun _ => rfl

/-- The witness cofactor. -/
def W : ℕ := 9395732763140172608580726029956281773536080902540442054078425649901559743923425

/-- Its tower index. -/
def K : ℕ := 66714983820394131549417935073780459284765098949744859744048517924516039666576838335651505808040915248066493435796221845918811627246734276443202581

/-- Its source `2 ^ 228 * W - 1`. -/
def X : ℕ := 4052935267088943491627139555732162901549479761197000229450947463914349409744542928890828977838485601320039476224620477139567806355239107293924556799

/-- Its ray index in row #13203. -/
def A : ℕ := 8143918923387955511403556527561091221284802117888776824224672598207524373361430460894959205083119537117491874486843487050636184966642367729882

theorem shape : 17 + 243 * K = 2 ^ 230 * W := by unfold K W; norm_num

theorem run : 2 ^ 157 ∣ 3 ^ (230 + 2) * W - 1 :=
  Nat.dvd_of_mod_eq_zero (by unfold W; norm_num)

theorem X_eq : X = 2 ^ (230 - 2) * W - 1 := by unfold X W; norm_num

theorem X_ray : X = 561151 + 497664 * A := by unfold X A; norm_num

theorem prec_230 : HalvingCRT.prec 230 = 157 := by
  unfold HalvingCRT.prec
  rw [Nat.find_eq_iff]
  refine ⟨by norm_num, fun n hn hp => ?_⟩
  have mono : 2 ^ (230 + n) ≤ 2 ^ (230 + 156) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have bad : ¬ (18 * 196609 * 3 ^ 230 ≤ 2 ^ (230 + 156)) := by norm_num
  exact bad (hp.trans mono)

theorem size_W : Nat.size W = 263 := by
  apply le_antisymm
  · rw [Nat.size_le]; unfold W; norm_num
  · rw [Nat.succ_le_iff, Nat.lt_size]; unfold W; norm_num

theorem size_X : Nat.size X = 491 := by
  apply le_antisymm
  · rw [Nat.size_le]; unfold X; norm_num
  · rw [Nat.succ_le_iff, Nat.lt_size]; unfold X; norm_num

theorem hm : HalvingCRT.prec 230 + 11 ≤ Nat.size W := by rw [prec_230, size_W]; norm_num

theorem not_budget :
    ¬ 2 ^ (230 - 2 + Nat.size W) ≤ 3 ^ (230 - 3 + HalvingCRT.prec 230 / 2) := by
  rw [prec_230, size_W]; norm_num

theorem falls_T : T^[484] X < X := by
  unfold X; decide +kernel

theorem falls : shortcutStep^[484] X < X := by rw [← T_eq]; exact falls_T

/-- **Sharpness.** A halving-family CRT member at `h = 230` satisfying every hypothesis of
`HalvingCRT.halving_crt_mem_S` except `budget` (which fails), whose row-#13203 source drops
strictly below itself at step `484 ≤ size x = 491`. -/
theorem budget_needed :
    17 + 243 * K = 2 ^ 230 * W ∧
    2 ^ HalvingCRT.prec 230 ∣ 3 ^ (230 + 2) * W - 1 ∧
    HalvingCRT.prec 230 + 11 ≤ Nat.size W ∧
    ¬ 2 ^ (230 - 2 + Nat.size W) ≤ 3 ^ (230 - 3 + HalvingCRT.prec 230 / 2) ∧
    shortcutStep^[484] (2 ^ (230 - 2) * W - 1) < 2 ^ (230 - 2) * W - 1 ∧
    484 ≤ Nat.size (2 ^ (230 - 2) * W - 1) := by
  refine ⟨shape, by rw [prec_230]; exact run, hm, not_budget, ?_, ?_⟩
  · rw [← X_eq]; exact falls
  · rw [← X_eq, size_X]; norm_num

/-- The conclusion of `UnboundedClockSurvival.survives_size` fails for this member. -/
theorem not_survives :
    ¬ ∀ i, 1 ≤ i → i ≤ Nat.size (2 ^ (230 - 2) * W - 1) →
      2 ^ (230 - 2) * W - 1 < shortcutStep^[i] (2 ^ (230 - 2) * W - 1) := by
  intro H
  obtain ⟨-, -, -, -, f, s⟩ := budget_needed
  exact absurd (H 484 (by norm_num) s) (by omega)

/-- The survival hypothesis of `TriplingPositivePoleOriginalRequest.original_support`
fails at the member's ray index. -/
theorem not_original_support_hyp :
    ¬ ∀ i ≤ (561151 + 497664 * A).size,
      561151 + 497664 * A ≤ shortcutStep^[i] (561151 + 497664 * A) := by
  intro H
  rw [← X_ray] at H
  have := H 484 (by rw [size_X]; norm_num)
  have := falls
  omega

end CollatzConjecture.HalvingCRTBudgetSharp
