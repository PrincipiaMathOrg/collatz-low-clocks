import Collatz.Community.Ledger.Row314TwoSidedMatching

/-! # Ray-40 on-row contacts for every `t` as ledger `Meet`s (n-fb4cb76837, n-4b48774ad4)

The same contacts as the standalone `Row314Ray40OnRowContacts` (own `iter`), restated on
`shortcutStep` through `Row314TwoSidedMatching.Meet` so they compose with `Path` and `Matched`.

On the ray-40 caller `B t = 27023769890578 + 21134460321792 t` the on-row helpers
`D t = 901809459730 + 705277476864 t` and `E t = 6005282197906 + 4696546738176 t` meet, for
every `t`,

* `T^30 B = T^14 D` (`lower`) and `T^31 (9E − 1) = T^30 (9B − 1)` (`upper`),

checked once as affine forms in `t` (`decide +kernel`; the slopes have 2-adic valuation 30, 14
and 31, so no leaf is needed). All three are `≡ 82 (mod 576)`; `100 D < 4 B`, `9 E < 3 B`;
`E` lies on the b6561_3297 gate `⟨36754051474, 24461180928⟩` for every `t` (`E_gate`).
`price_of_rates`: at any rank `W` with `W D ≤ 2^30 D`, `W E ≤ 2^30 E` and `2^30 B ≤ W B`,
both helpers are cheaper than `B`. Shield membership (which would give those rates) is not
proved, and the middle link from `9D − 1` to `E` holds only on leaves such as `t ≡ 928
(mod 1024)` (`Row314Ray40Leaf928Matched`).
-/

namespace CollatzConjecture.Row314Ray40OnRowContactsMeet
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314TwoSidedMatching (Meet)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

def B (t : ℕ) : ℕ := 27023769890578 + 21134460321792 * t
def D (t : ℕ) : ℕ := 901809459730 + 705277476864 * t
def E (t : ℕ) : ℕ := 6005282197906 + 4696546738176 * t

def fB : Form := ⟨27023769890578, 21134460321792⟩
def fD : Form := ⟨901809459730, 705277476864⟩
def fE : Form := ⟨6005282197906, 4696546738176⟩

theorem B_eq (t : ℕ) : B t = value fB t := by unfold B value fB; ring
theorem D_eq (t : ℕ) : D t = value fD t := by unfold D value fD; ring
theorem E_eq (t : ℕ) : E t = value fE t := by unfold E value fE; ring

private theorem meet_forms {f g : Form} {i j : ℕ} (pi : 2 ^ i ∣ f.slope) (pj : 2 ^ j ∣ g.slope)
    (e : endpoint f i = endpoint g j) (t : ℕ) : Meet (value f t) (value g t) :=
  ⟨i, j, by rw [endpoint_value _ _ _ pi, endpoint_value _ _ _ pj, e]⟩

theorem lower_form : endpoint fB 30 = endpoint fD 14 := by decide +kernel
theorem upper_form : endpoint (upper fE) 31 = endpoint (upper fB) 30 := by decide +kernel

/-- `T^30 B = T^14 D` for every `t`. -/
theorem lower (t : ℕ) : Meet (B t) (D t) := by
  rw [B_eq, D_eq]
  exact meet_forms (by decide +kernel) (by decide +kernel) lower_form t

/-- `T^31 (9E − 1) = T^30 (9B − 1)` for every `t`. -/
theorem upper (t : ℕ) : Meet (9 * E t - 1) (9 * B t - 1) := by
  rw [E_eq, B_eq, ← upper_value _ _ (by decide), ← upper_value _ _ (by decide)]
  exact meet_forms (by decide +kernel) (by decide +kernel) upper_form t

theorem residues (t : ℕ) : B t % 576 = 82 ∧ D t % 576 = 82 ∧ E t % 576 = 82 := by
  unfold B D E; omega

theorem sizes (t : ℕ) : 0 < D t ∧ 0 < E t ∧ 100 * D t < 4 * B t ∧ 9 * E t < 3 * B t := by
  unfold B D E; omega

theorem D_lt (t : ℕ) : D t < B t := by unfold B D; omega
theorem E_lt (t : ℕ) : E t < B t := by unfold B E; omega

/-- `E` on the b6561_3297 gate `⟨36754051474, 24461180928⟩`, every `t`. -/
theorem E_gate (t : ℕ) : E t = 36754051474 + 24461180928 * (244 + 192 * t) := by
  unfold E; ring

/-- Helper rates at most `2^30` and the caller's at least `2^30` make both helpers cheaper. -/
theorem price_of_rates (W : ℕ → ℕ) (t : ℕ) (hD : W (D t) ≤ 2 ^ 30 * D t)
    (hE : W (E t) ≤ 2 ^ 30 * E t) (hB : 2 ^ 30 * B t ≤ W (B t)) :
    W (D t) < W (B t) ∧ W (E t) < W (B t) :=
  ⟨lt_of_le_of_lt hD (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (D_lt t) (by positivity)) hB),
   lt_of_le_of_lt hE (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (E_lt t) (by positivity)) hB)⟩

end CollatzConjecture.Row314Ray40OnRowContactsMeet
