import Mathlib

/-!
# χ pullback and stay/entrant parity identities for the signed-g transition

Source: thinking-c n-4dc9546ae8 §1 (think-98340570d78f slice 2); part lean-5a65119b2a52.

Transition (all integers `g, e`; branch `(a, b) ∈ {0,1}²`, admissible as `Adm`: `(0,0)`/`(1,1)`
"stay" when `e` is even, `(1,0)` "down" / `(0,1)` "up" when `e` is odd): `g₂ = g + b - a`, and
`e₂ = num/2` with
* `num = 3^b e + b - a·3^{g₂}`       if `g ≥ 0`, `g₂ ≥ 0`;
* `num = 3^a e + a - b·3^{-g₂}`      if `g < 0`, `g₂ < 0`;
* `num = -3e + 1`                    if `g = 0`, `g₂ = -1`;
* `num = 1 - e`                      otherwise (`g = -1`, `g₂ = 0`).
`χ(e) = +1` if `e mod 4 ∈ {0,1}`, else `-1`; `d = g - 3`, landing `r = (g₂ - 3) mod 4`.
`(-1)^n` is `Int.negOnePow n`.

* (i)   `num_even`: `num` is even on every admissible branch.
* (ii)  `stay_parity`: stay (`e` even): `(-1)^{e₂} = (-1)^{e/2 + a g}`.
* (iii) `entrant_parity`: entrant (`e` odd): `(-1)^{e₂} = -χ(e)` if `g` is even and the step crosses
  the `g` sign boundary in the sense of n-4dc9546ae8 (up `(0,1)` with `g < 0`, or down `(1,0)` with
  `g ≥ 0`), and `= χ(e)` otherwise.
* `pullback`: all channels at once, `(-1)^{e₂} = ±χ(e)` with the flip set `Flip`.
* (iv)  `landing_odd`: landing `r` odd ⇒ `(-1)^{e₂} = χ(e)` in every channel.
  `landing_even`: landing `r` even ⇒ `(-1)^{e₂} = -χ(e)` iff stay with `a = 1`, or entrant up with
  `g < 0`, or entrant down with `g ≥ 0` (then `g` is automatically even), and `= χ(e)` otherwise.
-/

namespace ChiPullbackParity

/-- `g₂ = g + b - a`. -/
def g2 (g : ℤ) (a b : ℕ) : ℤ := g + b - a

/-- The numerator of the transition. -/
def num (g e : ℤ) (a b : ℕ) : ℤ :=
  if 0 ≤ g ∧ 0 ≤ g2 g a b then 3 ^ b * e + b - a * 3 ^ (g2 g a b).toNat
  else if g < 0 ∧ g2 g a b < 0 then 3 ^ a * e + a - b * 3 ^ (-g2 g a b).toNat
  else if g = 0 ∧ g2 g a b = -1 then -3 * e + 1
  else 1 - e

/-- `e₂ = num / 2`. -/
def e2 (g e : ℤ) (a b : ℕ) : ℤ := num g e a b / 2

/-- `χ(e) = +1` on `e mod 4 ∈ {0,1}`, `-1` on `{2,3}`. -/
def chi (e : ℤ) : ℤˣ := if e % 4 = 0 ∨ e % 4 = 1 then 1 else -1

/-- Admissible branches. -/
def Adm (e : ℤ) (a b : ℕ) : Prop :=
  (e % 2 = 0 ∧ ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1))) ∨
    (e % 2 = 1 ∧ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)))

/-- The flip set: stay with `a = 1` and `g` odd; up with `g` even, `g < 0`; down with `g` even,
`g ≥ 0`. -/
def Flip (g : ℤ) (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 1 ∧ g % 2 = 1) ∨ (a = 0 ∧ b = 1 ∧ g % 2 = 0 ∧ g < 0) ∨
    (a = 1 ∧ b = 0 ∧ g % 2 = 0 ∧ 0 ≤ g)

instance (g : ℤ) (a b : ℕ) : Decidable (Flip g a b) := by
  unfold Flip
  infer_instance

theorem pow3_mod4 (n : ℕ) :
    ((3 : ℤ) ^ n % 4 = 1 ∧ n % 2 = 0) ∨ ((3 : ℤ) ^ n % 4 = 3 ∧ n % 2 = 1) := by
  induction n with
  | zero => left; simp
  | succ n ih =>
      rw [pow_succ]
      omega

theorem pow3_toNat {k : ℤ} (hk : 0 ≤ k) :
    ((3 : ℤ) ^ k.toNat % 4 = 1 ∧ k % 2 = 0) ∨ ((3 : ℤ) ^ k.toNat % 4 = 3 ∧ k % 2 = 1) := by
  have h := pow3_mod4 k.toNat
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  omega

theorem num_00 (g e : ℤ) : num g e 0 0 = e := by
  have h2 : g2 g 0 0 = g := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_11_nonneg {g : ℤ} (hg : 0 ≤ g) (e : ℤ) : num g e 1 1 = 3 * e + 1 - 3 ^ g.toNat := by
  have h2 : g2 g 1 1 = g := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_11_neg {g : ℤ} (hg : g < 0) (e : ℤ) : num g e 1 1 = 3 * e + 1 - 3 ^ (-g).toNat := by
  have h2 : g2 g 1 1 = g := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_10_pos {g : ℤ} (hg : 1 ≤ g) (e : ℤ) : num g e 1 0 = e - 3 ^ (g - 1).toNat := by
  have h2 : g2 g 1 0 = g - 1 := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_10_zero (e : ℤ) : num 0 e 1 0 = -3 * e + 1 := by
  have h2 : g2 0 1 0 = -1 := by unfold g2; norm_num
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_10_neg {g : ℤ} (hg : g < 0) (e : ℤ) : num g e 1 0 = 3 * e + 1 := by
  have h2 : g2 g 1 0 = g - 1 := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_01_nonneg {g : ℤ} (hg : 0 ≤ g) (e : ℤ) : num g e 0 1 = 3 * e + 1 := by
  have h2 : g2 g 0 1 = g + 1 := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

theorem num_01_negone (e : ℤ) : num (-1) e 0 1 = 1 - e := by
  have h2 : g2 (-1) 0 1 = 0 := by unfold g2; norm_num
  unfold num
  rw [h2]
  split_ifs <;> first | omega | simp_all

theorem num_01_le {g : ℤ} (hg : g ≤ -2) (e : ℤ) :
    num g e 0 1 = e - 3 ^ (-(g + 1)).toNat := by
  have h2 : g2 g 0 1 = g + 1 := by unfold g2; push_cast; ring
  unfold num
  rw [h2]
  split_ifs <;> omega

/-- **(i)** `num` is even on every admissible branch. -/
theorem num_even (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) : num g e a b % 2 = 0 := by
  rcases hA with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [num_00]; omega
  · rcases le_or_gt 0 g with hg | hg
    · rw [num_11_nonneg hg]; have := pow3_toNat hg; omega
    · rw [num_11_neg hg]; have := pow3_toNat (show 0 ≤ -g by omega); omega
  · rcases lt_trichotomy g 0 with hg | rfl | hg
    · rw [num_10_neg hg]; omega
    · rw [num_10_zero]; omega
    · rw [num_10_pos hg]; have := pow3_toNat (show 0 ≤ g - 1 by omega); omega
  · rcases le_or_gt 0 g with hg | hg
    · rw [num_01_nonneg hg]; omega
    · rcases eq_or_lt_of_le (show g ≤ -1 by omega) with rfl | hg'
      · rw [num_01_negone]; omega
      · rw [num_01_le (by omega)]; have := pow3_toNat (show 0 ≤ -(g + 1) by omega); omega

/-- The parity form of the pullback: `e₂ ≡ ⌊(e mod 4)/2⌋ + [Flip] (mod 2)`. -/
theorem e2_parity (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) :
    (e2 g e a b - (e % 4 / 2 + if Flip g a b then 1 else 0)) % 2 = 0 := by
  unfold e2
  rcases hA with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [num_00]
    split_ifs with hc <;> (unfold Flip at hc; omega)
  · rcases le_or_gt 0 g with hg | hg
    · rw [num_11_nonneg hg]; have := pow3_toNat hg
      split_ifs with hc <;> (unfold Flip at hc; omega)
    · rw [num_11_neg hg]; have := pow3_toNat (show 0 ≤ -g by omega)
      split_ifs with hc <;> (unfold Flip at hc; omega)
  · rcases lt_trichotomy g 0 with hg | rfl | hg
    · rw [num_10_neg hg]
      split_ifs with hc <;> (unfold Flip at hc; omega)
    · rw [num_10_zero]
      split_ifs with hc <;> (unfold Flip at hc; omega)
    · rw [num_10_pos hg]; have := pow3_toNat (show 0 ≤ g - 1 by omega)
      split_ifs with hc <;> (unfold Flip at hc; omega)
  · rcases le_or_gt 0 g with hg | hg
    · rw [num_01_nonneg hg]
      split_ifs with hc <;> (unfold Flip at hc; omega)
    · rcases eq_or_lt_of_le (show g ≤ -1 by omega) with rfl | hg'
      · rw [num_01_negone]
        split_ifs with hc <;> (unfold Flip at hc; omega)
      · rw [num_01_le (by omega)]; have := pow3_toNat (show 0 ≤ -(g + 1) by omega)
        split_ifs with hc <;> (unfold Flip at hc; omega)

theorem chi_eq (e : ℤ) : chi e = (e % 4 / 2).negOnePow := by
  unfold chi
  split_ifs with h
  · rw [show e % 4 / 2 = 0 by omega, Int.negOnePow_zero]
  · rw [show e % 4 / 2 = 1 by omega, Int.negOnePow_one]

theorem flip_pos {x e : ℤ} (h : (x - (e % 4 / 2 + 1)) % 2 = 0) : x.negOnePow = -chi e := by
  rw [chi_eq, ← Int.negOnePow_succ, Int.negOnePow_eq_iff, Int.even_iff]
  exact h

theorem flip_neg {x e : ℤ} (h : (x - (e % 4 / 2 + 0)) % 2 = 0) : x.negOnePow = chi e := by
  rw [chi_eq, Int.negOnePow_eq_iff, Int.even_iff]
  omega

/-- **Pullback, all channels.** `(-1)^{e₂} = -χ(e)` on `Flip`, `= χ(e)` otherwise. -/
theorem pullback (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) :
    (e2 g e a b).negOnePow = if Flip g a b then -chi e else chi e := by
  have hp := e2_parity g hA
  by_cases hc : Flip g a b
  · rw [ite_eq_left hc] at hp ⊢
    exact flip_pos hp
  · rw [ite_eq_right hc] at hp ⊢
    exact flip_neg hp

/-- **(ii)** Stay (`e` even): `(-1)^{e₂} = (-1)^{e/2 + a g}`. -/
theorem stay_parity (g : ℤ) {e : ℤ} {a b : ℕ} (he : e % 2 = 0)
    (hab : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) :
    (e2 g e a b).negOnePow = (e / 2 + a * g).negOnePow := by
  have hp := e2_parity g (Or.inl ⟨he, hab⟩ : Adm e a b)
  rw [Int.negOnePow_eq_iff, Int.even_iff]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · split_ifs at hp with hc <;> (unfold Flip at hc; push_cast; omega)
  · split_ifs at hp with hc <;> (unfold Flip at hc; push_cast; omega)

/-- **(iii)** Entrant (`e` odd): flip exactly when `g` is even and the step crosses the `g` sign
boundary (up with `g < 0`, down with `g ≥ 0`). -/
theorem entrant_parity (g : ℤ) {e : ℤ} {a b : ℕ} (he : e % 2 = 1)
    (hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) :
    (e2 g e a b).negOnePow =
      if g % 2 = 0 ∧ ((a = 0 ∧ b = 1 ∧ g < 0) ∨ (a = 1 ∧ b = 0 ∧ 0 ≤ g)) then -chi e
      else chi e := by
  have h := pullback g (Or.inr ⟨he, hab⟩ : Adm e a b)
  have hiff : Flip g a b ↔ (g % 2 = 0 ∧ ((a = 0 ∧ b = 1 ∧ g < 0) ∨ (a = 1 ∧ b = 0 ∧ 0 ≤ g))) := by
    unfold Flip
    omega
  by_cases hc : g % 2 = 0 ∧ ((a = 0 ∧ b = 1 ∧ g < 0) ∨ (a = 1 ∧ b = 0 ∧ 0 ≤ g))
  · rw [ite_eq_left hc]
    rw [ite_eq_left (hiff.mpr hc)] at h
    exact h
  · rw [ite_eq_right hc]
    rw [ite_eq_right (mt hiff.mp hc)] at h
    exact h

/-- **(iv)** Landing `r = (g₂ - 3) mod 4` odd: `(-1)^{e₂} = χ(e)` in every channel. -/
theorem landing_odd (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b)
    (hr : (g2 g a b - 3) % 4 % 2 = 1) : (e2 g e a b).negOnePow = chi e := by
  have h := pullback g hA
  have hf : ¬ Flip g a b := by
    unfold Flip g2 at *
    unfold Adm at hA
    omega
  rw [ite_eq_right hf] at h
  exact h

/-- **(iv)** Landing `r` even: `(-1)^{e₂} = -χ(e)` iff stay with `a = 1`, or entrant up with
`g < 0`, or entrant down with `g ≥ 0`; otherwise `χ(e)`. -/
theorem landing_even (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b)
    (hr : (g2 g a b - 3) % 4 % 2 = 0) :
    (e2 g e a b).negOnePow =
      if (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1 ∧ g < 0) ∨ (a = 1 ∧ b = 0 ∧ 0 ≤ g) then -chi e
      else chi e := by
  have h := pullback g hA
  have hiff : Flip g a b ↔ ((a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1 ∧ g < 0) ∨ (a = 1 ∧ b = 0 ∧ 0 ≤ g)) := by
    unfold Flip
    unfold g2 at hr
    unfold Adm at hA
    omega
  by_cases hc : (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1 ∧ g < 0) ∨ (a = 1 ∧ b = 0 ∧ 0 ≤ g)
  · rw [ite_eq_left hc]
    rw [ite_eq_left (hiff.mpr hc)] at h
    exact h
  · rw [ite_eq_right hc]
    rw [ite_eq_right (mt hiff.mp hc)] at h
    exact h

#print axioms num_even
#print axioms e2_parity
#print axioms pullback
#print axioms stay_parity
#print axioms entrant_parity
#print axioms landing_odd
#print axioms landing_even

end ChiPullbackParity
