import Mathlib
import Collatz.Community.Ledger.ChiPullbackParity

/-!
# Class-0 production congruence table and cell-membership obstruction

Source: thinking-c n-0415780b0e §4 (think-bf5b2835d570 slice 1); part lean-ce5e9a79ef2b.
Transition, `e₂`, `g₂` and admissible branches as in `Collatz.Community.Ledger.ChiPullbackParity`
(lean-5a65119b2a52, lean-2f04875c698b).

**(a) Table.** `class0_iff`: on every admissible branch and for every integer `g`,
`e₂ ≡ 0 (mod 8)` iff `e ≡ class16 a b g (mod 16)`, where
* stay0 `(0,0)`: `0`;
* stay1 `(1,1)`: `0, 6, 8, 14` for `|g| mod 4 = 0, 1, 2, 3`, i.e. `11 (3^{|g|} - 1) mod 16`
  (`class16_stay1_formula`);
* down `(1,0)`: `3^{g-1} mod 16 ∈ {1, 3, 9, 11}` for `g ≥ 1`; **`11` for `g = 0`**; `5` for `g ≤ -1`;
* up `(0,1)`: `5` for `g ≥ 0`; `3^{|g|-1} mod 16 ∈ {1, 3, 9, 11}` for `g ≤ -1`.
Correction: n-0415780b0e and the part state "down `g ≤ 0`: `e = 5`"; at `g = 0` (where
`num = -3e + 1`) the class is `11` (`down_zero_witness`: `e = 11` gives `e₂ = -16`, `e = 5` gives
`e₂ = -7`).
`even_iff`: `e₂` even iff `e ≡ class16 a b g (mod 4)`.

**Corollaries.** `weighted_class0`, `weighted_even`: for any finite weighted family of admissible
states in one channel, the class-0 and even-landing masses equal the masses of the named `e mod 16`
and `e mod 4` classes. `uniform_counts`: among the residues `0..15` of the channel's parity
(admissible by `adm_of_parity`), exactly one lands in class 0 and exactly four land even, so uniform
`e mod 16` gives class-0 rate `1/4` among even landings.

**(b) Obstruction** (`obstruction`): at `g = 4` (`d = 1`), `e = 8` and `e = 0` lie in the same cell
(`d mod 4 = 1`, `e` even); under both even channels `e = 8` lands at `e₂ ≡ 4 (mod 8)` (stay0
`e₂ = 4`, stay1 `e₂ = -28`) and `e = 0` at `e₂ ≡ 0 (mod 8)` (`0`, `-40`), all landing in
`d₂ mod 4 = 1` with `e₂` even. So cell membership alone does not bound the class-0 share.
-/

namespace ClassZeroTable

open ChiPullbackParity Finset

theorem pow3_mod16 (n : ℕ) :
    ((3 : ℤ) ^ n % 16 = 1 ∧ n % 4 = 0) ∨ ((3 : ℤ) ^ n % 16 = 3 ∧ n % 4 = 1) ∨
      ((3 : ℤ) ^ n % 16 = 9 ∧ n % 4 = 2) ∨ ((3 : ℤ) ^ n % 16 = 11 ∧ n % 4 = 3) := by
  induction n with
  | zero => left; simp
  | succ n ih =>
      rw [pow_succ]
      omega

theorem pow3_toNat_mod16 {k : ℤ} (hk : 0 ≤ k) :
    ((3 : ℤ) ^ k.toNat % 16 = 1 ∧ k % 4 = 0) ∨ ((3 : ℤ) ^ k.toNat % 16 = 3 ∧ k % 4 = 1) ∨
      ((3 : ℤ) ^ k.toNat % 16 = 9 ∧ k % 4 = 2) ∨ ((3 : ℤ) ^ k.toNat % 16 = 11 ∧ k % 4 = 3) := by
  have h := pow3_mod16 k.toNat
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  omega

theorem mod16_cases (e : ℤ) :
    e % 16 = 0 ∨ e % 16 = 1 ∨ e % 16 = 2 ∨ e % 16 = 3 ∨ e % 16 = 4 ∨ e % 16 = 5 ∨
      e % 16 = 6 ∨ e % 16 = 7 ∨ e % 16 = 8 ∨ e % 16 = 9 ∨ e % 16 = 10 ∨ e % 16 = 11 ∨
      e % 16 = 12 ∨ e % 16 = 13 ∨ e % 16 = 14 ∨ e % 16 = 15 := by
  omega

/-- `3^n mod 16` as a function of `n mod 4`. -/
def p3 (n : ℤ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else if n % 4 = 2 then 9 else 11

/-- The stay1 class by `|g| mod 4`. -/
def s1 (n : ℤ) : ℤ := if n % 4 = 0 then 0 else if n % 4 = 1 then 6 else if n % 4 = 2 then 8 else 14

/-- The class-0 residue `e mod 16` for channel `(a, b)` at `g`. -/
def class16 (a b : ℕ) (g : ℤ) : ℤ :=
  if a = 0 ∧ b = 0 then 0
  else if a = 1 ∧ b = 1 then s1 (if 0 ≤ g then g else -g)
  else if a = 1 ∧ b = 0 then (if 1 ≤ g then p3 (g - 1) else if g = 0 then 11 else 5)
  else (if 0 ≤ g then 5 else p3 (-g - 1))

theorem class16_00 (g : ℤ) : class16 0 0 g = 0 := by simp [class16]

theorem class16_11 (g : ℤ) : class16 1 1 g = s1 (if 0 ≤ g then g else -g) := by simp [class16]

theorem class16_10 (g : ℤ) :
    class16 1 0 g = if 1 ≤ g then p3 (g - 1) else if g = 0 then 11 else 5 := by simp [class16]

theorem class16_01 (g : ℤ) : class16 0 1 g = if 0 ≤ g then 5 else p3 (-g - 1) := by simp [class16]

/-- The stay1 class is `11 (3^{|g|} - 1) mod 16`. -/
theorem class16_stay1_formula (g : ℤ) : class16 1 1 g = 11 * (3 ^ g.natAbs - 1) % 16 := by
  rw [class16_11]
  have h := pow3_mod16 g.natAbs
  have hn : (g.natAbs : ℤ) = if 0 ≤ g then g else -g := by
    split_ifs with hg
    · exact Int.natAbs_of_nonneg hg
    · exact Int.ofNat_natAbs_of_nonpos (by omega)
  unfold s1
  split_ifs at hn ⊢ <;> omega

/-- **(a)** `e₂ ≡ 0 (mod 8)` iff `e ≡ class16 a b g (mod 16)`. -/
theorem class0_iff (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) :
    e2 g e a b % 8 = 0 ↔ e % 16 = class16 a b g := by
  unfold e2
  rcases hA with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [num_00, class16_00]
    omega
  · rw [class16_11]
    unfold s1
    rcases le_or_gt 0 g with hg | hg
    · rw [num_11_nonneg hg]
      have := pow3_toNat_mod16 hg
      rcases mod16_cases e with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (split_ifs <;> omega)
    · rw [num_11_neg hg]
      have := pow3_toNat_mod16 (show 0 ≤ -g by omega)
      rcases mod16_cases e with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (split_ifs <;> omega)
  · rw [class16_10]
    rcases lt_trichotomy g 0 with hg | rfl | hg
    · rw [num_10_neg hg]
      split_ifs <;> omega
    · rw [num_10_zero]
      split_ifs <;> omega
    · rw [num_10_pos hg]
      have := pow3_toNat_mod16 (show 0 ≤ g - 1 by omega)
      unfold p3
      rcases mod16_cases e with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        (split_ifs <;> omega)
  · rw [class16_01]
    rcases le_or_gt 0 g with hg | hg
    · rw [num_01_nonneg hg]
      split_ifs <;> omega
    · rcases eq_or_lt_of_le (show g ≤ -1 by omega) with rfl | hg'
      · rw [num_01_negone]
        unfold p3
        split_ifs <;> omega
      · rw [num_01_le (by omega)]
        have := pow3_toNat_mod16 (show 0 ≤ -(g + 1) by omega)
        unfold p3
        rcases mod16_cases e with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          (split_ifs <;> omega)

/-- `e₂` is even iff `e ≡ class16 a b g (mod 4)`. -/
theorem even_iff (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) :
    e2 g e a b % 2 = 0 ↔ e % 4 = class16 a b g % 4 := by
  unfold e2
  rcases hA with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [num_00, class16_00]
    omega
  · rw [class16_11]
    unfold s1
    rcases le_or_gt 0 g with hg | hg
    · rw [num_11_nonneg hg]
      have := pow3_toNat_mod16 hg
      split_ifs <;> omega
    · rw [num_11_neg hg]
      have := pow3_toNat_mod16 (show 0 ≤ -g by omega)
      split_ifs <;> omega
  · rw [class16_10]
    rcases lt_trichotomy g 0 with hg | rfl | hg
    · rw [num_10_neg hg]
      split_ifs <;> omega
    · rw [num_10_zero]
      split_ifs <;> omega
    · rw [num_10_pos hg]
      have := pow3_toNat_mod16 (show 0 ≤ g - 1 by omega)
      unfold p3
      split_ifs <;> omega
  · rw [class16_01]
    rcases le_or_gt 0 g with hg | hg
    · rw [num_01_nonneg hg]
      split_ifs <;> omega
    · rcases eq_or_lt_of_le (show g ≤ -1 by omega) with rfl | hg'
      · rw [num_01_negone]
        unfold p3
        split_ifs <;> omega
      · rw [num_01_le (by omega)]
        have := pow3_toNat_mod16 (show 0 ≤ -(g + 1) by omega)
        unfold p3
        split_ifs <;> omega

/-- The `g = 0` down cell: class `11`, not `5`. -/
theorem down_zero_witness : e2 0 11 1 0 = -16 ∧ e2 0 5 1 0 = -7 ∧ class16 1 0 0 = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold e2; rw [num_10_zero]; norm_num
  · unfold e2; rw [num_10_zero]; norm_num
  · simp [class16]

/-- **Corollary.** Class-0 mass of a finite weighted family in one channel equals the mass of
the named `e mod 16` class. -/
theorem weighted_class0 {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g e : ι → ℤ) {a b : ℕ}
    (hA : ∀ i ∈ S, Adm (e i) a b) :
    ∑ i ∈ S, w i * (if e2 (g i) (e i) a b % 8 = 0 then 1 else 0) =
      ∑ i ∈ S, w i * (if e i % 16 = class16 a b (g i) then 1 else 0) := by
  apply sum_congr rfl
  intro i hi
  simp only [class0_iff (g i) (hA i hi)]

/-- **Corollary.** Even-landing mass equals the mass of the named `e mod 4` class. -/
theorem weighted_even {ι : Type*} (S : Finset ι) (w : ι → ℝ) (g e : ι → ℤ) {a b : ℕ}
    (hA : ∀ i ∈ S, Adm (e i) a b) :
    ∑ i ∈ S, w i * (if e2 (g i) (e i) a b % 2 = 0 then 1 else 0) =
      ∑ i ∈ S, w i * (if e i % 4 = class16 a b (g i) % 4 then 1 else 0) := by
  apply sum_congr rfl
  intro i hi
  simp only [even_iff (g i) (hA i hi)]

theorem class16_cases (a b : ℕ) (g : ℤ) :
    class16 a b g = 0 ∨ class16 a b g = 1 ∨ class16 a b g = 3 ∨ class16 a b g = 5 ∨
      class16 a b g = 6 ∨ class16 a b g = 8 ∨ class16 a b g = 9 ∨ class16 a b g = 11 ∨
      class16 a b g = 14 := by
  unfold class16 s1 p3
  split_ifs <;> simp

/-- The class has the parity of the channel. -/
theorem class16_parity (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) :
    class16 a b g % 2 = e % 2 := by
  rcases hA with ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [class16_00]; omega
  · rw [class16_11]; unfold s1; split_ifs <;> omega
  · rw [class16_10]; unfold p3; split_ifs <;> omega
  · rw [class16_01]; unfold p3; split_ifs <;> omega

/-- In each channel, a residue of the class's parity is admissible. -/
theorem adm_of_parity (g : ℤ) {a b : ℕ}
    (hc : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) {r : ℤ}
    (hr : r % 2 = class16 a b g % 2) : Adm r a b := by
  unfold Adm
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [class16_00] at hr; omega
  · rw [class16_11] at hr; unfold s1 at hr; split_ifs at hr <;> omega
  · rw [class16_10] at hr; unfold p3 at hr; split_ifs at hr <;> omega
  · rw [class16_01] at hr; unfold p3 at hr; split_ifs at hr <;> omega

/-- Counting over the residues `0..15` of the channel's parity: exactly one lands in class 0 and
exactly four land even. Hence uniform `e mod 16` gives class-0 rate `1/4` among even landings. -/
theorem uniform_counts (g : ℤ) {a b : ℕ}
    (hc : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) :
    ((range 16).filter
        (fun r : ℕ => (r : ℤ) % 2 = class16 a b g % 2 ∧ e2 g r a b % 8 = 0)).card = 1 ∧
      ((range 16).filter
        (fun r : ℕ => (r : ℤ) % 2 = class16 a b g % 2 ∧ e2 g r a b % 2 = 0)).card = 4 := by
  have h8 : (range 16).filter
        (fun r : ℕ => (r : ℤ) % 2 = class16 a b g % 2 ∧ e2 g r a b % 8 = 0) =
      (range 16).filter (fun r : ℕ => (r : ℤ) % 16 = class16 a b g) := by
    apply filter_congr
    intro r _
    constructor
    · rintro ⟨hr, h⟩
      exact (class0_iff g (adm_of_parity g hc hr)).mp h
    · intro h
      have hr : (r : ℤ) % 2 = class16 a b g % 2 := by omega
      exact ⟨hr, (class0_iff g (adm_of_parity g hc hr)).mpr h⟩
  have h2 : (range 16).filter
        (fun r : ℕ => (r : ℤ) % 2 = class16 a b g % 2 ∧ e2 g r a b % 2 = 0) =
      (range 16).filter (fun r : ℕ => (r : ℤ) % 4 = class16 a b g % 4) := by
    apply filter_congr
    intro r _
    constructor
    · rintro ⟨hr, h⟩
      exact (even_iff g (adm_of_parity g hc hr)).mp h
    · intro h
      have hr : (r : ℤ) % 2 = class16 a b g % 2 := by omega
      exact ⟨hr, (even_iff g (adm_of_parity g hc hr)).mpr h⟩
  rw [h8, h2]
  rcases class16_cases a b g with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **(b) Obstruction.** Same cell (`g = 4`, `d mod 4 = 1`, `e` even), opposite class-0 outcome under
both even channels, all landings in `d₂ mod 4 = 1` with `e₂` even. -/
theorem obstruction :
    e2 4 8 0 0 = 4 ∧ e2 4 8 1 1 = -28 ∧ e2 4 0 0 0 = 0 ∧ e2 4 0 1 1 = -40 ∧
      ((4 : ℤ) - 3) % 4 = 1 ∧ (g2 4 0 0 - 3) % 4 = 1 ∧ (g2 4 1 1 - 3) % 4 = 1 ∧
      (4 : ℤ) % 8 = 4 ∧ (-28 : ℤ) % 8 = 4 ∧ (0 : ℤ) % 8 = 0 ∧ (-40 : ℤ) % 8 = 0 := by
  have h1 : e2 4 8 1 1 = -28 := by
    unfold e2; rw [num_11_nonneg (by norm_num)]; norm_num
  have h2 : e2 4 0 1 1 = -40 := by
    unfold e2; rw [num_11_nonneg (by norm_num)]; norm_num
  refine ⟨?_, h1, ?_, h2, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · unfold e2; rw [num_00]; norm_num
  · unfold e2; rw [num_00]; norm_num
  · unfold g2; norm_num
  · unfold g2; norm_num

#print axioms class16_stay1_formula
#print axioms class0_iff
#print axioms even_iff
#print axioms down_zero_witness
#print axioms weighted_class0
#print axioms weighted_even
#print axioms class16_parity
#print axioms adm_of_parity
#print axioms uniform_counts
#print axioms obstruction

end ClassZeroTable
