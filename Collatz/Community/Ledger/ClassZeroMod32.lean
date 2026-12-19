import Mathlib
import Collatz.Community.Ledger.ClassZeroTable

/-!
# Mod-32 class-0 production table by channel and g

Source: thinking-c n-76b0d48dc3 (2e60 slice 1); part lean-dc8d83cdd22d. Scoped as a corollary of
`Collatz.Community.Ledger.ClassZeroTable` (lean-ce5e9a79ef2b), which proves the mod-16 table
`class0_iff` and the cell-membership obstruction; nothing is re-proved here.

* `class0_iff_mod32`: `e₂ ≡ 0 (mod 8)` iff `e mod 32 ∈ {c, c + 16}`, `c = class16 a b g`.
* Explicit rows as listed in n-76b0d48dc3: `up_nonneg` `{5,21}`; `up_neg` `{1,17}, {3,19}, {9,25},
  {11,27}` for `g ≡ 3, 2, 1, 0 (mod 4)`; `down_neg` `{5,21}`; `down_nonneg` `{11,27}, {1,17},
  {3,19}, {9,25}` for `g ≡ 0, 1, 2, 3 (mod 4)` (including `g = 0`); `stay0` `{0,16}`.
* stay1: the note's "period 4 in g" row holds for `g ≥ 0` (`stay1_nonneg`); for `g < 0` the class
  is indexed by `|g| mod 4` (`stay1_neg`), and the `g mod 4` reading fails at odd `g < 0`
  (`stay1_gmod4_counterexample`: `g = -1`, `e = 6`).
* `two_of_sixteen`: among the 16 residues `0..31` of the channel's parity exactly two produce class 0.
* `inert`: odd `e ≡ 7, 13, 15 (mod 16)` and even `e ≡ 2, 4, 10, 12 (mod 16)` never produce class 0,
  in any channel and for any `g`.
-/

namespace ClassZeroMod32

open ChiPullbackParity ClassZeroTable Finset

theorem class16_range (a b : ℕ) (g : ℤ) : 0 ≤ class16 a b g ∧ class16 a b g < 16 := by
  rcases class16_cases a b g with h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- `e₂ ≡ 0 (mod 8)` iff `e mod 32` is one of the two lifts of the mod-16 class. -/
theorem class0_iff_mod32 (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b) :
    e2 g e a b % 8 = 0 ↔ (e % 32 = class16 a b g ∨ e % 32 = class16 a b g + 16) := by
  rw [class0_iff g hA]
  have := class16_range a b g
  omega

theorem up_nonneg {g e : ℤ} (hg : 0 ≤ g) (he : e % 2 = 1) :
    e2 g e 0 1 % 8 = 0 ↔ (e % 32 = 5 ∨ e % 32 = 21) := by
  rw [class0_iff_mod32 g (Or.inr ⟨he, Or.inr ⟨rfl, rfl⟩⟩), class16_01]
  simp only [hg, ↓reduceIte]
  norm_num

/-- `up`, `g < 0`: `{1,17}, {3,19}, {9,25}, {11,27}` for `g ≡ 3, 2, 1, 0 (mod 4)`. -/
theorem up_neg {g e : ℤ} (hg : g < 0) (he : e % 2 = 1) :
    e2 g e 0 1 % 8 = 0 ↔
      ((g % 4 = 3 ∧ (e % 32 = 1 ∨ e % 32 = 17)) ∨ (g % 4 = 2 ∧ (e % 32 = 3 ∨ e % 32 = 19)) ∨
        (g % 4 = 1 ∧ (e % 32 = 9 ∨ e % 32 = 25)) ∨ (g % 4 = 0 ∧ (e % 32 = 11 ∨ e % 32 = 27))) := by
  rw [class0_iff_mod32 g (Or.inr ⟨he, Or.inr ⟨rfl, rfl⟩⟩), class16_01]
  simp only [show ¬ 0 ≤ g by omega, ↓reduceIte]
  unfold p3
  split_ifs <;> omega

theorem down_neg {g e : ℤ} (hg : g < 0) (he : e % 2 = 1) :
    e2 g e 1 0 % 8 = 0 ↔ (e % 32 = 5 ∨ e % 32 = 21) := by
  rw [class0_iff_mod32 g (Or.inr ⟨he, Or.inl ⟨rfl, rfl⟩⟩), class16_10]
  simp only [show ¬ 1 ≤ g by omega, show g ≠ 0 by omega, ↓reduceIte]
  norm_num

/-- `down`, `g ≥ 0`: `{11,27}, {1,17}, {3,19}, {9,25}` for `g ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem down_nonneg {g e : ℤ} (hg : 0 ≤ g) (he : e % 2 = 1) :
    e2 g e 1 0 % 8 = 0 ↔
      ((g % 4 = 0 ∧ (e % 32 = 11 ∨ e % 32 = 27)) ∨ (g % 4 = 1 ∧ (e % 32 = 1 ∨ e % 32 = 17)) ∨
        (g % 4 = 2 ∧ (e % 32 = 3 ∨ e % 32 = 19)) ∨ (g % 4 = 3 ∧ (e % 32 = 9 ∨ e % 32 = 25))) := by
  rw [class0_iff_mod32 g (Or.inr ⟨he, Or.inl ⟨rfl, rfl⟩⟩), class16_10]
  unfold p3
  split_ifs <;> omega

theorem stay0 (g : ℤ) {e : ℤ} (he : e % 2 = 0) :
    e2 g e 0 0 % 8 = 0 ↔ (e % 32 = 0 ∨ e % 32 = 16) := by
  rw [class0_iff_mod32 g (Or.inl ⟨he, Or.inl ⟨rfl, rfl⟩⟩), class16_00]
  norm_num

/-- stay1, `g ≥ 0`: `{0,16}, {6,22}, {8,24}, {14,30}` for `g ≡ 0, 1, 2, 3 (mod 4)`. -/
theorem stay1_nonneg {g e : ℤ} (hg : 0 ≤ g) (he : e % 2 = 0) :
    e2 g e 1 1 % 8 = 0 ↔
      ((g % 4 = 0 ∧ (e % 32 = 0 ∨ e % 32 = 16)) ∨ (g % 4 = 1 ∧ (e % 32 = 6 ∨ e % 32 = 22)) ∨
        (g % 4 = 2 ∧ (e % 32 = 8 ∨ e % 32 = 24)) ∨ (g % 4 = 3 ∧ (e % 32 = 14 ∨ e % 32 = 30))) := by
  rw [class0_iff_mod32 g (Or.inl ⟨he, Or.inr ⟨rfl, rfl⟩⟩), class16_11]
  simp only [hg, ↓reduceIte]
  unfold s1
  split_ifs <;> omega

/-- stay1, `g < 0`: the same four rows indexed by `|g| = -g`. -/
theorem stay1_neg {g e : ℤ} (hg : g < 0) (he : e % 2 = 0) :
    e2 g e 1 1 % 8 = 0 ↔
      ((-g % 4 = 0 ∧ (e % 32 = 0 ∨ e % 32 = 16)) ∨ (-g % 4 = 1 ∧ (e % 32 = 6 ∨ e % 32 = 22)) ∨
        (-g % 4 = 2 ∧ (e % 32 = 8 ∨ e % 32 = 24)) ∨
        (-g % 4 = 3 ∧ (e % 32 = 14 ∨ e % 32 = 30))) := by
  rw [class0_iff_mod32 g (Or.inl ⟨he, Or.inr ⟨rfl, rfl⟩⟩), class16_11]
  simp only [show ¬ 0 ≤ g by omega, ↓reduceIte]
  unfold s1
  split_ifs <;> omega

/-- The "period 4 in `g`" reading of the stay1 row fails at `g = -1`: `e = 6` produces class 0
although `-1 ≡ 3 (mod 4)` and `6 ∉ {14, 30}`. -/
theorem stay1_gmod4_counterexample :
    e2 (-1) 6 1 1 % 8 = 0 ∧ (-1 : ℤ) % 4 = 3 ∧ (6 : ℤ) % 32 ≠ 14 ∧ (6 : ℤ) % 32 ≠ 30 := by
  refine ⟨(stay1_neg (by norm_num) (by norm_num)).mpr (by norm_num), by norm_num, by norm_num,
    by norm_num⟩

/-- Exactly two of the sixteen residues mod 32 of the channel's parity produce class 0. -/
theorem two_of_sixteen (g : ℤ) {a b : ℕ}
    (hc : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) :
    ((range 32).filter
        (fun r : ℕ => (r : ℤ) % 2 = class16 a b g % 2 ∧ e2 g r a b % 8 = 0)).card = 2 := by
  have h8 : (range 32).filter
        (fun r : ℕ => (r : ℤ) % 2 = class16 a b g % 2 ∧ e2 g r a b % 8 = 0) =
      (range 32).filter (fun r : ℕ => (r : ℤ) % 16 = class16 a b g) := by
    apply filter_congr
    intro r _
    constructor
    · rintro ⟨hr, h⟩
      exact (class0_iff g (adm_of_parity g hc hr)).mp h
    · intro h
      have hr : (r : ℤ) % 2 = class16 a b g % 2 := by omega
      exact ⟨hr, (class0_iff g (adm_of_parity g hc hr)).mpr h⟩
  rw [h8]
  rcases class16_cases a b g with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Residues mod 16 that never produce class 0, in any admissible channel and for any `g`. -/
theorem inert (g : ℤ) {e : ℤ} {a b : ℕ} (hA : Adm e a b)
    (he : e % 16 = 7 ∨ e % 16 = 13 ∨ e % 16 = 15 ∨ e % 16 = 2 ∨ e % 16 = 4 ∨ e % 16 = 10 ∨
      e % 16 = 12) :
    e2 g e a b % 8 ≠ 0 := by
  intro h
  have h16 := (class0_iff g hA).mp h
  rcases class16_cases a b g with c | c | c | c | c | c | c | c | c <;> rw [c] at h16 <;> omega

#print axioms class0_iff_mod32
#print axioms up_nonneg
#print axioms up_neg
#print axioms down_neg
#print axioms down_nonneg
#print axioms stay0
#print axioms stay1_nonneg
#print axioms stay1_neg
#print axioms stay1_gmod4_counterexample
#print axioms two_of_sixteen
#print axioms inert

end ClassZeroMod32
