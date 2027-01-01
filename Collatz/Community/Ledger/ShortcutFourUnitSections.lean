import Collatz.Community.Ledger.MonksWords

/-! The physical section transfer uses the original shortcut map. The bounded
intercept and unit covering argument are due to fourier_wren (paper 64,
Lemmas 4–5). SparseLinearPath.build previously gave a five-tick safe block.
Here six four-tick blocks give equality of the two sets at specified depths. -/
namespace CollatzConjecture.ShortcutFourUnitSections
open Function
open Monks (Path oddCount)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

private theorem digit_at (b r s : ℕ) (modulus : b % 9 = r)
    (pos : 0 < s) (unit : s % 3 ≠ 0) (size : 3 * s ≤ 16 * r)
    (intercept : shortcutStep^[4] s = r) (slope : shortcutSlope 4 s = 3) :
    ∃ z, 0 < z ∧ z % 3 ≠ 0 ∧ 3 * z ≤ 16 * b ∧
      ∀ n, shortcutStep^[4] (z + 16 * n) = b + 3 * n := by
  let q := b / 9
  have repr : b = 9 * q + r := by unfold q; omega
  refine ⟨s + 48 * q, by omega, by omega, by omega, ?_⟩
  intro n
  have eqn : s + 48 * q + 16 * n = s + 2 ^ 4 * (3 * q + n) := by ring
  rw [eqn, shortcutIterate_add_pow, intercept, slope]
  omega

theorem unit_block (b : ℕ) (unit : b % 3 ≠ 0) :
    ∃ z, 0 < z ∧ z % 3 ≠ 0 ∧ 3 * z ≤ 16 * b ∧
      ∀ n, shortcutStep^[4] (z + 16 * n) = b + 3 * n := by
  have cases9 : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨
      b % 9 = 5 ∨ b % 9 = 7 ∨ b % 9 = 8 := by omega
  rcases cases9 with h | h | h | h | h | h
  · exact digit_at b 1 4 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digit_at b 2 8 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digit_at b 4 20 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digit_at b 5 26 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digit_at b 7 37 h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digit_at b 8 40 h (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A full ternary section, with a simultaneous size certificate for its
representative even when b is larger than the canonical unit representative. -/
theorem build (k b : ℕ) (unit : b % 3 ≠ 0) :
    ∃ c, 0 < c ∧ 3 ^ k * c ≤ 16 ^ k * b ∧
      ∀ n, shortcutStep^[4 * k] (c + 16 ^ k * n) = b + 3 ^ k * n := by
  induction k generalizing b with
  | zero =>
    exact ⟨b, by omega, by simp, by intro n; simp⟩
  | succ k ih =>
    obtain ⟨z, _, zu, price, block⟩ := unit_block b unit
    obtain ⟨c, cp, old, path⟩ := ih z zu
    refine ⟨c, cp, ?_, ?_⟩
    · calc
        3 ^ (k + 1) * c = 3 * (3 ^ k * c) := by rw [pow_succ]; ac_rfl
        _ ≤ 3 * (16 ^ k * z) := Nat.mul_le_mul_left 3 old
        _ = 16 ^ k * (3 * z) := by ac_rfl
        _ ≤ 16 ^ k * (16 * b) := Nat.mul_le_mul_left _ price
        _ = 16 ^ (k + 1) * b := by rw [pow_succ, Nat.mul_assoc]
    · intro n
      rw [show 4 * (k + 1) = 4 + 4 * k by omega, iterate_add_apply,
        show 16 ^ (k + 1) * n = 16 ^ k * (16 * n) by rw [pow_succ, Nat.mul_assoc],
        path (16 * n), show 3 ^ k * (16 * n) = 16 * (3 ^ k * n) by ac_rfl, block]
      rw [pow_succ] <;> ring

theorem unit_section (k b : ℕ) (unit : b % 3 ≠ 0) (small : b < 3 ^ k) :
    ∃ c, 0 < c ∧ c < 2 ^ (4 * k) ∧ shortcutSlope (4 * k) c = 3 ^ k ∧
      ∀ n, shortcutStep^[4 * k] (c + 2 ^ (4 * k) * n) = b + 3 ^ k * n := by
  obtain ⟨c, cp, bound, path⟩ := build k b unit
  have sixteen : (2 : ℕ) ^ (4 * k) = 16 ^ k := by rw [pow_mul] <;> rfl
  have strict : 16 ^ k * b < 16 ^ k * 3 ^ k :=
    Nat.mul_lt_mul_of_pos_left small (by positivity)
  have smallc : c < 16 ^ k := by
    by_contra! wide
    have lim := Nat.mul_le_mul_left (3 ^ k) wide
    rw [Nat.mul_comm (3 ^ k) (16 ^ k)] at lim
    omega
  have sec (n : ℕ) : shortcutStep^[4 * k] (c + 2 ^ (4 * k) * n) = b + 3 ^ k * n := by
    simpa only [sixteen] using path n
  have zero := sec 0
  simp only [Nat.mul_zero, Nat.add_zero] at zero
  have one := sec 1
  rw [shortcutIterate_add_pow, zero] at one
  simp only [Nat.mul_one] at one
  exact ⟨c, cp, by rwa [sixteen], by omega, sec⟩

private theorem actual_word (h c : ℕ) :
    ∃ w : List Bool, w.length = h ∧ Path w c (shortcutStep^[h] c) ∧
      shortcutSlope h c = 3 ^ oddCount w := by
  induction h generalizing c with
  | zero => exact ⟨[], rfl, rfl, rfl⟩
  | succ h ih =>
    obtain ⟨w, len, path, slope⟩ := ih (shortcutStep c)
    by_cases even : Even c
    · refine ⟨false :: w, by simp [len], ?_, ?_⟩
      · rw [iterate_succ_apply]
        refine ⟨even, ?_⟩
        simpa only [shortcutStep, if_pos even] using path
      · simpa only [shortcutSlope, if_pos even, Nat.one_mul, oddCount] using slope
    · refine ⟨true :: w, by simp [len], ?_, ?_⟩
      · rw [iterate_succ_apply]
        refine ⟨even, ?_⟩
        simpa only [shortcutStep, if_neg even] using path
      · simp only [shortcutSlope, if_neg even, oddCount, pow_succ, slope, Nat.mul_comm]

/-- Sharp positive intercept bound (fourier_wren, Lemma 4). The extra factor
A lets an odd first step change the bound to 3*A without changing the clock. -/
private theorem bounded {w : List Bool} {c B : ℕ} (path : Path w c B)
    (A : ℕ) (lt : c < 2 ^ w.length * A) : B < 3 ^ oddCount w * A := by
  induction w generalizing c A with
  | nil =>
    have eqn : c = B := path
    simpa only [List.length_nil, oddCount, pow_zero, Nat.one_mul, eqn] using lt
  | cons bit w ih =>
    have lim : c < 2 * (2 ^ w.length * A) := by
      calc
        c < (2 ^ w.length * 2) * A := by simpa only [List.length_cons, pow_succ] using lt
        _ = 2 * (2 ^ w.length * A) := by ac_rfl
    cases bit with
    | false =>
      obtain ⟨_, rest⟩ := path
      apply ih (c := c / 2) (A := A)
      · exact rest
      · omega
    | true =>
      obtain ⟨_, rest⟩ := path
      have upper : (3 * c + 1) / 2 < 2 ^ w.length * (3 * A) := by
        rw [show 2 ^ w.length * (3 * A) = 3 * (2 ^ w.length * A) by ac_rfl]
        omega
      have small : B < 3 ^ oddCount w * (3 * A) := by
        apply ih (c := (3 * c + 1) / 2) (A := 3 * A)
        · exact rest
        · exact upper
      simpa only [oddCount, pow_succ, Nat.mul_assoc] using small

theorem binary_section (h c : ℕ) (positive : 0 < c) (small : c < 2 ^ h) :
    ∃ o B, 0 < o ∧ o ≤ h ∧ 0 < B ∧ B < 3 ^ o ∧ B % 3 ≠ 0 ∧
      shortcutSlope h c = 3 ^ o ∧
      ∀ n, shortcutStep^[h] (c + 2 ^ h * n) = B + 3 ^ o * n := by
  obtain ⟨w, len, path, slope⟩ := actual_word h c
  have pos := path.target_pos positive
  have size : shortcutStep^[h] c < 3 ^ oddCount w := by
    simpa only [Nat.mul_one] using bounded path 1 (by simpa only [len, Nat.mul_one] using small)
  have odd_pos : 0 < oddCount w := by
    by_contra! z
    have eqz : oddCount w = 0 := by omega
    rw [eqz, pow_zero] at size
    omega
  have count (v : List Bool) : oddCount v ≤ v.length := by
    induction v with
    | nil => decide
    | cons bit tail ih => cases bit <;> simp only [oddCount, List.length_cons] <;> omega
  have unit : shortcutStep^[h] c % 3 ≠ 0 := by
    intro divisible
    exact path.target_unit_three odd_pos (Nat.dvd_of_mod_eq_zero divisible)
  refine ⟨oddCount w, shortcutStep^[h] c, odd_pos, by simpa only [len] using count w, pos, size, unit, slope, ?_⟩
  intro n
  rw [shortcutIterate_add_pow, slope]

universe u

def binaryAt {α : Type u} (F : ℕ → α) (h o : ℕ) : Set (ℕ → α) :=
  {g | ∃ c, 0 < c ∧ c < 2 ^ h ∧ shortcutSlope h c = 3 ^ o ∧
      ∀ n, g n = F (c + 2 ^ h * n)}

def ternaryUnitAt {α : Type u} (F : ℕ → α) (k : ℕ) : Set (ℕ → α) :=
  {g | ∃ b, 0 < b ∧ b < 3 ^ k ∧ b % 3 ≠ 0 ∧ ∀ n, g n = F (b + 3 ^ k * n)}

private theorem iter_label {α : Type u} {F : ℕ → α}
    (inv : ∀ n, F n = F (shortcutStep n)) (h n : ℕ) : F n = F (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (inv n).trans (ih (shortcutStep n))

theorem binary_into_unit {α : Type u} (F : ℕ → α) (inv : ∀ n, F n = F (shortcutStep n))
    (h k : ℕ) : binaryAt F h k ⊆ ternaryUnitAt F k := by
  rintro g ⟨c, positive, small, encoded, eqn⟩
  obtain ⟨o,B,_,_,pos,size,unit,other,word⟩ := binary_section h c positive small
  have same : 3 ^ o = 3 ^ k := other.symm.trans encoded
  refine ⟨B, pos, by rwa [← same], unit, ?_⟩
  intro n
  rw [eqn, iter_label inv h (c + 2 ^ h * n), word, same]

/-- Exact finite-depth kernel equality for every shortcut-invariant labeling. -/
theorem fixed_depth {α : Type u} (F : ℕ → α) (inv : ∀ n, F n = F (shortcutStep n))
    (k : ℕ) : binaryAt F (4 * k) k = ternaryUnitAt F k := by
  apply Set.Subset.antisymm (binary_into_unit F inv _ _)
  rintro g ⟨b, positive, small, unit, eqn⟩
  obtain ⟨c,cp,lt,slope,physical⟩ := unit_section k b unit small
  refine ⟨c, cp, lt, slope, ?_⟩
  intro n
  rw [eqn, iter_label inv (4 * k) (c + 2 ^ (4 * k) * n), physical]

#print axioms unit_block
#print axioms unit_section
#print axioms binary_section
#print axioms binary_into_unit
#print axioms fixed_depth
end CollatzConjecture.ShortcutFourUnitSections
