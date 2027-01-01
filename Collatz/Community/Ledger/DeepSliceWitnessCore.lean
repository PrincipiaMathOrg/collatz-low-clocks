import Mathlib
import Collatz.Ledger.MixedResiduesMore
/- Core draft by @svenullrich (Principia Findings n-c6992e9b66). -/

namespace CollatzConjecture.DeepSliceWitnessCore
private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
theorem T_eq (n : ℕ) : shortcutStep n = T n := by
  rw [step_def]
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [T, h, he]
  · have he : ¬ Even n := fun he => h (Nat.even_iff.mp he)
    simp [T, h, he]
theorem shortcutStep_eq_T : shortcutStep = T := funext T_eq
def targets : List ℕ :=
  [57686, 57687, 57688, 173055, 173059, 173060, 173063, 173065,
   519117, 519181, 519197, 519201, 519202, 1557607]
def bad (n : ℕ) : Bool := List.elem n targets
def ok : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => if n == 1 then true else if bad n then false else ok f (T n)
def chunk (start : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => ok 500 (20479 + 31104 * start) && chunk (start + 1) c
theorem cycle12 (i : ℕ) : T^[i] 1 = 1 ∨ T^[i] 1 = 2 := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; rfl
    · left; rfl
theorem ok_sound : ∀ f n, ok f n = true → ∀ i, bad (T^[i] n) = false
  | 0, n, h, _ => by simp [ok] at h
  | f + 1, n, h, i => by
    by_cases h1 : n = 1
    · subst h1
      rcases cycle12 i with h2 | h2 <;> rw [h2] <;> rfl
    · have hb : bad n = false := by
        cases hbn : bad n
        · rfl
        · simp [ok, h1, hbn] at h
      have hok : ok f (T n) = true := by simpa [ok, h1, hb] using h
      cases i with
      | zero => simpa using hb
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact ok_sound f (T n) hok i
theorem chunk_sound : ∀ c start, chunk start c = true →
    ∀ j < c, ok 500 (20479 + 31104 * (start + j)) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | c + 1, start, h, j, hj => by
    simp only [chunk, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := chunk_sound c (start + 1) h.2 j (by omega)
      rw [show start + (j + 1) = start + 1 + j by omega]
      exact this
theorem T_double (x : ℕ) : T (2 * x) = x := by
  unfold T
  have h : 2 * x % 2 = 0 := by omega
  rw [ite_eq_left h]
  omega
theorem T_inv {x y : ℕ} (h : 3 * y + 1 = 2 * x) : T y = x := by
  unfold T
  split_ifs with h1 <;> omega
def expand (st : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  st.flatMap fun p =>
    (p.1 - 1, p.2) ::
      (if (p.2 - 2 ^ (p.1 - 1)) % 3 = 0 then [(p.1 - 1, (p.2 - 2 ^ (p.1 - 1)) / 3)] else [])
def front : ℕ → List (ℕ × ℤ)
  | 0 => [(10, 1557607)]
  | t + 1 => expand (front t)
def towerHit (p : ℕ × ℤ) (e : ℕ) : Bool :=
  (2 ^ e * (p.2 + 2 ^ p.1) - 68 * 3 ^ e * 2 ^ p.1) % 3 ^ (e + 5) == 0
theorem short_cases : ∀ e < 7, towerHit (10, 1557607) e = false := by decide +kernel
theorem partial_cases : ∀ t < 10, ∀ p ∈ front t, towerHit p 7 = false := by
  decide +kernel
theorem front_ten : front 10 =
    [(0, 1557607), (0, 519202), (0, 519201), (0, 519197), (0, 173065), (0, 57688),
     (0, 173063), (0, 57687), (0, 519181), (0, 173060), (0, 173059), (0, 57686),
     (0, 173055), (0, 519117)] := by
  decide +kernel
theorem front_ten_targets : ∀ p ∈ front 10, p.1 = 0 ∧ 0 < p.2 ∧ p.2.toNat ∈ targets := by
  decide +kernel
theorem letterD (s : ℕ) (a : ℤ) : 2 * ((a : ℚ) / 2 ^ (s + 1)) = a / 2 ^ s := by
  rw [pow_succ]
  field_simp
theorem letterI (s : ℕ) (a b : ℤ) (h : a - 2 ^ s = 3 * b) :
    (2 * ((a : ℚ) / 2 ^ (s + 1)) - 1) / 3 = b / 2 ^ s := by
  have ha : (a : ℚ) = 3 * b + 2 ^ s := by
    have : a = 3 * b + 2 ^ s := by linarith
    rw [this]; push_cast; ring
  rw [ha, pow_succ]; field_simp; ring
theorem residue_iff (m : ℕ) : (m % 243 = 67 ∧ (m + 1) % 128 = 0) ↔ m % 31104 = 20479 := by
  omega
theorem cap_value : 9 * 196609 * 1557607 / (2 * 1024) = 1345779292 := by norm_num
theorem candidate_count (q : ℕ) : 20479 + 31104 * q ≤ 1345779292 ↔ q < 43267 := by omega

#print axioms ok_sound
#print axioms short_cases
#print axioms partial_cases
#print axioms front_ten_targets
end CollatzConjecture.DeepSliceWitnessCore
