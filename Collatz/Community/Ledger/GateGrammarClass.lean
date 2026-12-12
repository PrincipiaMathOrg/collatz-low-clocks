import Collatz.Community.Ledger.Row224HeightThreeMerged

/-!
# Gate grammar: affine form of a parity word and one ternary class per (word, q)

Notation of findings n-644a48b091: T = shortcutStep, X(k) = 89 + 1296 k, t(k) = 17 + 243 k.
For a parity word w (a list of Bools, true = odd step) of length n with o odd steps,
`affine`: if z follows w for n steps then 2^n T^[n] z = 3^o z + A w, where A w depends only on w,
and `A_le`: A w ≤ 2^(n-o) (3^o - 2^o).
`one_class` (Lemma 1): for fixed (w, q), every k for which some v, z satisfy
T^[n] z = X(k) along w and 2^q (z+1) = 3^(q+2) t(v) lies in one residue class mod 3^(o+q+3)
(if there is no such k the statement is vacuous).  The hypotheses q ≥ 77 and v < k are not needed.
-/

namespace CollatzConjecture.GateGrammarClass

open Function


/-- Parity word of z for n shortcut steps (true = odd). -/
def wordOf : ℕ → ℕ → List Bool
  | _, 0 => []
  | z, n + 1 => decide (z % 2 = 1) :: wordOf (shortcutStep z) n

/-- Number of odd steps. -/
def ones : List Bool → ℕ
  | [] => 0
  | true :: w => ones w + 1
  | false :: w => ones w

/-- Number of even steps. -/
def zeros : List Bool → ℕ
  | [] => 0
  | true :: w => zeros w
  | false :: w => zeros w + 1

/-- The additive constant of the word. -/
def A : List Bool → ℕ
  | [] => 0
  | true :: w => 3 ^ ones w + 2 * A w
  | false :: w => 2 * A w

theorem ones_add_zeros (w : List Bool) : ones w + zeros w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ones, zeros] <;> omega

theorem step_odd {z : ℕ} (h : z % 2 = 1) : 2 * shortcutStep z = 3 * z + 1 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff] <;> omega

theorem step_even {z : ℕ} (h : z % 2 = 0) : 2 * shortcutStep z = z := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff] <;> omega

theorem affine (w : List Bool) : ∀ z, wordOf z w.length = w →
    2 ^ w.length * shortcutStep^[w.length] z = 3 ^ ones w * z + A w := by
  induction w with
  | nil => intro z _; simp [A, ones]
  | cons b w ih =>
    intro z hw
    simp only [List.length_cons, wordOf, List.cons.injEq] at hw
    obtain ⟨hb, hw⟩ := hw
    have e := ih (shortcutStep z) hw
    rw [List.length_cons, iterate_succ_apply, pow_succ]
    cases b with
    | true =>
      have hz : z % 2 = 1 := by simpa using hb
      have s := step_odd hz
      simp only [ones, A]
      calc 2 ^ w.length * 2 * shortcutStep^[w.length] (shortcutStep z)
          = 2 * (3 ^ ones w * shortcutStep z + A w) := by rw [← e]; ring
        _ = 3 ^ ones w * (2 * shortcutStep z) + 2 * A w := by ring
        _ = 3 ^ (ones w + 1) * z + (3 ^ ones w + 2 * A w) := by rw [s]; ring
    | false =>
      have hz : z % 2 = 0 := by
        have : ¬ z % 2 = 1 := by simpa using hb
        omega
      have s := step_even hz
      simp only [ones, A]
      calc 2 ^ w.length * 2 * shortcutStep^[w.length] (shortcutStep z)
          = 2 * (3 ^ ones w * shortcutStep z + A w) := by rw [← e]; ring
        _ = 3 ^ ones w * (2 * shortcutStep z) + 2 * A w := by ring
        _ = 3 ^ ones w * z + 2 * A w := by rw [s]

theorem A_add_le (w : List Bool) : A w + 2 ^ zeros w * 2 ^ ones w ≤ 2 ^ zeros w * 3 ^ ones w := by
  induction w with
  | nil => simp [A, zeros, ones]
  | cons b w ih =>
    cases b with
    | true =>
      simp only [A, zeros, ones, pow_succ]
      have hp : 1 ≤ 2 ^ zeros w := Nat.one_le_two_pow
      have hm : 3 ^ ones w ≤ 2 ^ zeros w * 3 ^ ones w := Nat.le_mul_of_pos_left _ hp
      nlinarith
    | false =>
      simp only [A, zeros, ones, pow_succ]
      nlinarith

/-- The bound of the part statement: A w ≤ 2^(n-o) (3^o - 2^o). -/
theorem A_le (w : List Bool) :
    A w ≤ 2 ^ (w.length - ones w) * (3 ^ ones w - 2 ^ ones w) := by
  have hz : w.length - ones w = zeros w := by have := ones_add_zeros w; omega
  rw [hz]
  have h2 : 2 ^ ones w ≤ 3 ^ ones w := Nat.pow_le_pow_left (by norm_num) _
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
  have := A_add_le w
  rw [hd] at this ⊢
  rw [Nat.add_sub_cancel_left]
  nlinarith

/-- Any two gate solutions with the same (w, q) agree mod 3^(o+q+3). -/
theorem same_class (w : List Bool) (q : ℕ) {k₁ v₁ z₁ k₂ v₂ z₂ : ℕ}
    (hw₁ : wordOf z₁ w.length = w) (hx₁ : shortcutStep^[w.length] z₁ = 89 + 1296 * k₁)
    (hg₁ : 2 ^ q * (z₁ + 1) = 3 ^ (q + 2) * (17 + 243 * v₁))
    (hw₂ : wordOf z₂ w.length = w) (hx₂ : shortcutStep^[w.length] z₂ = 89 + 1296 * k₂)
    (hg₂ : 2 ^ q * (z₂ + 1) = 3 ^ (q + 2) * (17 + 243 * v₂)) :
    k₁ % 3 ^ (ones w + q + 3) = k₂ % 3 ^ (ones w + q + 3) := by
  have a₁ := affine w z₁ hw₁
  have a₂ := affine w z₂ hw₂
  rw [hx₁] at a₁
  rw [hx₂] at a₂
  set n := w.length
  set o := ones w
  have e₁ : (2 : ℤ) ^ n * (89 + 1296 * k₁) = 3 ^ o * z₁ + A w := by exact_mod_cast a₁
  have e₂ : (2 : ℤ) ^ n * (89 + 1296 * k₂) = 3 ^ o * z₂ + A w := by exact_mod_cast a₂
  have f₁ : (2 : ℤ) ^ q * (z₁ + 1) = 3 ^ (q + 2) * (17 + 243 * v₁) := by exact_mod_cast hg₁
  have f₂ : (2 : ℤ) ^ q * (z₂ + 1) = 3 ^ (q + 2) * (17 + 243 * v₂) := by exact_mod_cast hg₂
  have key : (81 : ℤ) * (2 ^ (q + n + 4) * ((k₂ : ℤ) - k₁)) =
      81 * (3 ^ (o + q + 3) * ((v₂ : ℤ) - v₁)) := by
    linear_combination (2 : ℤ) ^ q * (e₂ - e₁) + (3 : ℤ) ^ o * (f₂ - f₁)
  have key' : (2 : ℤ) ^ (q + n + 4) * ((k₂ : ℤ) - k₁) = 3 ^ (o + q + 3) * ((v₂ : ℤ) - v₁) :=
    mul_left_cancel₀ (by norm_num) key
  have hd : ((3 ^ (o + q + 3) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (q + n + 4) * ((k₂ : ℤ) - k₁) := by
    push_cast
    exact ⟨_, key'⟩
  have cop : IsCoprime ((3 ^ (o + q + 3) : ℕ) : ℤ) ((2 : ℤ) ^ (q + n + 4)) := by
    push_cast
    exact IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
  have dk := cop.dvd_of_dvd_mul_left hd
  first
    | exact Nat.modEq_iff_dvd.mpr dk
    | exact Nat.modEq_iff_dvd.mpr (by exact_mod_cast dk)

/-- Lemma 1 of n-644a48b091: one residue class mod 3^(o+q+3) per (w, q). -/
theorem one_class (w : List Bool) (q : ℕ) :
    ∃ r < 3 ^ (ones w + q + 3), ∀ k v z, wordOf z w.length = w →
      shortcutStep^[w.length] z = 89 + 1296 * k →
      2 ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v) →
      k % 3 ^ (ones w + q + 3) = r := by
  have pos : 0 < 3 ^ (ones w + q + 3) := by positivity
  by_cases ex : ∃ k v z, wordOf z w.length = w ∧ shortcutStep^[w.length] z = 89 + 1296 * k ∧
      2 ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v)
  · obtain ⟨k₀, v₀, z₀, hw₀, hx₀, hg₀⟩ := ex
    refine ⟨k₀ % 3 ^ (ones w + q + 3), Nat.mod_lt _ pos, ?_⟩
    intro k v z hw hx hg
    exact same_class w q hw hx hg hw₀ hx₀ hg₀
  · refine ⟨0, pos, ?_⟩
    intro k v z hw hx hg
    exact absurd ⟨k, v, z, hw, hx, hg⟩ ex

#print axioms affine
#print axioms A_le
#print axioms same_class
#print axioms one_class

end CollatzConjecture.GateGrammarClass
