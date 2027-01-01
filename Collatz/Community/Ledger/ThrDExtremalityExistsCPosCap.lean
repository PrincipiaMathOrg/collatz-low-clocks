import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityExistsCPos3Case

/-! [lean-c] Stage 99 for lean-18a4a177c455: stage94 3-case conclusion packaged with a uniform numeric cap on the scaled threshold term, independent of A0/eps/z3/corr: case2 term<=A0/(1-eps)<=86/495, case3 term<251/1152 (z3>2), case4 term<73/288 (z3>9/4); hence term<=73/288 in all cases (exact arithmetic). Remaining: hsr/hrk/hrle, hD, 3-case hcase identification. Extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDExtremalityExistsCPosCap

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityExistsCPos
open CollatzConjecture.ThrDExtremalityExistsCPos3Case

theorem cdea_le_max_sandwich_exists_c_pos_cap (s delta r k : ℕ)
    {A0 eps corr z3 : ℝ} {D : ℕ}
    (hsr : s < r) (hrk : r ≤ k) (hrle : r ≤ 2 * s + delta)
    (hD : 3 ≤ D)
    (hcase :
      ((2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3)
      ∨ (8 / 3 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3 ∧ 3 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 4 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧ ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 8 / 3 ∧ 9 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) / 8 ≤ z3
        ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96))  :
    (∃ c : ℝ, 0 < c ∧ (80 / 247) / 2 ^ D ≤ c ∧     betaA (r - s) (betaE s (betaD (k - s) c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD (k - s) c (betaC (s + delta) c (betaA (r - s) 0))))
          (max (betaC (s + delta) c (betaA (r - s) (betaE s (betaD (k - s) c 0))))
            (betaE r (betaD (k - r) c
              (betaC (delta + r) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) ((2 * (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2) ^ (r - s))
            - 4 * (1 - (1 / 2) ^ (r - s)))
          / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 - (1 / 2) ^ (r - s))
            - (3 / 2) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2) ^ (r - s)))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) + 1 / 2) / (2 * (((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) - 9 / 4))
            ((5 / 2) / ((((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) * 2 ^ (D + 2)) - 9 / 4)) ≤ c)
      ∧ (2 ^ D * ((2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta))
          + 2 * (3 / 2) ^ s - 4)
        / (2 * ((3 / 2) ^ s * (3 / 2) ^ (k - s))
          - (3 / 2) ^ s * (3 / 2) ^ (k - s) * (1 / 2) ^ (s + delta) - (3 / 2) ^ s))) ≤ 73 / 288 := by
  refine ⟨cdea_le_max_sandwich_exists_c_pos_3case s delta r k hsr hrk hrle hD hcase, ?_⟩
  rcases hcase with ⟨hT, hA0, hA0le, heps, hr2, hr3⟩ | ⟨hr83, hr3, hz3, hT, hcorr⟩
    | ⟨hr2, hr83, hz3, hT, hcorr⟩
  · have h1 : (0 : ℝ) < 1 - eps := by linarith
    have h2 : A0 / (1 - eps) ≤ 86 / 495 := by
      rw [div_le_iff₀ h1]
      nlinarith [hA0le, heps]
    linarith [hT, h2]
  · have hz : (2 : ℝ) < z3 := by linarith [hr83, hz3]
    have h3 : (11 : ℝ) / (64 * z3) ≤ 11 / 128 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hz])
    linarith [hT, hcorr, h3]
  · have hz : (9 / 4 : ℝ) < z3 := by linarith [hr2, hz3]
    have h3 : (11 : ℝ) / (64 * z3) ≤ 11 / 144 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hz])
    linarith [hT, hcorr, h3]
end CollatzConjecture.ThrDExtremalityExistsCPosCap
