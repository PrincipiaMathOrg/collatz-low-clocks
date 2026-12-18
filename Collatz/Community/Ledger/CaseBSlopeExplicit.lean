import Collatz.Community.Ledger.CaseBAssignedGen
import Collatz.Community.Ledger.CaseBTrajectory
import Mathlib.Tactic

/-!
# Case B slope lemmas with explicit hypotheses

Supplies the premise `hP` of `CaseBAssignedGen.exists_assigned_gen` at the
Case B classes `i = 0, 1, 3 + r` (design n-476bbe0e84 §1).  Profitability is
`K * y < B`.  The additive offset is controlled by the exact bound
`2^c * offset w + 2^|w| * 2^c ≤ 2^|w| * 3^c` (`c = w.count true`), which
replaces the false `d_w ≤ o/2`.  The remaining side condition (roughly
`(3/2)^o * K ≤ B`) is an explicit hypothesis, to be supplied by the Case B
budget `o ≤ N + 4 + o_X(i)` and `B ≥ 2^(4N+100)`.
-/

namespace CollatzConjecture.CaseBSlopeExplicit

open Function
open SparseBallot (shortcutWord shortcutWord_length shortcutWord_count)
open CollatzConjecture.CaseBAssignedGen (offset offset_eq)

/-- Exact offset bound: `offset w ≤ 2^(|w| - c) * (3^c - 2^c)`, cleared of
division and subtraction. -/
theorem offset_bound : ∀ w : List Bool,
    2 ^ w.count true * offset w + 2 ^ w.length * 2 ^ w.count true
      ≤ 2 ^ w.length * 3 ^ w.count true
  | [] => by simp [offset]
  | false :: w => by
      have ih := offset_bound w
      have hc : (false :: w).count true = w.count true := by simp
      have hl : (false :: w).length = w.length + 1 := rfl
      have ho : offset (false :: w) = 2 * offset w := rfl
      rw [hc, hl, ho, pow_succ]
      nlinarith [ih]
  | true :: w => by
      have ih := offset_bound w
      have hc : (true :: w).count true = w.count true + 1 := by simp
      have hl : (true :: w).length = w.length + 1 := rfl
      have ho : offset (true :: w) = 3 ^ (w.count true) + 2 * offset w := rfl
      have hle : w.count true ≤ w.length := List.count_le_length
      have hpow : 2 ^ w.count true ≤ 2 ^ w.length :=
        Nat.pow_le_pow_right (by norm_num) hle
      have hpow3 := Nat.mul_le_mul_right (3 ^ w.count true) hpow
      rw [hc, hl, ho, pow_succ, pow_succ, pow_succ]
      nlinarith [ih, hpow3]

/-- Path bound: for `T^m y = X` with `o` odd steps,
`2^o * 2^m * X + 2^m * 2^o ≤ 2^o * 3^o * y + 2^m * 3^o`. -/
theorem path_bound (m y : ℕ) :
    2 ^ shortcutOddCount m y * (2 ^ m * shortcutStep^[m] y)
        + 2 ^ m * 2 ^ shortcutOddCount m y
      ≤ 2 ^ shortcutOddCount m y * 3 ^ shortcutOddCount m y * y
        + 2 ^ m * 3 ^ shortcutOddCount m y := by
  have h1 := offset_eq m y
  have h2 := offset_bound (shortcutWord m y)
  rw [shortcutWord_length, shortcutWord_count] at h2
  rw [h1]
  generalize offset (shortcutWord m y) = f at *
  generalize 2 ^ shortcutOddCount m y = b at *
  generalize 3 ^ shortcutOddCount m y = c at *
  generalize 2 ^ m = a at *
  nlinarith [h2]

/-- Generic slope lemma.  If `T^m y = X`, `K * y < B` (profitability) and
`A * 2^o * (B - 1) + D * 3^o * K ≤ D * K * 2^o * X`, then
`A * 2^m ≤ D * 3^o`. -/
theorem slope_of_path {m y X B K A D : ℕ}
    (hpath : shortcutStep^[m] y = X) (hK : 0 < K) (hD : 0 < D)
    (hy : K * y < B)
    (hh : A * 2 ^ shortcutOddCount m y * (B - 1)
        + D * 3 ^ shortcutOddCount m y * K
      ≤ D * K * 2 ^ shortcutOddCount m y * X) :
    A * 2 ^ m ≤ D * 3 ^ shortcutOddCount m y := by
  have P := path_bound m y
  rw [hpath] at P
  have apos : 0 < 2 ^ m := by positivity
  have bpos : 0 < 2 ^ shortcutOddCount m y := by positivity
  have hyE : K * y ≤ B - 1 := Nat.le_sub_one_of_lt hy
  by_contra hlt
  push Not at hlt
  generalize 2 ^ m = a at *
  generalize 2 ^ shortcutOddCount m y = b at *
  generalize 3 ^ shortcutOddCount m y = c at *
  generalize B - 1 = E at *
  have e1 := Nat.mul_le_mul_left (D * K) P
  have e2 := Nat.mul_le_mul_left (D * b * c) hyE
  have e3 := Nat.mul_le_mul_left a hh
  have e4 := Nat.mul_le_mul_right (b * E) hlt.le
  have e5 : 0 < D * K * (a * b) := by positivity
  nlinarith [e1, e2, e3, e4, e5]

/-- Class `i = 0` (`X₀ = 9B - 1`): `(9K - 1) * 2^m ≤ 3^o`. -/
theorem slope_zero {m y B K : ℕ}
    (hpath : shortcutStep^[m] y = 9 * B - 1) (hK : 0 < K) (hy : K * y < B)
    (hh : 3 ^ shortcutOddCount m y * K
      ≤ 2 ^ shortcutOddCount m y * (B + 8 * K - 1)) :
    (9 * K - 1) * 2 ^ m ≤ 3 ^ shortcutOddCount m y := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  have key : (9 * K - 1) * 2 ^ shortcutOddCount m y * (B - 1)
        + 1 * 3 ^ shortcutOddCount m y * K
      ≤ 1 * K * 2 ^ shortcutOddCount m y * (9 * B - 1) := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have e1 : 9 * (K' + 1) - 1 = 9 * K' + 8 := by omega
    have e2 : 9 * (B' + 1) - 1 = 9 * B' + 8 := by omega
    have e3 : B' + 1 + 8 * (K' + 1) - 1 = B' + 8 * K' + 8 := by omega
    have e4 : B' + 1 - 1 = B' := by omega
    rw [e1, e2, e4]
    rw [e3] at hh
    generalize 2 ^ shortcutOddCount m y = b at *
    generalize 3 ^ shortcutOddCount m y = c at *
    nlinarith [hh]
  simpa using slope_of_path hpath hK one_pos hy key

/-- Class `i = 1` (`2 * (X₁ + 1) = 27 * B`): `(27K - 1) * 2^m ≤ 2 * 3^o`. -/
theorem slope_one {m y X B K : ℕ}
    (hpath : shortcutStep^[m] y = X) (hX : 2 * (X + 1) = 27 * B)
    (hK : 0 < K) (hy : K * y < B)
    (hh : 2 * 3 ^ shortcutOddCount m y * K
      ≤ 2 ^ shortcutOddCount m y * (B + 25 * K - 1)) :
    (27 * K - 1) * 2 ^ m ≤ 2 * 3 ^ shortcutOddCount m y := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  have key : (27 * K - 1) * 2 ^ shortcutOddCount m y * (B - 1)
        + 2 * 3 ^ shortcutOddCount m y * K
      ≤ 2 * K * 2 ^ shortcutOddCount m y * X := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have e1 : 27 * (K' + 1) - 1 = 27 * K' + 26 := by omega
    have e3 : B' + 1 + 25 * (K' + 1) - 1 = B' + 25 * K' + 25 := by omega
    have e4 : B' + 1 - 1 = B' := by omega
    have hX' : 2 * X = 27 * B' + 25 := by omega
    rw [e1, e4]
    rw [e3] at hh
    generalize 2 ^ shortcutOddCount m y = b at *
    generalize 3 ^ shortcutOddCount m y = c at *
    have hXb : (K' + 1) * b * (2 * X) = (K' + 1) * b * (27 * B' + 25) := by
      rw [hX']
    nlinarith [hh, hXb]
  exact slope_of_path hpath hK (by norm_num) hy key

/-- Class `i = 3 + r` (`81 * 3^r * B ≤ 8 * 2^r * (X + 1)`):
`(81K - 1) * 3^r * 2^m ≤ 8 * 2^r * 3^o`. -/
theorem slope_run {m y X B K r : ℕ}
    (hpath : shortcutStep^[m] y = X)
    (hX : 81 * 3 ^ r * B ≤ 8 * 2 ^ r * (X + 1))
    (hK : 0 < K) (hy : K * y < B)
    (hh : 8 * 2 ^ r * 3 ^ shortcutOddCount m y * K
        + 8 * 2 ^ r * 2 ^ shortcutOddCount m y * K
      ≤ 2 ^ shortcutOddCount m y * 3 ^ r * (B + 81 * K - 1)) :
    (81 * K - 1) * 3 ^ r * 2 ^ m ≤ 8 * 2 ^ r * 3 ^ shortcutOddCount m y := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hy
  have hD : 0 < 8 * 2 ^ r := by positivity
  have key : (81 * K - 1) * 3 ^ r * 2 ^ shortcutOddCount m y * (B - 1)
        + 8 * 2 ^ r * 3 ^ shortcutOddCount m y * K
      ≤ 8 * 2 ^ r * K * 2 ^ shortcutOddCount m y * X := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have e1 : 81 * (K' + 1) - 1 = 81 * K' + 80 := by omega
    have e3 : B' + 1 + 81 * (K' + 1) - 1 = B' + 81 * K' + 81 := by omega
    have e4 : B' + 1 - 1 = B' := by omega
    rw [e1, e4]
    rw [e3] at hh
    generalize 2 ^ shortcutOddCount m y = b at *
    generalize 3 ^ shortcutOddCount m y = c at *
    generalize 2 ^ r = p at *
    generalize 3 ^ r = q at *
    have hXb := Nat.mul_le_mul_left ((K' + 1) * b) hX
    nlinarith [hh, hXb]
  exact slope_of_path hpath hK hD hy key

/-! ## Links to the Case B trajectory (`B = 10 + 144 k`) -/

/-- `X₁ = 134 + 1944 k` satisfies the class-1 relation `2 (X₁ + 1) = 27 B`. -/
theorem X_one_rel (k : ℕ) : 2 * ((134 + 1944 * k) + 1) = 27 * (10 + 144 * k) := by
  ring

/-- `X_{3+r}` satisfies the class-`3+r` relation
`81 * 3^r * B ≤ 8 * 2^r * (X_{3+r} + 1)` (in fact with slack `6 * 3^r`). -/
theorem X_run_rel {k L w r : ℕ} (hw : 0 < w)
    (ht : 17 + 243 * k = 2 ^ L * w) (hr : r ≤ L + 1) :
    81 * 3 ^ r * (10 + 144 * k)
      ≤ 8 * 2 ^ r * (shortcutStep^[3 + r] (9 * (10 + 144 * k) - 1) + 1) := by
  rw [CaseBTrajectory.step_three_add_add_one hw ht hr]
  have h2 : 2 ^ r * 2 ^ (L + 1 - r) = 2 * 2 ^ L := by
    rw [← pow_add, show r + (L + 1 - r) = L + 1 by omega, pow_succ]
    ring
  have hlin : 81 * (10 + 144 * k) ≤ 48 * (17 + 243 * k) := by omega
  have hq : 0 < 3 ^ r := by positivity
  calc 81 * 3 ^ r * (10 + 144 * k)
      = 3 ^ r * (81 * (10 + 144 * k)) := by ring
    _ ≤ 3 ^ r * (48 * (17 + 243 * k)) := Nat.mul_le_mul_left _ hlin
    _ = 24 * 3 ^ r * (2 * 2 ^ L) * w := by rw [ht]; ring
    _ = 24 * 3 ^ r * (2 ^ r * 2 ^ (L + 1 - r)) * w := by rw [h2]
    _ = 8 * 2 ^ r * (3 ^ (r + 1) * 2 ^ (L + 1 - r) * w) := by ring

end CollatzConjecture.CaseBSlopeExplicit
