import Mathlib
import Collatz.Community.Ledger.BothArmCore
import Collatz.Community.Ledger.SparseParityWords
import Collatz.Community.Ledger.SparseBlockKraftCount

/-!
# Both-arm slope-matching application: eta bound and orbit parity

Comparable-helper leg of the both-arm counting bound.  The `B`-orbit
parity pattern for `p ≤ 81` is fixed on the block
(`27B + 2 ≡ 0 [MOD 2^144]`), giving `o_p ≤ 40`, `evens_p ≤ 41`.
The eta bound and slope-matching conclusions are in the second half.
-/

open CollatzConjecture.SparseBallot (shortcutWord shortcutWord_length
  shortcutWord_count)

namespace CollatzConjecture.BothArmSlopeApplication

/-- The first `p` shortcut parities depend only on `x mod 2^p`. -/
theorem shortcutWord_eq_of_modEq {p x y : ℕ}
    (h : x ≡ y [MOD 2 ^ p]) : shortcutWord p x = shortcutWord p y := by
  induction p generalizing x y with
  | zero => rfl
  | succ p ih =>
    have h2 : x % 2 = y % 2 :=
      Nat.ModEq.of_dvd (pow_dvd_pow 2 (Nat.le_add_left 1 p)) h
    have hdvd : ((2 ^ (p + 1) : ℕ) : ℤ) ∣ (y : ℤ) - x :=
      Nat.ModEq.dvd h
    have hstep : shortcutStep x ≡ shortcutStep y [MOD 2 ^ p] := by
      rw [Nat.modEq_iff_dvd]
      by_cases hx : Even x
      · have hy : Even y := by
          rw [Nat.even_iff] at hx ⊢
          omega
        have ⟨a, ha⟩ := hx
        have ⟨b, hb⟩ := hy
        have h1 : shortcutStep x = a := by
          unfold shortcutStep
          rw [if_pos hx, ha]
          omega
        have h2' : shortcutStep y = b := by
          unfold shortcutStep
          rw [if_pos hy, hb]
          omega
        rw [h1, h2']
        have hba : ((2 ^ p : ℕ) : ℤ) ∣ (b : ℤ) - a := by
          apply Int.dvd_of_mul_dvd_mul_left (a := (2 : ℤ)) (by norm_num)
          have heq : (2 : ℤ) * ((2 ^ p : ℕ) : ℤ) = ((2 ^ (p + 1) : ℕ) : ℤ) := by
            rw [pow_succ]; push_cast; ring
          rw [heq]
          have hdiff : (2 : ℤ) * ((b : ℤ) - a) = (y : ℤ) - x := by
            rw [ha, hb]; push_cast; ring
          rw [hdiff]
          exact hdvd
        exact hba
      · have hy : ¬ Even y := by
          rw [Nat.even_iff] at hx ⊢
          omega
        obtain ⟨a, ha⟩ : ∃ a, x = 2 * a + 1 :=
          ⟨x / 2, by rw [Nat.even_iff] at hx; omega⟩
        obtain ⟨b, hb⟩ : ∃ b, y = 2 * b + 1 :=
          ⟨y / 2, by rw [Nat.even_iff] at hy; omega⟩
        have h1 : shortcutStep x = 3 * a + 2 := by
          simp only [shortcutStep, if_neg hx]
          omega
        have h2' : shortcutStep y = 3 * b + 2 := by
          simp only [shortcutStep, if_neg hy]
          omega
        rw [h1, h2']
        have hba : ((2 ^ p : ℕ) : ℤ) ∣ (b : ℤ) - a := by
          apply Int.dvd_of_mul_dvd_mul_left (a := (2 : ℤ)) (by norm_num)
          have heq : (2 : ℤ) * ((2 ^ p : ℕ) : ℤ) = ((2 ^ (p + 1) : ℕ) : ℤ) := by
            rw [pow_succ]; push_cast; ring
          rw [heq]
          have hdiff : (2 : ℤ) * ((b : ℤ) - a) = (y : ℤ) - x := by
            rw [ha, hb]; push_cast; ring
          rw [hdiff]
          exact hdvd
        have hdiff : ((3 * b + 2 : ℕ) : ℤ) - ((3 * a + 2 : ℕ) : ℤ)
            = 3 * ((b : ℤ) - a) := by push_cast; ring
        rw [hdiff]
        exact Dvd.dvd.mul_left hba 3
    have hwordx : shortcutWord (p + 1) x
        = decide (¬ Even x) :: shortcutWord p (shortcutStep x) := rfl
    have hwordy : shortcutWord (p + 1) y
        = decide (¬ Even y) :: shortcutWord p (shortcutStep y) := rfl
    rw [hwordx, hwordy, ih hstep]
    congr 1
    by_cases hx : Even x
    · have hy : Even y := by
        rw [Nat.even_iff] at hx ⊢
        omega
      simp [hx, hy]
    · have hy : ¬ Even y := by
        rw [Nat.even_iff] at hx ⊢
        omega
      simp [hx, hy]

/-- Block residue: `27B + 2 ≡ 0 [MOD 2^144]` pins `B mod 2^144`. -/
def blockResidue : ℕ := 1651907051743009121595238390566545296739290

theorem blockResidue_spec : (27 * blockResidue + 2) % 2 ^ 144 = 0 := by
  decide +kernel

/-- Finite orbit parity check on the block residue. -/
def orbitCheck : Bool :=
  (List.range 82).all fun p =>
    let o := (shortcutWord p blockResidue).count true
    decide (o ≤ 40 ∧ p - o ≤ 41)

theorem orbitCheck_eq_true : orbitCheck = true := by decide +kernel

/-- `o_p ≤ 40` and `evens_p ≤ 41` for `p ≤ 81` on the block. -/
theorem orbit_parity_bounds {B p : ℕ}
    (hB : B % 2 ^ 144 = blockResidue) (hp : p ≤ 81) :
    shortcutOddCount p B ≤ 40 ∧ p - shortcutOddCount p B ≤ 41 := by
  have hmod : B ≡ blockResidue [MOD 2 ^ p] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : p ≤ 144)) (by
      rw [Nat.ModEq, hB, Nat.mod_eq_of_lt (by
        unfold blockResidue
        norm_num)])
  have hword : shortcutWord p B = shortcutWord p blockResidue :=
    shortcutWord_eq_of_modEq hmod
  have hcount : shortcutOddCount p B
      = (shortcutWord p blockResidue).count true := by
    rw [← shortcutWord_count, hword]
  rw [hcount]
  have hcheck := orbitCheck_eq_true
  unfold orbitCheck at hcheck
  rw [List.all_eq_true] at hcheck
  have h := hcheck p (List.mem_range.mpr (by omega))
  simpa using h

/-- Eta scale `S = 3^(M+4) / 2^(5M+62)`. -/
def etaS (M : ℕ) : ℚ := (3 : ℚ) ^ (M + 4) / 2 ^ (5 * M + 62)

theorem etaS_pos (M : ℕ) : 0 < etaS M := by
  unfold etaS; positivity

theorem etaS_le (M : ℕ) (hM : 10 ≤ M) : etaS M ≤ 1 / 20 := by
  unfold etaS
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ (5 * M + 62))]
  have h1 : (3 : ℚ) ^ (M + 4) ≤ 2 ^ (2 * (M + 4)) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
  have h2 : (2 : ℚ) ^ (2 * (M + 4)) * 20 ≤ 2 ^ (5 * M + 62) := by
    have hexp : 5 * M + 62 = 2 * (M + 4) + (3 * M + 54) := by ring
    rw [hexp, pow_add]
    have h20 : (20 : ℚ) ≤ 2 ^ (3 * M + 54) := by
      calc (20 : ℚ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (3 * M + 54) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [pow_pos (show (0 : ℚ) < 2 by norm_num) (2 * (M + 4)), h20]
  nlinarith [h1, h2]

/-- `5 * S ≤ 2^(-(2M+67))` for `M ≥ 10`. -/
theorem five_etaS_le (M : ℕ) (hM : 10 ≤ M) :
    5 * etaS M ≤ 1 / (2 : ℚ) ^ (2 * M + 67) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = 10 + k := ⟨M - 10, by omega⟩
  unfold etaS
  have hbase : (5 : ℚ) * 3 ^ 14 ≤ 2 ^ 25 := by norm_num
  have hstep : (3 : ℚ) ^ k ≤ 8 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ (5 * (10 + k) + 62))]
  rw [one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ (2 * (10 + k) + 67))]
  have e1 : 5 * (10 + k) + 62 = 112 + 5 * k := by ring
  have e2 : 2 * (10 + k) + 67 = 87 + 2 * k := by ring
  have e3 : 10 + k + 4 = 14 + k := by ring
  rw [e1, e2, e3, pow_add, pow_add, pow_add]
  have h2k : (2 : ℚ) ^ (5 * k) = 32 ^ k := by rw [pow_mul]; norm_num
  have h2k' : (2 : ℚ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  rw [h2k, h2k']
  have hprod : (5 : ℚ) * 3 ^ 14 * 3 ^ k ≤ 2 ^ 25 * 8 ^ k :=
    mul_le_mul hbase hstep (by positivity) (by positivity)
  have h84 : (8 : ℚ) ^ k * 4 ^ k = 32 ^ k := by
    rw [← mul_pow]
    norm_num
  have h112 : (2 : ℚ) ^ 112 = 2 ^ 87 * 2 ^ 25 := by rw [← pow_add]
  nlinarith [hprod, h84, h112,
    pow_pos (show (0 : ℚ) < 4 by norm_num) k,
    pow_pos (show (0 : ℚ) < 2 by norm_num) 87]

/-- `3^(M+44) < 2^(2M+66)` for `M ≥ 10`. -/
theorem pow_three_lt_pow_two (M : ℕ) (hM : 10 ≤ M) :
    (3 : ℚ) ^ (M + 44) < 2 ^ (2 * M + 66) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = 10 + k := ⟨M - 10, by omega⟩
  have hbase : (3 : ℚ) ^ 54 < 2 ^ 86 := by norm_num
  have hstep : (3 : ℚ) ^ k ≤ 4 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have e1 : 10 + k + 44 = 54 + k := by ring
  have e2 : 2 * (10 + k) + 66 = 86 + 2 * k := by ring
  rw [e1, e2, pow_add, pow_add]
  have h2k : (2 : ℚ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  rw [h2k]
  nlinarith [hbase, hstep, pow_pos (show (0 : ℚ) < 3 by norm_num) k,
    pow_pos (show (0 : ℚ) < 4 by norm_num) k]

/-- Epsilon lemma: word equation + offset bound gives
`eps < r / (1 - r)` with `r = (3/2)^o / X`, provided `r < 1`. -/
theorem eps_lt {m o X y a : ℕ} (hX : 0 < X) (hy : 0 < y)
    (heq : 2 ^ m * X = 3 ^ o * y + a)
    (ha : 2 ^ o * a < 2 ^ m * 3 ^ o)
    (hr : (3 / 2 : ℚ) ^ o < X) :
    (a : ℚ) / (3 ^ o * y)
      < ((3 / 2 : ℚ) ^ o / X) / (1 - (3 / 2 : ℚ) ^ o / X) := by
  have heqQ : (2 : ℚ) ^ m * X = 3 ^ o * y + a := by exact_mod_cast heq
  have haQ : (2 : ℚ) ^ o * a < 2 ^ m * 3 ^ o := by exact_mod_cast ha
  have hXQ : (0 : ℚ) < X := by exact_mod_cast hX
  have hyQ : (0 : ℚ) < y := by exact_mod_cast hy
  have h3o : (0 : ℚ) < 3 ^ o := by positivity
  have h2m : (0 : ℚ) < 2 ^ m := by positivity
  have h2o : (0 : ℚ) < 2 ^ o := by positivity
  -- `a < 2^m (3/2)^o`
  have ha' : (a : ℚ) < 2 ^ m * (3 / 2) ^ o := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ h2o]
    nlinarith [haQ]
  -- `3^o y = 2^m X - a > 2^m (X - (3/2)^o)`
  have hy' : (2 : ℚ) ^ m * (X - (3 / 2) ^ o) < 3 ^ o * y := by
    nlinarith [heqQ, ha']
  have hrhs : ((3 / 2 : ℚ) ^ o / X) / (1 - (3 / 2 : ℚ) ^ o / X)
      = (3 / 2) ^ o / (X - (3 / 2) ^ o) := by
    field_simp
  rw [hrhs]
  rw [div_lt_div_iff₀ (by positivity) (by linarith [hr])]
  nlinarith [ha', hy', h2m, h3o, hyQ,
    mul_pos h2m (show (0 : ℚ) < X - (3 / 2) ^ o by linarith [hr])]

/-- Product of four factors each within `S` of `1` is within `5S`. -/
theorem prod_four_close {f1 f2 f3 f4 S : ℚ} (hS : S ≤ 1 / 20)
    (hS0 : 0 ≤ S)
    (h1 : |f1 - 1| ≤ S) (h2 : |f2 - 1| ≤ S)
    (h3 : |f3 - 1| ≤ S) (h4 : |f4 - 1| ≤ S) :
    |f1 * f2 * f3 * f4 - 1| ≤ 5 * S := by
  have hb : ∀ f : ℚ, |f - 1| ≤ S → 1 - S ≤ f ∧ f ≤ 1 + S := by
    intro f hf
    have := abs_le.mp hf
    constructor <;> linarith [this.1, this.2]
  obtain ⟨h1l, h1u⟩ := hb f1 h1
  obtain ⟨h2l, h2u⟩ := hb f2 h2
  obtain ⟨h3l, h3u⟩ := hb f3 h3
  obtain ⟨h4l, h4u⟩ := hb f4 h4
  have hnn : ∀ f : ℚ, 1 - S ≤ f → 0 ≤ f := by
    intro f hf; linarith
  have hupper : f1 * f2 * f3 * f4 ≤ (1 + S) ^ 4 := by
    have step1 : f1 * f2 ≤ (1 + S) ^ 2 := by
      have := mul_le_mul h1u h2u (hnn f2 h2l) (by linarith)
      nlinarith [this]
    have step2 : f3 * f4 ≤ (1 + S) ^ 2 := by
      have := mul_le_mul h3u h4u (hnn f4 h4l) (by linarith)
      nlinarith [this]
    have hnn1 : 0 ≤ f1 * f2 := mul_nonneg (hnn f1 h1l) (hnn f2 h2l)
    have hnn2 : 0 ≤ (1 + S) ^ 2 := by positivity
    have := mul_le_mul step1 step2 (mul_nonneg (hnn f3 h3l) (hnn f4 h4l)) hnn2
    have heq : f1 * f2 * f3 * f4 = (f1 * f2) * (f3 * f4) := by ring
    rw [heq]
    nlinarith [this]
  have hlower : (1 - S) ^ 4 ≤ f1 * f2 * f3 * f4 := by
    have step1 : (1 - S) ^ 2 ≤ f1 * f2 := by
      have := mul_le_mul h1l h2l (by linarith : (0 : ℚ) ≤ 1 - S) (hnn f1 h1l)
      nlinarith [this]
    have step2 : (1 - S) ^ 2 ≤ f3 * f4 := by
      have := mul_le_mul h3l h4l (by linarith : (0 : ℚ) ≤ 1 - S) (hnn f3 h3l)
      nlinarith [this]
    have hnn1 : (0 : ℚ) ≤ (1 - S) ^ 2 := by positivity
    have := mul_le_mul step1 step2 hnn1
      (mul_nonneg (hnn f1 h1l) (hnn f2 h2l))
    have heq : f1 * f2 * f3 * f4 = (f1 * f2) * (f3 * f4) := by ring
    rw [heq]
    nlinarith [this]
  rw [abs_le]
  constructor <;> nlinarith [hupper, hlower, hS, hS0, sq_nonneg S,
    mul_nonneg hS0 hS0]


theorem etaS_eq (M : ℕ) :
    etaS M = (3 / 2 : ℚ) ^ (M + 4) / 2 ^ (4 * M + 58) := by
  unfold etaS
  rw [div_pow]
  have e : 5 * M + 62 = (M + 4) + (4 * M + 58) := by ring
  rw [e, pow_add]
  field_simp
  ring

/-- Slope matching from closeness: `|2^A/3^E' - 1| ≤ 5S`, `|E'| ≤ M+44`. -/
theorem matching_of_close {M : ℕ} {A E' : ℤ} (hM : 10 ≤ M)
    (hE : |E'| ≤ (M : ℤ) + 44)
    (hclose : |(2 : ℚ) ^ A / (3 : ℚ) ^ E' - 1| ≤ 5 * etaS M) :
    E' = 0 ∧ A = 0 := by
  apply CollatzConjecture.BothArmSlopeMatching.slope_matching
  have h1 : 5 * etaS M ≤ 1 / (2 : ℚ) ^ (2 * M + 67) :=
    five_etaS_le M hM
  have h2 : 1 / (2 : ℚ) ^ (2 * M + 67)
      < (1 / 2) * (3 : ℚ) ^ (-((M : ℤ) + 44)) := by
    have hpow := pow_three_lt_pow_two M hM
    have e2 : ((M : ℤ) + 44) = ((M + 44 : ℕ) : ℤ) := by push_cast; ring
    rw [zpow_neg, e2, zpow_natCast]
    have hrhs : (1 / 2 : ℚ) * ((3 : ℚ) ^ (M + 44))⁻¹
        = 1 / (2 * 3 ^ (M + 44)) := by
      field_simp
    rw [hrhs]
    apply one_div_lt_one_div_of_lt (by positivity)
    calc 2 * (3 : ℚ) ^ (M + 44) < 2 * 2 ^ (2 * M + 66) := by
          linarith [hpow]
      _ = 2 ^ (2 * M + 67) := by
          conv_rhs => rw [show 2 * M + 67 = (2 * M + 66) + 1 by ring,
            pow_succ']
  have h3 : (3 : ℚ) ^ (-((M : ℤ) + 44)) ≤ (3 : ℚ) ^ (-|E'|) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  linarith [hclose, h1, h2, h3]


/-- Slope equation from a word equation. -/
theorem slope_eq {m o : ℕ} {X y a : ℚ} (hX : 0 < X) (hy : 0 < y)
    (heq : (2 : ℚ) ^ m * X = 3 ^ o * y + a) :
    (2 : ℚ) ^ m / 3 ^ o = (y / X) * (1 + a / (3 ^ o * y)) := by
  field_simp
  linear_combination heq

/-- `Bp` factorisation from its word equation. -/
theorem bp_eq {p op : ℕ} {Bp B ap : ℚ} (hB : 0 < B)
    (heq : (2 : ℚ) ^ p * Bp = 3 ^ op * B + ap) :
    Bp = (3 ^ op / 2 ^ p) * B * (1 + ap / (3 ^ op * B)) := by
  field_simp
  linear_combination heq

end CollatzConjecture.BothArmSlopeApplication
