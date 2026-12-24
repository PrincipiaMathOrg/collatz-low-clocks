import Mathlib
import Collatz.Community.Ledger.TopMergeAbstract
import Collatz.Community.Ledger.TopMergeRemainder

/-!
[lean-h] lean-88572bf5ade5: LTE/tower + 42-class instantiation stage.
Tower existence for bd = oddpart(3^d - 1), the even-d lower bound
8 ∣ 3^d - 1 (so s ≥ 3 once combined with odd-cofactor uniqueness),
a congruence-transfer divisibility lemma for caller-side instantiation
at a sufficiently large modulus, and the 11 distinct
(s,k,A,B,denX,denY) patterns of the exact-verified 42-row table
(audit/lean-h-d614-verify.py ALL PASS) with denX = ratio * denY.
CAUTION recorded: bd residue mod 2^(14-s) alone does NOT imply
denX ∣ A*bd+B; exact bd / higher congruence is required, hence the
transfer lemma takes the modulus divisibility as an explicit hypothesis.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeTower

/-- Every nonzero natural is a power of two times an odd number. -/
theorem exists_two_pow_mul_odd : ∀ n : ℕ, n ≠ 0 →
    ∃ s bd : ℕ, Odd bd ∧ n = 2 ^ s * bd := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, hm⟩ := he
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hm
        exact hn hm
      have hmlt : m < n := by omega
      obtain ⟨s, bd, hodd, heq⟩ := ih m hmlt hm0
      exact ⟨s + 1, bd, hodd, by rw [hm, heq, pow_succ]; ring⟩
    · exact ⟨0, n, ho, by simp⟩

/-- Tower decomposition: for d ≥ 1 there are s ≥ 1 and odd bd with
3^d = 2^s * bd + 1, i.e. bd = oddpart(3^d - 1), s = v2(3^d - 1). -/
theorem tower_exists {d : ℕ} (hd : 1 ≤ d) :
    ∃ s bd : ℕ, Odd bd ∧ 1 ≤ s ∧ 3 ^ d = 2 ^ s * bd + 1 := by
  have hpos : 0 < 3 ^ d - 1 := by
    have h1 : 1 < 3 ^ d := one_lt_pow₀ (by norm_num) (by omega)
    omega
  obtain ⟨s, bd, hodd, heq⟩ :=
    exists_two_pow_mul_odd (3 ^ d - 1) (by omega)
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · subst hs0
      simp at heq
      -- 3^d - 1 = bd odd, but 3^d is odd so 3^d - 1 is even
      obtain ⟨a, ha⟩ := hodd
      have h3 : Odd (3 ^ d) := Odd.pow (by decide)
      obtain ⟨b, hb⟩ := h3
      omega
    · exact hspos
  refine ⟨s, bd, hodd, hs, ?_⟩
  omega

/-- Even exponent: 8 ∣ 3^d - 1, since 3^2 = 9 ≡ 1 [MOD 8]. -/
theorem eight_dvd_three_pow_sub_one {e : ℕ} : 8 ∣ 3 ^ (2 * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨9 * u + 1, ?_⟩
    have hpow : (3 : ℕ) ^ (2 * (e + 1)) = 9 * 3 ^ (2 * e) := by
      rw [show 2 * (e + 1) = 2 * e + 2 by ring, pow_add]
      norm_num
      ring
    have hge : 1 ≤ 3 ^ (2 * e) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Congruence transfer: if bd ≡ c [MOD M], den ∣ A*c + B and
den ∣ A*M, then den ∣ A*bd + B. Caller supplies a modulus large
enough for the second hypothesis; the table residue modulus
2^(14-s) alone is not sufficient. -/
theorem dvd_of_modEq {A B bd c M den : ℕ}
    (hcong : bd ≡ c [MOD M])
    (hc : den ∣ A * c + B)
    (hM : den ∣ A * M) :
    den ∣ A * bd + B := by
  rcases le_total c bd with hle | hle
  · obtain ⟨t, ht⟩ := Nat.le.dest hle
    have hdvd : M ∣ bd - c := (Nat.modEq_iff_dvd' hle).mp hcong.symm
    obtain ⟨u, hu⟩ := hdvd
    have hbd : bd = c + M * u := by omega
    rw [hbd]
    have : A * (c + M * u) + B = (A * c + B) + u * (A * M) := by ring
    rw [this]
    exact dvd_add hc (dvd_mul_of_dvd_right hM u)
  · obtain ⟨t, ht⟩ := Nat.le.dest hle
    have hdvd : M ∣ c - bd := (Nat.modEq_iff_dvd' hle).mp hcong
    obtain ⟨u, hu⟩ := hdvd
    have hc' : c = bd + M * u := by omega
    have hsum : A * c + B = (A * bd + B) + u * (A * M) := by
      rw [hc']; ring
    have h1 : den ∣ (A * bd + B) + u * (A * M) := hsum ▸ hc
    have h2 : den ∣ u * (A * M) := dvd_mul_of_dvd_right hM u
    have h3 : den ∣ ((A * bd + B) + u * (A * M)) - u * (A * M) :=
      Nat.dvd_sub h1 h2
    simpa using h3

/-- The 11 distinct (s, k, A, B, denX, denY) patterns occurring in
the 42-row table (16 rows ratio 1, 26 rows ratio 4). -/
def patterns : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7, 1, 125, 1, 3, 3),
   (6, 2, 1317, 21, 108, 27),
   (5, 2, 1797, 57, 432, 108),
   (6, 3, 13005, 207, 1944, 486),
   (4, 2, 3189, 201, 1728, 432),
   (6, 4, 123957, 1971, 34992, 8748),
   (5, 3, 18477, 585, 7776, 1944),
   (6, 5, 1157085, 18387, 629856, 157464),
   (4, 3, 33309, 2097, 31104, 7776),
   (5, 3, 24237, 765, 15552, 3888),
   (5, 4, 180117, 5697, 139968, 34992)]

/-- Every pattern has denX = denY or denX = 4 * denY, and s ∈ [4,7]. -/
theorem patterns_ratio :
    ∀ p ∈ patterns, (p.2.2.2.2.1 = p.2.2.2.2.2 ∨
      p.2.2.2.2.1 = 4 * p.2.2.2.2.2) ∧ 4 ≤ p.1 ∧ p.1 ≤ 7 := by
  decide

/-- Pattern count is exactly 11. -/
theorem patterns_length : patterns.length = 11 := by decide

end CollatzConjecture.TopMergeTower
