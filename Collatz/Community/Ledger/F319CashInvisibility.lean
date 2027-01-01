import Mathlib

/-!
[lean-h] f319 cash inequality + late-even invisibility,
lean-3c9e1ec25002 (paper n-50d3e12fe0, n-b580c0e259,
setting n-66f51c50c0). Abstract exact stage only.

Cash: an ancestor of T^n(U_d) by a backward word with u odd
and g even letters has slope alpha = 2^(E-d) * 2^g * (2/3)^(u-n)
per unit w (E = h+2), while B/w = 2^(E+2)/27 in the limit.
`cash_iff` proves K * (alpha * w) < (2^(E+2)/27) * w, for
K = 196609 and w > 0, is equivalent to the exact rational
inequality 27 * 196609 < 2^(d+2-g) * (3/2)^(u-n).
`cash_ne` proves equality never occurs: 27 * 196609 is
divisible by 7, while the right side is a 2-3 monomial.
Hence cash is a strict dichotomy (`cash_dichotomy`).

Invisibility: the required-residue term of an even letter at
odd-count position b is 3^b * 2^-(b+1) in ZMod (3^m)
(m = 5 gives mod 243). Terms with b >= m vanish, deleting
them preserves the total residue and every partial sum at
level b < m, and the deleted word has all positions < m and
no more evens. Identification of these abstract objects with
actual ancestor words / feasibility of a word remains a
caller obligation; Gamma and the Step-on-S conclusion are
NOT established here.
-/

namespace CollatzConjecture.F319CashInvisibility

/-- Cash equivalence: slope-ratio form iff exact rational form. -/
theorem cash_iff (E d g u n : ℤ) (w : ℚ) (hw : 0 < w) :
    196609 * ((2 : ℚ) ^ (E - d) * 2 ^ g * (2 / 3) ^ (u - n) * w)
        < (2 : ℚ) ^ (E + 2) / 27 * w
      ↔ 27 * 196609 < (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n) := by
  set P : ℚ := (2 : ℚ) ^ (E + 2) with hPdef
  set X : ℚ := (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n) with hXdef
  have hP : 0 < P := zpow_pos (by norm_num) _
  have hX : 0 < X := by
    rw [hXdef]
    exact mul_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)
  have halpha : (2 : ℚ) ^ (E - d) * 2 ^ g * (2 / 3) ^ (u - n) = P / X := by
    have e1 : (2 : ℚ) ^ (E - d) * 2 ^ g = P / (2 : ℚ) ^ (d + 2 - g) := by
      rw [hPdef, ← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      congr 1
      ring
    have e2 : (2 / 3 : ℚ) ^ (u - n) = ((3 / 2 : ℚ) ^ (u - n))⁻¹ := by
      rw [← inv_zpow]
      norm_num
    rw [e1, e2, hXdef]
    field_simp [zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0),
      zpow_ne_zero _ (by norm_num : (3 / 2 : ℚ) ≠ 0)]
  have key : 196609 * (P / X) < P / 27 ↔ 27 * 196609 < X := by
    have eform : 196609 * (P / X) = (196609 * P) / X := by ring
    rw [eform, div_lt_iff₀ hX]
    constructor
    · intro h
      have h2 := mul_lt_mul_of_pos_left h (show (0 : ℚ) < 27 by norm_num)
      have h3 : P * (27 * 196609) < P * X := by
        have e : (27 : ℚ) * (P / 27 * X) = P * X := by ring
        rw [← e]
        have e2 : P * (27 * 196609) = 27 * (196609 * P) := by ring
        rw [e2]
        exact h2
      exact lt_of_mul_lt_mul_left h3 (le_of_lt hP)
    · intro h
      have h2 := mul_lt_mul_of_pos_left h hP
      have h3 : (27 : ℚ) * (196609 * P) < 27 * (P / 27 * X) := by
        have e : (27 : ℚ) * (P / 27 * X) = P * X := by ring
        rw [e]
        have e2 : (27 : ℚ) * (196609 * P) = P * (27 * 196609) := by ring
        rw [e2]
        exact h2
      exact lt_of_mul_lt_mul_left h3 (by norm_num)
  have eL : 196609 * ((2 : ℚ) ^ (E - d) * 2 ^ g * (2 / 3) ^ (u - n) * w)
      = (196609 * (P / X)) * w := by
    rw [halpha]; ring
  have eR : (2 : ℚ) ^ (E + 2) / 27 * w = (P / 27) * w := by
    rw [hPdef]
  constructor
  · intro h
    apply key.mp
    apply lt_of_mul_lt_mul_right _ (le_of_lt hw)
    rwa [eL, eR] at h
  · intro h
    rw [eL, eR]
    exact mul_lt_mul_of_pos_right (key.mpr h) hw

/-- No equality case: 27 * 196609 is divisible by 7, the
cash threshold is a 2-3 monomial. -/
theorem cash_ne (d g u n : ℤ) :
    (27 * 196609 : ℚ) ≠ (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n) := by
  intro h
  set A : ℤ := d + 2 - g - (u - n) with hAdef
  set B : ℤ := u - n with hBdef
  have h2 : (5308443 : ℚ) = (2 : ℚ) ^ A * 3 ^ B := by
    have e : (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n)
        = (2 : ℚ) ^ A * 3 ^ B := by
      have hsplit : (2 : ℚ) ^ (d + 2 - g) = (2 : ℚ) ^ A * 2 ^ B := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        congr 1
        rw [hAdef, hBdef]
        ring
      rw [hsplit, ← hBdef, div_zpow]
      field_simp [zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]
    rw [e] at h
    norm_num at h
    exact h
  set N : ℕ := A.natAbs + B.natAbs with hNdef
  have hAN : 0 ≤ A + N := by
    have h1 : -A ≤ (A.natAbs : ℤ) := by omega
    have h2' : (0 : ℤ) ≤ (B.natAbs : ℤ) := Int.natCast_nonneg _
    rw [hNdef]
    rw [Nat.cast_add]
    omega
  have hBN : 0 ≤ B + N := by
    have h1 : -B ≤ (B.natAbs : ℤ) := by omega
    have h2' : (0 : ℤ) ≤ (A.natAbs : ℤ) := Int.natCast_nonneg _
    rw [hNdef]
    rw [Nat.cast_add]
    omega
  have hmul : (5308443 : ℚ) * 6 ^ N
      = (2 : ℚ) ^ (A + N) * 3 ^ (B + N) := by
    have e6 : (6 : ℚ) ^ N = (2 : ℚ) ^ (N : ℤ) * 3 ^ (N : ℤ) := by
      rw [show (6 : ℚ) = 2 * 3 by norm_num, mul_pow, zpow_natCast,
        zpow_natCast]
    rw [h2, e6]
    have eassoc : (2 : ℚ) ^ A * 3 ^ B * ((2 : ℚ) ^ (N : ℤ) * 3 ^ (N : ℤ))
        = ((2 : ℚ) ^ A * 2 ^ (N : ℤ)) * (3 ^ B * 3 ^ (N : ℤ)) := by ring
    rw [eassoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
  have hnat : 5308443 * 6 ^ N
      = 2 ^ (A + N).toNat * 3 ^ (B + N).toNat := by
    have eA : (2 : ℚ) ^ (A + N) = ((2 ^ (A + N).toNat : ℕ) : ℚ) := by
      conv_lhs => rw [← Int.toNat_of_nonneg hAN]
      rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have eB : (3 : ℚ) ^ (B + N) = ((3 ^ (B + N).toNat : ℕ) : ℚ) := by
      conv_lhs => rw [← Int.toNat_of_nonneg hBN]
      rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [eA, eB, ← Nat.cast_mul] at hmul
    have eL : (5308443 : ℚ) * 6 ^ N = ((5308443 * 6 ^ N : ℕ) : ℚ) := by
      push_cast
      ring
    rw [eL] at hmul
    exact Nat.cast_inj.mp hmul
  have hmod := congrArg (fun m : ℕ => (m : ZMod 7)) hnat
  simp only [Nat.cast_mul, Nat.cast_pow] at hmod
  have hL : ((5308443 : ℕ) : ZMod 7) = 0 := by decide
  rw [hL, zero_mul] at hmod
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hR : (2 : ZMod 7) ^ (A + N).toNat * 3 ^ (B + N).toNat ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (show (2 : ZMod 7) ≠ 0 by decide)) (pow_ne_zero _ (show (3 : ZMod 7) ≠ 0 by decide))
  exact hR hmod.symm

/-- Cash is a strict dichotomy. -/
theorem cash_dichotomy (d g u n : ℤ) :
    27 * 196609 < (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n)
      ∨ (2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n) < 27 * 196609 := by
  rcases lt_trichotomy (27 * 196609 : ℚ)
      ((2 : ℚ) ^ (d + 2 - g) * (3 / 2) ^ (u - n)) with h | h | h
  · exact Or.inl h
  · exact absurd h (cash_ne d g u n)
  · exact Or.inr h

/-- Required-residue term of an even letter at odd-count
position b, modulo 3^m (m = 5 is mod 243). -/
def term (m b : ℕ) : ZMod (3 ^ m) :=
  (3 : ZMod (3 ^ m)) ^ b * ((2 : ZMod (3 ^ m))⁻¹) ^ (b + 1)

/-- Late terms vanish: b >= m gives term = 0 mod 3^m. -/
theorem term_eq_zero_of_le {m b : ℕ} (h : m ≤ b) : term m b = 0 := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  unfold term
  rw [pow_add]
  have e : (3 : ZMod (3 ^ m)) ^ m = 0 := by
    have e2 : (3 : ZMod (3 ^ m)) ^ m = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by
      push_cast
      ring
    rw [e2, ZMod.natCast_self]
  rw [e, zero_mul, zero_mul]

/-- Deleting late evens (b >= m) preserves the total residue. -/
theorem sum_eq_sum_filter_lt (m : ℕ) (L : List ℕ) :
    (L.map (term m)).sum = ((L.filter (· < m)).map (term m)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases ha : a < m
    · simp [ha, ih]
    · have h0 : term m a = 0 := term_eq_zero_of_le (Nat.le_of_not_lt ha)
      simp [ha, h0, ih]

/-- Deleting late evens preserves every partial sum at
level b < m (the intermediate odd-step constraints). -/
theorem partial_eq_partial_filter_lt (m b : ℕ) (hb : b < m)
    (L : List ℕ) :
    ((L.filter (· ≤ b)).map (term m)).sum
      = (((L.filter (· < m)).filter (· ≤ b)).map (term m)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.filter_cons]
    by_cases ham : a < m
    · by_cases hab : a ≤ b
      · simp [ham, hab, ih]
      · simp [ham, hab, ih]
    · have hab : ¬ a ≤ b := by omega
      simp [ham, hab, ih]

/-- Mod-243 feasibility is preserved by deleting late evens:
if the full residue equals zcell, so does the deleted word's,
whose positions are all <= 4 and which has no more evens. -/
theorem feasibility_mod243 (L : List ℕ) (zcell : ZMod (3 ^ 5))
    (h : (L.map (term 5)).sum = zcell) :
    ((L.filter (· < 5)).map (term 5)).sum = zcell
      ∧ (∀ b ∈ L.filter (· < 5), b ≤ 4)
      ∧ (L.filter (· < 5)).length ≤ L.length := by
  refine ⟨?_, ?_, List.length_filter_le _ _⟩
  · rw [← sum_eq_sum_filter_lt]
    exact h
  · intro b hb
    obtain ⟨-, hb5⟩ := List.mem_filter.mp hb
    have hb5' : b < 5 := by simpa using hb5
    omega

end CollatzConjecture.F319CashInvisibility
