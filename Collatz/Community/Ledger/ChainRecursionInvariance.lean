import Mathlib

namespace CollatzConjecture.ChainRecursionInvariance

/- Abstract rational algebra for the 46cc chain recursion
(note n-5df6bb0023): imin/d tables, O equality, I
cancellation, ex nonnegativity consumer, gapmax table.
Top boundary n = 8 excluded; R1/V not proved.  mu0.51 is
paper+finite, not Lean-established here. -/

/-- imin table n = 0..7. -/
def imin : ℕ → ℤ
  | 0 => 11 | 1 => 9 | 2 => 6 | 3 => 5
  | 4 => 4 | 5 => 2 | 6 => 1 | 7 => 0
  | _ => 0

/-- d_n = imin[n] - 1 - imin[n+1] for n = 0..6. -/
theorem d_table :
    imin 0 - 1 - imin 1 = 1 ∧ imin 1 - 1 - imin 2 = 2 ∧
    imin 2 - 1 - imin 3 = 0 ∧ imin 3 - 1 - imin 4 = 0 ∧
    imin 4 - 1 - imin 5 = 1 ∧ imin 5 - 1 - imin 6 = 0 ∧
    imin 6 - 1 - imin 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- const_n = 1 / (2^imin[n] * 3^n). -/
def constN (i n : ℤ) : ℚ := 1 / (2 ^ i * 3 ^ n)

/-- O equality: if d = i - 1 - j (i = imin[n],
j = imin[n+1]) then const_{n+1} * (3L / 2^(d+1))
= const_n * L. -/
theorem O_equality (L : ℚ) (i j n : ℤ) :
    constN j (n + 1) * (3 * L / 2 ^ (i - 1 - j + 1)) =
      constN i n * L := by
  simp only [constN]
  have h1 : (2 : ℚ) ^ (i - 1 - j + 1) = 2 ^ i / 2 ^ j := by
    rw [show i - 1 - j + 1 = i - j by ring, zpow_sub₀ (by norm_num)]
  have h2 : (3 : ℚ) ^ (n + 1) = 3 ^ n * 3 := zpow_add_one₀ (by norm_num) n
  rw [h1, h2]
  first | (field_simp; ring) | field_simp

/-- I cancellation core: with e the I s-delta,
(3 * 2^(e-1)) * (1 / (3 * 2^(s+e)) + (2^(1-e)/3) * g)
= 1 / 2^(s+1) + g.  Here 3*2^(e-1) = const_{n-1}/const_n
and the bracket is gap_{n-1}(alpha') in the note. -/
theorem I_cancellation (g : ℚ) (s e : ℤ) :
    (3 * 2 ^ (e - 1)) *
        (1 / (3 * 2 ^ (s + e)) + (2 ^ (1 - e) / 3) * g) =
      1 / 2 ^ (s + 1) + g := by
  have h1 : (2 : ℚ) ^ (s + e) = 2 ^ s * 2 ^ e :=
    zpow_add₀ (by norm_num) s e
  have h2 : (2 : ℚ) ^ (e - 1) = 2 ^ e / 2 := by
    rw [zpow_sub_one₀ (by norm_num)]; ring
  have h3 : (2 : ℚ) ^ (1 - e) = 2 / 2 ^ e := by
    rw [show (1 : ℤ) - e = 1 - e by ring,
      zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  have h4 : (2 : ℚ) ^ (s + 1) = 2 ^ s * 2 :=
    zpow_add_one₀ (by norm_num) s
  rw [h1, h2, h3, h4]
  first | (field_simp; ring) | field_simp

/-- ex recursion consumer: ex_n(L) =
(2^(d+1)/3) * gap_{n+1}(...) is nonnegative when the
gap value is, so F_n = L + ex_n(L) >= L. -/
theorem ex_nonneg {d : ℤ} {L g : ℚ} (hg : 0 ≤ g) :
    L ≤ L + (2 ^ (d + 1) / 3) * g := by
  have h : (0 : ℚ) ≤ 2 ^ (d + 1) / 3 := by positivity
  have := mul_nonneg h hg
  linarith

/-- gapmax table recursion: gapmax_7 = 1/3 and
gapmax_n = 1/3 + (2^(d_n+1)/3) * gapmax_{n+1}. -/
theorem gapmax_table :
    (1 : ℚ) / 3 + (2 / 3) * (1 / 3) = 5 / 9 ∧
    (1 : ℚ) / 3 + (2 / 3) * (5 / 9) = 19 / 27 ∧
    (1 : ℚ) / 3 + (4 / 3) * (19 / 27) = 103 / 81 ∧
    (1 : ℚ) / 3 + (2 / 3) * (103 / 81) = 287 / 243 ∧
    (1 : ℚ) / 3 + (2 / 3) * (287 / 243) = 817 / 729 ∧
    (1 : ℚ) / 3 + (8 / 3) * (817 / 729) = 7265 / 2187 ∧
    (1 : ℚ) / 3 + (4 / 3) * (7265 / 2187) = 31247 / 6561 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Y consumer numbers: Phi_Y = 152/2187,
tau_Y = 89/1296, and tau_Y <= Phi_Y. -/
theorem Y_numbers : (89 : ℚ) / 1296 ≤ 152 / 2187 := by
  norm_num

end CollatzConjecture.ChainRecursionInvariance
