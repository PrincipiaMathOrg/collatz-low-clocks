import Collatz.Community.Ledger.H2TicketClassCore

/- Normalized unit membership and exact shell
   fraction for BankRay (lean-32195ece115f),
   staged core. Shell fraction arithmetic and
   exponent/congruence bookkeeping. NOT established
   here: BankRayUnique, the list scans proving
   12113730 distinct unit residues, all-length
   membership characterization, or the Paid test.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.BankRayShellFractionCore

/-- Exact shell fraction: 12113730 distinct unit
    residues in one period 3^35, out of 2 * 3^34
    unit residues, is the fraction 672985 / 3^32,
    since 12113730 = 18 * 672985 and
    2 * 3^34 = 18 * 3^32. It is below 4 * 10^-10.
    That the count is 12113730 is NOT proved here. -/
theorem shell_fraction :
    (12113730 : ℚ) / (2 * 3 ^ 34) = 672985 / 3 ^ 32 ∧
      (12113730 : ℚ) / (2 * 3 ^ 34) < 4 / 10 ^ 10 ∧
      12113730 = 18 * 672985 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Unit count in one period: residues mod 3^35 not
    divisible by 3 number 3^35 - 3^34 = 2 * 3^34. -/
theorem unit_count :
    3 ^ 35 - 3 ^ 34 = 2 * 3 ^ 34 ∧
      (12113730 : ℕ) < 2 * 3 ^ 34 := by
  refine ⟨by ring, by norm_num⟩

/-- Shell factorization: Y = 3^(D+r) * u with D+r >= 1
    is divisible by 3, while the unit part u is not;
    distinct exponents give distinct shell scales
    when u > 0. -/
theorem shell_factor {D r u : ℕ} (hu : ¬ 3 ∣ u)
    (hpos : 0 < u) :
    3 ∣ 3 ^ (D + r + 1) * u ∧ ¬ 3 ∣ u ∧
      3 ^ (D + r) * u < 3 ^ (D + r + 1) * u := by
  refine ⟨(dvd_pow_self 3 (by omega : D + r + 1 ≠ 0)).mul_right u, hu, ?_⟩
  rw [pow_succ]
  have h3 : (0 : ℕ) < 3 ^ (D + r) := by positivity
  nlinarith [Nat.mul_pos h3 hpos]

/-- Congruence scaling: a ≡ b (mod 3^(k+m)) implies
    a ≡ b (mod 3^k) and 3^m * a ≡ 3^m * b at the
    same modulus, the scaling
    step behind matching shell congruences at
    different depths: reduction to a shallower
    modulus and left multiplication. -/
theorem congruence_scale {a b k m : ℕ}
    (h : a ≡ b [MOD 3 ^ (k + m)]) :
    a ≡ b [MOD 3 ^ k] ∧
      3 ^ m * a ≡ 3 ^ m * b [MOD 3 ^ (k + m)] := by
  refine ⟨Nat.ModEq.of_dvd ?_ h, h.mul_left (3 ^ m)⟩
  rw [pow_add]
  exact Dvd.intro _ rfl

/-- Exponent bookkeeping (integer form): the
    membership inequality j + (15 - n) * gap <= r
    with gap >= 0 and n <= 15 bounds j <= r; and
    r >= 13 is the stated deep-shell range. -/
theorem exponent_bookkeeping {j n gap r : ℤ}
    (hgap : 0 ≤ gap) (hn : n ≤ 15)
    (h : j + (15 - n) * gap ≤ r) :
    j ≤ r := by
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ 15 - n) hgap]

/-- Composition interface: shell fraction arithmetic
    plus BankRayUnique/list-scan identification giving
    exact membership, as caller hypotheses. The
    identification is NOT proved here. -/
theorem bankray_package {arith scan membership : Prop}
    (ha : arith) (hs : arith → scan)
    (hm : scan → membership) : membership :=
  hm (hs ha)

end CollatzConjecture.BankRayShellFractionCore
