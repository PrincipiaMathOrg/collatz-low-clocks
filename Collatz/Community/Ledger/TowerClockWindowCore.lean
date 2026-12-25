import Collatz.Community.Ledger.GuardedB15MaskCore

namespace TowerClockWindow

/-- Window arithmetic for the unequal-tower-clocks part
(n-134ebe6494): with `J = 4h` and `b + 19 ≤ h`, the remaining
window `J - b` is at least `3h + 19`, and meeting indices
`i, l ≤ J + 5` differ by at most `J + 5`. -/
theorem window_arith {h b J i l : ℕ} (hJ : J = 4 * h)
    (hb : b + 19 ≤ h) (hi : i ≤ J + 5) (hl : l ≤ J + 5) :
    3 * h + 19 ≤ J - b ∧ i ≤ l + (J + 5) ∧ l ≤ i + (J + 5) := by
  omega

/-- Odd-departure count bound: if `t` counts odd departures among
`b` steps (`t ≤ b`, explicit hypothesis from the survivor
identification) then `3^t ≤ 3^b`, and with `b + 19 ≤ h`,
`3^t * 3^19 ≤ 3^h`. -/
theorem three_pow_window {h b t : ℕ} (htb : t ≤ b)
    (hb : b + 19 ≤ h) :
    3 ^ t ≤ 3 ^ b ∧ 3 ^ t * 3 ^ 19 ≤ 3 ^ h := by
  constructor
  · exact Nat.pow_le_pow_right (by norm_num) htb
  · calc 3 ^ t * 3 ^ 19 = 3 ^ (t + 19) := by rw [← pow_add]
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The 0.59 odd-fraction hypothesis in exact form: an interval
of length `L ≥ 100` with odd count `o` and `100 * o ≤ 59 * L`
has `o < L`, and the even count `L - o` satisfies
`41 * L ≤ 100 * (L - o)`. -/
theorem odd_fraction_exact {L o : ℕ} (hL : 100 ≤ L)
    (ho : 100 * o ≤ 59 * L) :
    o < L ∧ 41 * L ≤ 100 * (L - o) := by
  constructor <;> omega

/-- Crossing conclusion from an endpoint gap hypothesis: if the
gap `g j = h + 2 - t + S j - (5 + T j)` (integers) is
nonpositive at `J`, then some `j ≤ J` has `g j ≤ 0`, i.e.
`h + 2 - t + S j ≤ 5 + T j`. Deriving the endpoint gap from the
meeting `T^[i] V = T^[l] X` via pure slopes is the explicit
unproved identification input. -/
theorem crossing_of_endpoint {h t J : ℕ} {S T : ℕ → ℤ}
    (hend : (h : ℤ) + 2 - t + S J ≤ 5 + T J) :
    ∃ j ≤ J, (h : ℤ) + 2 - t + S j ≤ 5 + T j :=
  ⟨J, le_rfl, hend⟩

/-- Conditional package: window arithmetic plus the crossing
conclusion, under the explicit endpoint-gap hypothesis. -/
theorem package {h b J i l t : ℕ} {S T : ℕ → ℤ}
    (hJ : J = 4 * h) (hb : b + 19 ≤ h)
    (hi : i ≤ J + 5) (hl : l ≤ J + 5)
    (hend : (h : ℤ) + 2 - t + S J ≤ 5 + T J) :
    3 * h + 19 ≤ J - b ∧
    ∃ j ≤ J, (h : ℤ) + 2 - t + S j ≤ 5 + T j :=
  ⟨(window_arith hJ hb hi hl).1, crossing_of_endpoint hend⟩

end TowerClockWindow
