import Collatz.Community.Ledger.FirstRepresentativeCutoffCore

namespace FirstRepPeriodCore

/-- Second staged slice, first-representative cutoff
(lean-0a2c313281e2): period arithmetic. `2^28 =
268435456`; representative below period; 23 named
offsets split bounds; ratio hypothesis `2^28 * R ≥ 3^e`
is monotone in `R`. Instantiation, chart identification,
tie case and callback unproved; neither open step
discharged, Collatz not proved. -/
theorem period : 2 ^ 28 = 268435456 := by norm_num

theorem rep_lt {r : Nat} (h : r < 2 ^ 28) : r < 268435456 := by
  rw [period] at h; exact h

theorem offset_split {a b : Nat} (h : a + b = 23) :
    a ≤ 23 ∧ b ≤ 23 := by omega

theorem ratio_mono {R S e : Nat} (h : R ≤ S)
    (hR : 3 ^ e ≤ 2 ^ 28 * R) : 3 ^ e ≤ 2 ^ 28 * S :=
  le_trans hR (Nat.mul_le_mul_left _ h)

theorem package {a b R S e : Nat} (h : a + b = 23)
    (hRS : R ≤ S) (hR : 3 ^ e ≤ 2 ^ 28 * R) :
    a ≤ 23 ∧ 3 ^ e ≤ 2 ^ 28 * S :=
  ⟨(offset_split h).1, ratio_mono hRS hR⟩

end FirstRepPeriodCore
