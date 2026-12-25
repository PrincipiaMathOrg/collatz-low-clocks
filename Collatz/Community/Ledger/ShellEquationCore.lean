import Collatz.Community.Ledger.ShellDelayClockCore

/- Fixed J=199 shell delay (lean-7050ba86ff7a),
   second staged slice. Arithmetic of the shell
   equations Y + 112 = 2^199 * U and
   3^130 * U = 5 + 2^K * V (K >= 240, V odd), and
   uniqueness of coincidence of nonidentical affine
   forms. NOT established here: Paid existence on
   the shell, WalletBoundedPaid instantiation, the
   native/row enumerations, transfer to rectangles,
   or the minimum Bounded clock bound. The earlier
   WalletFixedShellSelfCore attempt is not redone.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.ShellEquationCore

/-- Shell parity: 3^130 * U = 5 + 2^K * V with K >= 1
    forces U odd, since the right side is odd. -/
theorem shell_U_odd {K U V : ℕ} (hK : 1 ≤ K)
    (h : 3 ^ 130 * U = 5 + 2 ^ K * V) : Odd U := by
  have hodd : Odd (3 ^ 130 * U) := by
    rw [h]
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ (K' + 1) * V = 2 * t :=
      ⟨2 ^ K' * V, by rw [pow_succ]; ring⟩
    rw [ht]
    exact ⟨t + 2, by ring⟩
  exact (Nat.odd_mul.mp hodd).2

/-- Shell congruence: 3^130 * U ≡ 5 (mod 2^K), and
    Y + 112 ≡ 0 (mod 2^199) from Y + 112 = 2^199 * U. -/
theorem shell_congruences {K U V Y : ℕ}
    (h1 : Y + 112 = 2 ^ 199 * U)
    (h2 : 3 ^ 130 * U = 5 + 2 ^ K * V) :
    (3 ^ 130 * U) % 2 ^ K = 5 % 2 ^ K ∧
      (Y + 112) % 2 ^ 199 = 0 := by
  constructor
  · rw [h2, Nat.add_mul_mod_self_left]
  · rw [h1, Nat.mul_mod_right]

/-- Shell bounds: U >= 1 (else Y + 112 = 0), and
    2^K * V = 3^130 * U - 5 with 3^130 * U > 5,
    so V >= 1 when K >= 240 is not even needed;
    V odd already gives V >= 1. -/
theorem shell_bounds {K U V Y : ℕ} (hV : Odd V)
    (h1 : Y + 112 = 2 ^ 199 * U)
    (h2 : 3 ^ 130 * U = 5 + 2 ^ K * V) :
    1 ≤ U ∧ 1 ≤ V ∧ 5 < 3 ^ 130 * U ∧
      2 ^ K * V + 5 = 3 ^ 130 * U := by
  have hU : 1 ≤ U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · rw [h] at h1; simp at h1
    · exact h
  refine ⟨hU, hV.pos, ?_, by omega⟩
  have : 3 ^ 130 * 1 ≤ 3 ^ 130 * U :=
    Nat.mul_le_mul_left _ hU
  have h3 : (5 : ℕ) < 3 ^ 130 := by norm_num
  omega

/-- Delay clock arithmetic: the claimed delay bound
    K + 219 exceeds K, and for K >= 240 it is at
    least 459; no Bounded witness at any H <= K + 219
    is exactly the statement that every witness
    clock exceeds K + 219. -/
theorem delay_clock {K : ℕ} (hK : 240 ≤ K) :
    K < K + 219 ∧ 459 ≤ K + 219 ∧
      ∀ H : ℕ, H ≤ K + 219 → H < K + 220 := by
  refine ⟨by omega, by omega, fun H hH => by omega⟩

/-- Nonidentical affine forms coincide at most once:
    if a1 ≠ a2 (rationals) and both forms agree at
    x and at x', then x = x'. This is the transfer
    step's uniqueness input; the rectangle transfer
    itself is NOT proved here. -/
theorem affine_coincidence_unique {a₁ a₂ b₁ b₂ x x' : ℚ}
    (ha : a₁ ≠ a₂)
    (h : a₁ * x + b₁ = a₂ * x + b₂)
    (h' : a₁ * x' + b₁ = a₂ * x' + b₂) :
    x = x' := by
  have hsub : (a₁ - a₂) * (x - x') = 0 := by
    linear_combination h - h'
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) ha
  · exact sub_eq_zero.mp h2

/-- Composition interface: shell arithmetic plus
    enumeration/transfer/Paid identification giving
    the delay conclusion, as caller hypotheses.
    The identification is NOT proved here. -/
theorem shell_package {shell transfer paid : Prop}
    (hs : shell) (ht : shell → transfer)
    (hp : transfer → paid) : paid :=
  hp (ht hs)

end CollatzConjecture.ShellEquationCore
