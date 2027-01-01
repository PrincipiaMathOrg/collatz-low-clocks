import Mathlib

/- Integer magnitude invariant preservation for k22 DFS options
(lean-61cce2903730, thinking-k run32). Invariant:
V * 3^Q <= V0 * 2^(D+Q) (V0 = 25672 in the application).
Explicit divisibility/positivity hypotheses replace v3.
Arithmetic only; census/DFS/Below/GAP-2 NOT claimed. -/

namespace Gap2MagnitudeInvariant

theorem preserve {V V0 D Q d q V' : ℕ}
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q))
    (h' : V' * 3 ^ (Q + q) ≤ 2 ^ d * (V * 3 ^ Q) * 2 ^ q) :
    V' * 3 ^ (Q + q) ≤ V0 * 2 ^ ((D + d) + (Q + q)) := by
  have e : (D + d) + (Q + q) = (D + Q) + (d + q) := by ring
  rw [e]
  conv_rhs => rw [pow_add]
  calc V' * 3 ^ (Q + q) ≤ 2 ^ d * (V * 3 ^ Q) * 2 ^ q := h'
    _ = (2 ^ d * 2 ^ q) * (V * 3 ^ Q) := by ring
    _ ≤ (2 ^ d * 2 ^ q) * (V0 * 2 ^ (D + Q)) := Nat.mul_le_mul le_rfl h
    _ = V0 * (2 ^ (D + Q) * 2 ^ (d + q)) := by rw [pow_add]; ring

/-- Option (1): V' = ((2V-1)/3^q) * 2^q at (D+1, Q+q). -/
theorem opt1 {V V0 D Q q : ℕ} (hV : 1 ≤ V)
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) (hdvd : 3 ^ q ∣ 2 * V - 1) :
    ((2 * V - 1) / 3 ^ q * 2 ^ q) * 3 ^ (Q + q)
      ≤ V0 * 2 ^ ((D + 1) + (Q + q)) := by
  obtain ⟨W, hW⟩ := hdvd
  have hdiv : (2 * V - 1) / 3 ^ q = W := by
    rw [hW, Nat.mul_div_cancel_left W (by positivity)]
  rw [hdiv]
  apply preserve h
  calc (W * 2 ^ q) * 3 ^ (Q + q)
      = (2 * V - 1) * 3 ^ Q * 2 ^ q := by
        rw [pow_add, hW]; ring
    _ ≤ (2 * V) * 3 ^ Q * 2 ^ q := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    _ = 2 ^ 1 * (V * 3 ^ Q) * 2 ^ q := by ring

/-- Option (1b): 2V' at (D+2, Q+q). -/
theorem opt1_double {V V0 D Q q : ℕ} (hV : 1 ≤ V)
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) (hdvd : 3 ^ q ∣ 2 * V - 1) :
    (2 * ((2 * V - 1) / 3 ^ q * 2 ^ q)) * 3 ^ (Q + q)
      ≤ V0 * 2 ^ ((D + 2) + (Q + q)) := by
  obtain ⟨W, hW⟩ := hdvd
  have hdiv : (2 * V - 1) / 3 ^ q = W := by
    rw [hW, Nat.mul_div_cancel_left W (by positivity)]
  rw [hdiv]
  apply preserve h
  calc (2 * (W * 2 ^ q)) * 3 ^ (Q + q)
      = 2 * ((2 * V - 1) * 3 ^ Q * 2 ^ q) := by
        rw [pow_add, hW]; ring
    _ ≤ 2 * ((2 * V) * 3 ^ Q * 2 ^ q) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl)
    _ = 2 ^ 2 * (V * 3 ^ Q) * 2 ^ q := by ring

/-- Option (2): V' = ((8V-7)/3^q) * 2^q at (D+3, Q+q). -/
theorem opt2 {V V0 D Q q : ℕ} (hV : 1 ≤ V)
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) (hdvd : 3 ^ q ∣ 8 * V - 7) :
    ((8 * V - 7) / 3 ^ q * 2 ^ q) * 3 ^ (Q + q)
      ≤ V0 * 2 ^ ((D + 3) + (Q + q)) := by
  obtain ⟨W, hW⟩ := hdvd
  have hdiv : (8 * V - 7) / 3 ^ q = W := by
    rw [hW, Nat.mul_div_cancel_left W (by positivity)]
  rw [hdiv]
  apply preserve h
  calc (W * 2 ^ q) * 3 ^ (Q + q)
      = (8 * V - 7) * 3 ^ Q * 2 ^ q := by
        rw [pow_add, hW]; ring
    _ ≤ (8 * V) * 3 ^ Q * 2 ^ q := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    _ = 2 ^ 3 * (V * 3 ^ Q) * 2 ^ q := by ring

/-- Option (3): 16V-10 at (D+4, Q), V >= 1. -/
theorem opt3 {V V0 D Q : ℕ} (hV : 1 ≤ V)
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) :
    (16 * V - 10) * 3 ^ Q ≤ V0 * 2 ^ ((D + 4) + Q) := by
  have := preserve (d := 4) (q := 0) h (V' := 16 * V - 10) (by
    calc (16 * V - 10) * 3 ^ (Q + 0)
        ≤ (16 * V) * 3 ^ Q := by rw [add_zero]; exact Nat.mul_le_mul (by omega) le_rfl
      _ = 2 ^ 4 * (V * 3 ^ Q) * 2 ^ 0 := by ring)
  simpa using this

/-- Option (4): 4V-2 at (D+2, Q). -/
theorem opt4 {V V0 D Q : ℕ}
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) :
    (4 * V - 2) * 3 ^ Q ≤ V0 * 2 ^ ((D + 2) + Q) := by
  have := preserve (d := 2) (q := 0) h (V' := 4 * V - 2) (by
    calc (4 * V - 2) * 3 ^ (Q + 0)
        ≤ (4 * V) * 3 ^ Q := by rw [add_zero]; exact Nat.mul_le_mul (by omega) le_rfl
      _ = 2 ^ 2 * (V * 3 ^ Q) * 2 ^ 0 := by ring)
  simpa using this

/-- Option (5): V' = 2 * ((8V-5)/3^q) * 2^q at (D+4, Q+q). -/
theorem opt5 {V V0 D Q q : ℕ} (hV : 1 ≤ V)
    (h : V * 3 ^ Q ≤ V0 * 2 ^ (D + Q)) (hdvd : 3 ^ q ∣ 8 * V - 5) :
    (2 * ((8 * V - 5) / 3 ^ q * 2 ^ q)) * 3 ^ (Q + q)
      ≤ V0 * 2 ^ ((D + 4) + (Q + q)) := by
  obtain ⟨W, hW⟩ := hdvd
  have hdiv : (8 * V - 5) / 3 ^ q = W := by
    rw [hW, Nat.mul_div_cancel_left W (by positivity)]
  rw [hdiv]
  apply preserve h
  calc (2 * (W * 2 ^ q)) * 3 ^ (Q + q)
      = 2 * ((8 * V - 5) * 3 ^ Q * 2 ^ q) := by
        rw [pow_add, hW]; ring
    _ ≤ 2 * ((8 * V) * 3 ^ Q * 2 ^ q) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl)
    _ = 2 ^ 4 * (V * 3 ^ Q) * 2 ^ q := by ring

end Gap2MagnitudeInvariant
