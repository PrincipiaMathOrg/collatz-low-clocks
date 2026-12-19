import Mathlib
import Collatz.Community.Ledger.TriplingMersenneSupport

/-!
Independent forward clocks on the sparse `B-9` comparison
(part lean-33abf467d97a, note n-125edb37db).

`a = parentIndex j`, `E = exponent j + 1`, `27*a+4 = 2^E`,
`B = 144*a+10 ∈ S`, `c = B-9 = 144*a+1`. For all `i,g` with
`i+8 ≤ E`, `g+8 ≤ E`: `T^i c ≠ T^g (9*c-1)`.
Shift forward 3 steps to `162*a+2` / `162*a+1`, apply
`TriplingMersenneNoMeet.lift` with `A=18`, offsets 66/69;
offset orbits are disjoint mod 256.
-/

namespace CollatzConjecture.SparseMinusNineForward

open TriplingMersenneArithmetic TriplingMersenneOffsets

theorem left_three (a : ℕ) :
    shortcutStep^[3] (144 * a + 1) = 162 * a + 2 := by
  have h1 : shortcutStep (144 * a + 1) = 216 * a + 2 := by
    unfold shortcutStep
    rw [if_neg (Nat.not_even_iff_odd.mpr ⟨72 * a, by ring⟩)]
    omega
  have h2 : shortcutStep (216 * a + 2) = 108 * a + 1 := by
    unfold shortcutStep
    rw [if_pos ⟨108 * a + 1, by ring⟩]
    omega
  have h3 : shortcutStep (108 * a + 1) = 162 * a + 2 := by
    unfold shortcutStep
    rw [if_neg (Nat.not_even_iff_odd.mpr ⟨54 * a, by ring⟩)]
    omega
  show shortcutStep (shortcutStep (shortcutStep (144 * a + 1))) = _
  rw [h1, h2, h3]

theorem right_three (a : ℕ) :
    shortcutStep^[3] (9 * (144 * a + 1) - 1) = 162 * a + 1 := by
  have h0 : 9 * (144 * a + 1) - 1 = 1296 * a + 8 := by omega
  have h1 : shortcutStep (1296 * a + 8) = 648 * a + 4 := by
    unfold shortcutStep
    rw [if_pos ⟨648 * a + 4, by ring⟩]
    omega
  have h2 : shortcutStep (648 * a + 4) = 324 * a + 2 := by
    unfold shortcutStep
    rw [if_pos ⟨324 * a + 2, by ring⟩]
    omega
  have h3 : shortcutStep (324 * a + 2) = 162 * a + 1 := by
    unfold shortcutStep
    rw [if_pos ⟨162 * a + 1, by ring⟩]
    omega
  rw [h0]
  show shortcutStep (shortcutStep (shortcutStep (1296 * a + 8))) = _
  rw [h1, h2, h3]

theorem mem_L (i : ℕ) : z 66 i ∈ [66, 33, 48, 24, 12, 6, 3] := by
  induction i with
  | zero => decide
  | succ i ih =>
    change step (z 66 i) ∈ [66, 33, 48, 24, 12, 6, 3]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
    rcases ih with h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem mem_R (i : ℕ) :
    z 69 i ∈ [69, 102, 51, 75, 111, 165, 246, 123, 183, 273, 408, 204] := by
  induction i with
  | zero => decide
  | succ i ih =>
    change step (z 69 i) ∈ [69, 102, 51, 75, 111, 165, 246, 123, 183, 273, 408, 204]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
    rcases ih with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> decide

theorem apart (i g : ℕ) : z 66 i % 256 ≠ z 69 g % 256 := by
  have hL := mem_L i
  have hR := mem_R g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL hR
  rcases hL with h | h | h | h | h | h | h <;>
    rcases hR with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    rw [h, h'] <;> decide

/-- Normalized pair cannot meet at independent clocks `≤ E-8`. -/
theorem normalized {a E i g : ℕ} (hE : 27 * a + 4 = 2 ^ E)
    (hi : i + 8 ≤ E) (hg : g + 8 ≤ E) :
    shortcutStep^[i] (162 * a + 2) ≠ shortcutStep^[g] (162 * a + 1) := by
  have hL0 : 3 * (162 * a + 2) + 66 = 18 * 2 ^ E := by
    have : 3 * (162 * a + 2) + 66 = 18 * (27 * a + 4) := by ring
    rw [this, hE]
  have hR0 : 3 * (162 * a + 1) + 69 = 18 * 2 ^ E := by
    have : 3 * (162 * a + 1) + 69 = 18 * (27 * a + 4) := by ring
    rw [this, hE]
  have hl := TriplingMersenneNoMeet.lift hL0 i (by omega)
  have hr := TriplingMersenneNoMeet.lift hR0 g (by omega)
  intro meet
  have zl : 256 ∣ 3 * shortcutStep^[i] (162 * a + 2) + z 66 i := by
    rw [hl]
    have h1 : (2 : ℕ) ^ 8 ∣ 2 ^ (E - i) :=
      pow_dvd_pow 2 (by omega)
    exact h1.trans (dvd_mul_left _ _)
  have zr : 256 ∣ 3 * shortcutStep^[g] (162 * a + 1) + z 69 g := by
    rw [hr]
    have h1 : (2 : ℕ) ^ 8 ∣ 2 ^ (E - g) :=
      pow_dvd_pow 2 (by omega)
    exact h1.trans (dvd_mul_left _ _)
  rw [meet] at zl
  have modEq : z 66 i ≡ z 69 g [MOD 256] :=
    Nat.ModEq.add_left_cancel' _
      ((Nat.modEq_zero_iff_dvd.mpr zl).trans
        (Nat.modEq_zero_iff_dvd.mpr zr).symm)
  exact apart i g modEq

/-- Main exclusion: arms of `c = 144*a+1` cannot meet at
independent clocks `i,g ≤ E-8`. -/
theorem no_meet {a E i g : ℕ} (hE : 27 * a + 4 = 2 ^ E)
    (hi : i + 8 ≤ E) (hg : g + 8 ≤ E) :
    shortcutStep^[i] (144 * a + 1)
      ≠ shortcutStep^[g] (9 * (144 * a + 1) - 1) := by
  intro meet
  apply normalized hE hi hg
  have h3 := congrArg (fun x => shortcutStep^[3] x) meet
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show 3 + i = i + 3 by omega, show 3 + g = g + 3 by omega,
    Function.iterate_add_apply, Function.iterate_add_apply,
    left_three, right_three] at h3
  exact h3

/-- Sparse membership of `B = 144*a+10`. -/
theorem in_sparse (j : ℕ) :
    TriplingMersenneSupport.S (144 * parentIndex j + 10) := by
  have h := TriplingMersenneSupport.in_sparse j
  have heq : 10 + 144 * parentIndex j = 144 * parentIndex j + 10 := by ring
  rwa [heq] at h

/-- Cofinality: sparse `B` values are unbounded. -/
theorem cofinal (N : ℕ) :
    ∃ j, N ≤ 144 * parentIndex j + 10
      ∧ TriplingMersenneSupport.S (144 * parentIndex j + 10) := by
  refine ⟨N, ?_, in_sparse N⟩
  have hpow := power_eq N
  have hlt : exponent N + 1 < 2 ^ (exponent N + 1) :=
    Nat.lt_two_pow_self
  unfold exponent at hlt hpow
  omega

/-- Assembled statement for the Mersenne sparse progression. -/
theorem sparse_minus_nine (j i g : ℕ)
    (hi : i + 8 ≤ exponent j + 1) (hg : g + 8 ≤ exponent j + 1) :
    shortcutStep^[i] (144 * parentIndex j + 1)
      ≠ shortcutStep^[g] (9 * (144 * parentIndex j + 1) - 1) := by
  apply no_meet _ hi hg
  have h := power_eq j
  omega

end CollatzConjecture.SparseMinusNineForward
