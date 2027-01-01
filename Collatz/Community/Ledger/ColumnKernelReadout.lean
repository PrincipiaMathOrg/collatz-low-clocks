import Collatz.Community.Ledger.KernelResidueInterleave
import Collatz.Community.Ledger.TriplingBareNegativeOne48

namespace CollatzConjecture.ColumnKernelReadout

open KernelSectionTransport KernelResidueInterleave
open private B same_trit halves from Collatz.Community.Ledger.TriplingBareNegativeOne48

private theorem residue_scale (o b r : ℕ) (hb : b % 3 ≠ 0) :
    ∃ k c : ℕ, 2^k * (3*r+2) = 3^o*c+b := by
  let j : ℕ := if b % 3 = 2 then 0 else 1
  let x := 2^j * (3*r+2)
  have hm : b % 3 = x % 3 := by
    by_cases h : b % 3 = 2
    · simp [x, j, h, Nat.add_mod]
    · have hb' : b % 3 = 1 := by omega
      simp [x, j, hb', Nat.mul_mod, Nat.add_mod]
  obtain ⟨i, c, hi⟩ := same_trit o x b (hm ▸ hb) hm
  refine ⟨62*i+j, 3*c, ?_⟩
  calc
    _ = B^i*x := by
      change 2^(62*i+j)*(3*r+2) = (2^62)^i*(2^j*(3*r+2))
      rw [pow_add, pow_mul, Nat.mul_assoc]
    _ = _ := by rw [hi, pow_add]; ring

/-- Finiteness of the binary kernel on one primitive ternary progression
implies finiteness for the full shortcut-invariant predicate. -/
theorem binFinite_of_column {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) (o b : ℕ) (hb : ¬ 3 ∣ b)
    (ha : BinFinite (fun n => P (3^o*n+b))) : BinFinite P := by
  classical
  let q : ℕ := 3^o
  have hq : 0 < q := by dsimp [q]; positivity
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, shortcutStep]
    · exact hp n h
  choose k c hkc using fun r : Fin q => residue_scale o b r.val
    (fun h => hb (Nat.dvd_of_mod_eq_zero h))
  have odd_kernel : BinFinite (fun n => P (2*n+1)) := by
    apply binFinite_of_residue_affine ha hq (fun r => 3*2^(k r)) c
    intro r n
    let m := q*n+r.val
    change P (2*m+1) = P (q*(3*2^(k r)*n+c r)+b)
    have step : shortcutStep (2*m+1) = 3*m+2 := by
      simp [shortcutStep]
      omega
    have address : 2^(k r)*(3*m+2) = q*(3*2^(k r)*n+c r)+b := by
      calc
        _ = q*(3*2^(k r)*n) + 2^(k r)*(3*r.val+2) := by dsimp [m]; ring
        _ = _ := by rw [hkc r]; change _ + (q*c r+b) = _; ring
    have label := (inv (2*m+1)).trans (Iff.of_eq (congrArg P step))
    exact propext (label.trans ((halves inv (k r) (3*m+2)).symm.trans
      (Iff.of_eq (congrArg P address))))
  apply BinFinite.of_even_odd odd_kernel
  · intro n
    simpa only [pow_one] using propext (halves inv 1 n)
  · intro n
    rfl

end CollatzConjecture.ColumnKernelReadout

#print axioms CollatzConjecture.ColumnKernelReadout.binFinite_of_column
