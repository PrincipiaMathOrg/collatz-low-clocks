import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.ModEq

/-!
# Earliest synchronous equality on the first-height slice

PowerHeightSlice.line_iff retains the comparisons indexed by q = 2 + 16t.
At four steps these have the form x and 81x+2. The exact first possible
meeting is at step fourteen from the original pair, on one class modulo
1024 in t. The residual criterion keeps every other comparison.
-/
namespace CollatzConjecture.HeightSliceMeeting
open Function
set_option maxHeartbeats 85000000
set_option maxRecDepth 65000

/-- Record the sign of the difference at the base and on the slopes.
    A strict sign in one direction cannot reverse along the progression. -/
private def valid (r : ℕ) : Bool :=
  let a := shortcutStep^[10] r
  let b := shortcutStep^[10] (81*r+2)
  let u := shortcutSlope 10 r
  let v := shortcutSlope 10 (81*r+2)*81
  decide ((a < b ∧ u ≤ v ∧ r ≠ 158) ∨ (b < a ∧ v ≤ u ∧ r ≠ 158) ∨
    (a=b ∧ u=v ∧ r=158))

private theorem finite : (List.range 1024).all valid = true := by decide +kernel

theorem tenth (x : ℕ) :
    shortcutStep^[10] x = shortcutStep^[10] (81*x+2) ↔ x%1024=158 := by
  suffices step : ∀ r t : ℕ, r < 1024 →
      (shortcutStep^[10] (r+2^10*t) = shortcutStep^[10] (81*(r+2^10*t)+2) ↔ r=158) by
    have e := step (x%1024) (x/1024) (Nat.mod_lt _ (by decide))
    rw [show x%1024+2^10*(x/1024)=x from Nat.mod_add_div x 1024] at e
    exact e
  intro r t h
  have g := List.all_eq_true.mp finite r (List.mem_range.mpr h)
  unfold valid at g
  dsimp only at g
  have v := of_decide_eq_true g
  rw [show 81*(r+2^10*t)+2 = 81*r+2+2^10*(81*t) by ring, shortcutIterate_add_pow,
    shortcutIterate_add_pow, ← Nat.mul_assoc (shortcutSlope _ _) 81 t]
  rcases v with ⟨lt,le,ne⟩ | ⟨lt,le,ne⟩ | ⟨a,b,c⟩
  · exact iff_of_false (ne_of_lt (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le))) ne
  · exact iff_of_false (ne_of_gt (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le))) ne
  · exact iff_of_true (by rw [a,b]) c

theorem ninth (x : ℕ) :
    shortcutStep^[9] x ≠ shortcutStep^[9] (81*x+2) := by
  intro h
  have hit : shortcutStep^[10] x = shortcutStep^[10] (81*x+2) := by
    simpa only [show 10 = Nat.succ 9 by rfl, iterate_succ_apply'] using congrArg shortcutStep h
  have r := (tenth x).mp hit
  have d : x = 158+2^9*(2*(x/1024)) := by omega
  rw [d,show 81*(158+2^9*(2*(x/1024)))+2=12800+2^9*(162*(x/1024)) by ring,
      shortcutIterate_add_pow, shortcutIterate_add_pow] at h
  rw [show shortcutStep^[9] 158 = 76 by decide +kernel,
      show shortcutStep^[9] 12800 = 25 by decide +kernel,
      show shortcutSlope 9 158 = 243 by decide +kernel,
      show shortcutSlope 9 12800 = 1 by decide +kernel] at h
  omega

def arms (q k : ℕ) :=
  shortcutStep^[k] (638+729*q) = shortcutStep^[k] (5744+6561*q)

private theorem cut (n k : ℕ) :
    arms (2+16*n) (k+4) ↔
      shortcutStep^[k] (131+729*n) = shortcutStep^[k] (81*(131+729*n)+2) := by
  unfold arms
  rw [iterate_add_apply, iterate_add_apply,
    show 638+729*(2+16*n) = 2096+2^4*(729*n) by ring,
    show 5744+6561*(2+16*n) = 18866+2^4*(6561*n) by ring,
    shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[4] 2096 = 131 by decide +kernel,
    show shortcutStep^[4] 18866 = 10613 by decide +kernel,
    show shortcutSlope 4 2096 = 1 by decide +kernel,
    show shortcutSlope 4 18866 = 9 by decide +kernel, one_mul,
    show 10613+9*(6561*n)=81*(131+729*n)+2 by ring]

theorem fourteenth (n : ℕ) : arms (2+16*n) 14 ↔ n%1024=531 := by
  rw [cut n 10, tenth]
  have e : (131+729*531:ℕ)%1024=158 := by decide
  constructor
  · intro h
    have m : 131+729*n ≡ 131+729*531 [MOD 1024] := h.trans e.symm
    have z := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1024 729 = 1)
      (Nat.ModEq.add_left_cancel' 131 m)
    exact Eq.trans z (by decide)
  · intro h
    have m : n ≡ 531 [MOD 1024] := h.trans (by decide)
    exact Eq.trans ((m.mul_left 729).add_left 131) e

theorem no_earlier (n k : ℕ) (hk : k < 14) : ¬arms (2+16*n) k := by
  intro hit
  apply ninth (131+729*n)
  apply (cut n 9).mp
  unfold arms at *
  rw [show 9+4=13-k+k by omega, iterate_add_apply, iterate_add_apply, hit]

/-- An invariant-label consumer for PowerHeightSlice.line_iff.
    Only the literal 14-step meetings are removed here. -/
theorem residual {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ t : ℕ, 0 < t → (P (638+729*(2+16*t)) ↔ P (5744+6561*(2+16*t)))) ↔
    (∀ t : ℕ, 0 < t → t%1024 ≠ 531 →
      (P (638+729*(2+16*t)) ↔ P (5744+6561*(2+16*t)))) := by
  refine ⟨fun h t ht _ => h t ht, ?_⟩
  intro h t ht
  by_cases r : t%1024 = 531
  · have move (m k : ℕ) : P m ↔ P (shortcutStep^[k] m) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
    have e := (fourteenth t).mpr r
    unfold arms at e
    exact (move _ 14).trans ((iff_of_eq (congrArg P e)).trans (move _ 14).symm)
  · exact h t ht r

#print axioms residual

#print axioms tenth
#print axioms ninth
#print axioms fourteenth
#print axioms no_earlier
end CollatzConjecture.HeightSliceMeeting
