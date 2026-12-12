import Mathlib.Tactic

namespace CollatzConjecture.Row314DyadicBondSpan

/-- The two 1024-fold bonds are traversed backwards. The three 128-fold
bonds are traversed forwards, so the net power of two increases by one. -/
theorem doubling (L : ℕ → Prop) (w : ℕ)
    (small : (L w ↔ L (128*w)) ∧ (L w ↔ L (1024*w)))
    (back : L (1024*w) ↔ L (2^20*w))
    (middle : L (128*w) ↔ L (2^14*w))
    (last : L (2^14*w) ↔ L (2^21*w)) :
    L (2^20*w) ↔ L (2^21*w) :=
  back.symm.trans (small.2.symm.trans (small.1.trans (middle.trans last)))

theorem span (L : ℕ → Prop) (v k : ℕ) (hv : 0 < v)
    (bonds : ∀ t, 0 < t → t ≤ 2^k * 2^14 * v →
      (L t ↔ L (128*t)) ∧ (L t ↔ L (1024*t))) :
    L (2^20*v) ↔ L (2^(20+k)*v) := by
  have step (j : ℕ) (hj : j≤k) :
      L (2^(20+j)*v) ↔ L (2^(20+(j+1))*v) := by
    let w := 2^j*v
    have pw : 0 < w := by dsimp [w]; positivity
    have bound : 2^14*w ≤ 2^k * 2^14 * v := by
      rw [show 2^14*w=2^j*(2^14*v) by dsimp [w]; ring, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    have b := bonds w pw ((by omega : w ≤ 2^14*w).trans bound)
    have x := (bonds (1024*w) (by positivity) ((by omega : 1024*w ≤ 2^14*w).trans bound)).2
    have y := (bonds (128*w) (by positivity) ((by omega : 128*w ≤ 2^14*w).trans bound)).1
    have z := (bonds (2^14*w) (by positivity) bound).1
    have m := doubling L w b
      (by simpa only [←Nat.mul_assoc,show 1024*1024=2^20 by decide] using x)
      (by simpa only [←Nat.mul_assoc,show 128*128=2^14 by decide] using y)
      (by simpa only [←Nat.mul_assoc,show 128*2^14=2^21 by decide] using z)
    rw [show 2^(20+j)*v=2^20*w by dsimp [w]; rw [pow_add]; ring,
        show 2^(20+(j+1))*v=2^21*w by
          dsimp [w]
          rw [show 20+(j+1)=21+j by omega, pow_add]
          ring]
    exact m
  have upto (n : ℕ) (hn : n≤k) : L (2^20*v) ↔ L (2^(20+n)*v) := by
    induction n with
    | zero => simp
    | succ n ih => exact (ih (by omega)).trans (step n (by omega))
  exact upto k le_rfl

#print axioms doubling
#print axioms span

end CollatzConjecture.Row314DyadicBondSpan
