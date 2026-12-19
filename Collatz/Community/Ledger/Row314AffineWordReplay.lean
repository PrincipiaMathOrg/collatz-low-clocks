import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314AffineWordReplay

/-- Each accepted step has even stride, so all parameters follow the same branch. -/
def run : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, s => some (a,s)
  | h+1, a, s =>
    if s % 2 = 0 then
      if a % 2 = 0 then run h (a / 2) (s / 2)
      else run h ((3*a+1) / 2) (3*(s / 2))
    else none

theorem sound (h a s b e : ℕ) (ok : run h a s = some (b,e)) (n : ℕ) :
    shortcutStep^[h] (a+s*n) = b+e*n := by
  induction h generalizing a s with
  | zero =>
    simp [run] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | succ h ih =>
    simp only [run] at ok
    split at ok
    · rename_i hs
      have stride : 2^1*(s/2)=s := by omega
      have one := shortcutIterate_add_pow 1 a ((s/2)*n)
      simp only [Function.iterate_one, ←Nat.mul_assoc, stride] at one
      rw [Function.iterate_succ_apply,one]
      split at ok
      · rename_i ha
        have evenA : Even a := Nat.even_iff.mpr ha
        simpa only [shortcutStep,shortcutSlope,if_pos evenA,one_mul] using
          ih (a/2) (s/2) ok
      · rename_i ha
        have oddA : ¬Even a := fun h => ha (Nat.even_iff.mp h)
        simpa only [shortcutStep,shortcutSlope,if_neg oddA,mul_one] using
          ih ((3*a+1)/2) (3*(s/2)) ok
    · contradiction
end CollatzConjecture.Row314AffineWordReplay
