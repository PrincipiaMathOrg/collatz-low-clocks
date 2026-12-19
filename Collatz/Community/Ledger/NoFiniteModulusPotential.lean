import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No finite-modulus `τ + c/b` potential under D/H and A/J (n-0098472494)

Abstract core of n-0098472494. After the D/H and A/J equalities and the
2-adic collapse, a class potential is a map `c : ℕ → ZMod M → ℚ` (level `s`,
residue of `a` modulo the odd part `M`) with
* `c (s+1) (2x) = 2 c s x`        (D/H),
* `c (s+2) (4x+1) = 4 c s x - 1`  (A/J).
No such map exists when `M` is odd and positive.
-/

namespace CollatzConjecture.NoFiniteModulusPotential

theorem translate {M : ℕ} (c : ℕ → ZMod M → ℚ)
    (hD : ∀ s x, c (s + 1) (2 * x) = 2 * c s x)
    (hA : ∀ s x, c (s + 2) (4 * x + 1) = 4 * c s x - 1)
    (δ : ZMod M) (hδ : 4 * δ = 1) (s : ℕ) (x : ZMod M) :
    c s (x + δ) = c s x - 1 / 4 := by
  have h4 : ∀ y, c (s + 2) (4 * y) = 4 * c s y := by
    intro y
    have e : (4 : ZMod M) * y = 2 * (2 * y) := by ring
    rw [e, hD (s + 1) (2 * y), hD s y]; ring
  have key : (4 : ZMod M) * x + 1 = 4 * (x + δ) := by
    rw [mul_add, hδ]
  have := hA s x
  rw [key, h4] at this
  linarith

theorem iterate {M : ℕ} (c : ℕ → ZMod M → ℚ)
    (hD : ∀ s x, c (s + 1) (2 * x) = 2 * c s x)
    (hA : ∀ s x, c (s + 2) (4 * x + 1) = 4 * c s x - 1)
    (δ : ZMod M) (hδ : 4 * δ = 1) (s : ℕ) (x : ZMod M) (n : ℕ) :
    c s (x + n * δ) = c s x - n / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x + ((n + 1 : ℕ) : ZMod M) * δ = (x + (n : ZMod M) * δ) + δ := by
      push_cast; ring
    rw [e, translate c hD hA δ hδ s, ih]
    push_cast; ring

/-- No potential with class data modulo an odd `M > 0` satisfies the D/H and
A/J equalities. -/
theorem no_potential {M : ℕ} (hM : 0 < M) (hodd : Odd M) (c : ℕ → ZMod M → ℚ)
    (hD : ∀ s x, c (s + 1) (2 * x) = 2 * c s x)
    (hA : ∀ s x, c (s + 2) (4 * x + 1) = 4 * c s x - 1) : False := by
  have hcop : Nat.Coprime 4 M := by
    have h2 : Nat.Coprime 2 M := Nat.coprime_two_left.mpr hodd
    simpa using Nat.Coprime.pow_left 2 h2
  set u := ZMod.unitOfCoprime 4 hcop
  have hu : (u : ZMod M) = 4 := ZMod.coe_unitOfCoprime 4 hcop
  have hδ : (4 : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
    rw [← hu]; exact Units.mul_inv u
  have h := iterate c hD hA _ hδ 0 0 M
  rw [ZMod.natCast_self, zero_mul, add_zero] at h
  have : (M : ℚ) = 0 := by linarith
  exact absurd (by exact_mod_cast this) (Nat.pos_iff_ne_zero.mp hM)

end CollatzConjecture.NoFiniteModulusPotential
