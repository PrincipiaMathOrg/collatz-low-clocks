import Collatz.Community.Ledger.FloorSlopeAlignment
import Collatz.Community.Ledger.BalancedGapCylinder
import Collatz.Community.Ledger.TriplingBareNegativeOne48

/-! # Equal-clock payments for the normalized negative floor

At every positive grade `g` we construct a whole dyadic cofactor class on
which `u` and `3^g*u-1` meet. The two ternary-unit restrictions both occur.
Ordinary shortcut iteration provides every comparison in this module.
-/

namespace CollatzConjecture.AllGradeFloorPayment

open Function FloorSlopeAlignment BalancedGapCylinder
open private peel_twos from Collatz.Community.Ledger.FloorSlopeAlignment
open private iterate_label from Collatz.Community.Ledger.TriplingBareNegativeOne48

private theorem halves_iter (k v : ℕ) : shortcutStep^[k] (2^k*v) = v := by
  simpa using peel_twos k 1 v (2^k*v) (by decide) (by simp)

private theorem labels_of_meeting {t u v : ℕ} (meet : shortcutStep^[t] u = shortcutStep^[t] v)
    (P : ℕ → Prop) (hp : ∀ x, 0 < x → (P x ↔ P (shortcutStep x))) : P v ↔ P u := by
  have inv (x : ℕ) : P x ↔ P (shortcutStep x) := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp [shortcutStep]
    · exact hp x h
  exact (iterate_label inv t v).trans (meet ▸ (iterate_label inv t u).symm)

private theorem lift_residue (g e target : ℕ) (ht : target < 2^e) :
    ∃ c j : ℕ, c < 2^e ∧ 3^g*c = 2^e*j+target := by
  let M := 2^e
  let Q := 3^g
  have hm : 0 < M := Nat.two_pow_pos _
  have hq : 0 < Q := by dsimp [Q]; positivity
  have cop : M.Coprime Q := ((by decide : Nat.Coprime 2 3).pow_left e).pow_right g
  let y := Nat.chineseRemainder cop target 0
  have hlt : y.val < M*Q := Nat.chineseRemainder_lt_mul cop target 0 hm.ne' hq.ne'
  have h₁ : y.val % M = target := (show y.val % M = target % M from y.property.1).trans (Nat.mod_eq_of_lt ht)
  have h₂ : y.val % Q = 0 := by simpa [Nat.ModEq] using y.property.2
  refine ⟨y.val / Q, y.val / M, (Nat.div_lt_iff_lt_mul hq).2 hlt, ?_⟩
  change Q*(y.val/Q) = M*(y.val/M)+target
  have a := Nat.mod_add_div y.val Q
  have b := Nat.mod_add_div y.val M
  omega

/-- A common clock works for every cofactor in one complete dyadic residue class. -/
theorem paid_cylinder (g : ℕ) (hg : 0 < g) :
    ∃ t c : ℕ, g ≤ t ∧ 0 < c ∧ c < 2^t ∧ ∀ n : ℕ,
      shortcutStep^[t] (2^t*n+c) = shortcutStep^[t] (3^g*(2^t*n+c)-1) := by
  obtain ⟨k, b, hk, hb, lower⟩ := align g 1 (by decide)
  obtain ⟨m, r, hr, gap⟩ := balancedGap b
  have two : 1 < (2:ℕ)^k := (by decide : 1 < (2:ℕ)^1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have fit : 2^k*r+1 < 2^(m+k) := by
    rw [Nat.add_comm m k, pow_add]
    have h := Nat.mul_le_mul_left (2^k) (show r+1 ≤ 2^m by omega)
    rw [Nat.mul_add_one] at h
    omega
  obtain ⟨c, j, hc, base⟩ := lift_residue g (m+k) (2^k*r+1) fit
  have cp : 0 < c := by by_contra! h; simp [show c=0 by omega] at base
  refine ⟨m+k, c, by omega, cp, hc, fun n => ?_⟩
  let u := 2^(m+k)*n+c
  let v := 2^m*(3^g*n+j)+r
  have eqn : 3^g*u = 2^k*v+1 := by
    dsimp [u, v]
    rw [Nat.mul_add, base, pow_add]
    ring
  have upper : 3^g*u-1 = 2^k*v := by omega
  change shortcutStep^[m+k] u = shortcutStep^[m+k] (3^g*u-1)
  rw [Function.iterate_add_apply, Function.iterate_add_apply, lower u v eqn, upper, halves_iter]
  exact (gap (3^g*n+j)).symm

/-- Either nonzero residue modulo three gives an explicit arithmetic ray of normalized floor instances. -/
theorem paid_unit_ray (g : ℕ) (hg : 0 < g) {z : ℕ} (hz : z = 1 ∨ z = 2) :
    ∃ t a : ℕ, g ≤ t ∧ 0 < a ∧ a < 3*2^t ∧ a%3 = z ∧
      ∀ n : ℕ, let u := 3*2^t*n+a
        u%3 = z ∧ shortcutStep^[t] u = shortcutStep^[t] (3^g*u-1) ∧
          ∀ P : ℕ → Prop, (∀ x, 0 < x → (P x ↔ P (shortcutStep x))) → (P (3^g*u-1) ↔ P u) := by
  obtain ⟨t, c, ht, hcpos, hc, meet⟩ := paid_cylinder g hg
  have cop : (2^t).Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left t
  let a := Nat.chineseRemainder cop c z
  have h₂ : a.val % 2^t = c := (show a.val % 2^t = c % 2^t from a.property.1).trans (Nat.mod_eq_of_lt hc)
  have h₃ : a.val % 3 = z := (show a.val % 3 = z % 3 from a.property.2).trans (Nat.mod_eq_of_lt (by omega))
  have hlt : a.val < 3*2^t := by simpa only [Nat.mul_comm] using Nat.chineseRemainder_lt_mul cop c z (Nat.two_pow_pos t).ne' (by decide)
  refine ⟨t, a.val, ht, by omega, hlt, h₃, fun n => ?_⟩
  dsimp only
  have form : 3*2^t*n+a.val = 2^t*(3*n+a.val/2^t)+c := by
    have h := Nat.mod_add_div a.val (2^t)
    rw [h₂] at h
    rw [Nat.mul_add]
    nlinarith
  have merged := meet (3*n+a.val/2^t)
  rw [← form] at merged
  refine ⟨?_, merged, labels_of_meeting merged⟩
  simpa only [Nat.mul_assoc, Nat.mul_add_mod_self_left] using h₃

end CollatzConjecture.AllGradeFloorPayment

#print axioms CollatzConjecture.AllGradeFloorPayment.paid_cylinder
#print axioms CollatzConjecture.AllGradeFloorPayment.paid_unit_ray
