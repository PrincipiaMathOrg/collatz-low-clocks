import Collatz.Ledger.FiniteSyracuseKernel

/-!
# Transport of finite density along a Syracuse orbit

Keeping the physical branch at each step multiplies the contribution of the
initial density by the coefficient of the actual valuation word.
-/

namespace CollatzConjecture

open Function Erdos1135.Tao Erdos1135.ND.PositiveDensity

/-- The branch from an odd input contributes its full scaled weight. -/
theorem finiteSyracuseDensity_ge_syracuse_step {a : ℕ} (ha : Odd a) (q : ℕ) :
    (3 : ℝ) / (2 : ℝ) ^ syracuseExponent a * finiteSyracuseDensity q a ≤
      finiteSyracuseDensity (q + 1) (syracuse a) := by
  let e : ℕ+ := ⟨syracuseExponent a, syracuseExponent_pos_of_odd ha⟩
  have haff := two_pow_syracuseExponent_mul_syracuse a
  have hlegal : 3 ∣ 2 ^ (e : ℕ) * syracuse a - 1 := by
    refine ⟨a, ?_⟩
    change 2 ^ syracuseExponent a * syracuse a - 1 = 3 * a
    rw [haff]
    omega
  have hparent : ndSyracuseFullReversePredecessor (syracuse a) e = a := by
    change (2 ^ syracuseExponent a * syracuse a - 1) / 3 = a
    rw [haff]
    omega
  have h := finiteSyracuseDensity_ge_reverse_predecessor (syracuse_pos a) q e hlegal
  rw [hparent] at h
  dsimp only [e] at h
  exact h

/-- Iterating the physical branch transports the initial density with the
coefficient of the corresponding Syracuse valuation word. -/
theorem finiteSyracuseDensity_transport_along_iterate {a : ℕ} (ha : Odd a) (q k : ℕ) :
    ((3 : ℝ) ^ k / (2 : ℝ) ^ taoTupleWeight (syracuseValuationPNatList k a ha)) *
        finiteSyracuseDensity q a ≤ finiteSyracuseDensity (q + k) (syracuse^[k] a) := by
  induction k generalizing a q with
  | zero => simp [syracuseValuationPNatList, taoTupleWeight]
  | succ k ih =>
    let W := taoTupleWeight (syracuseValuationPNatList k (syracuse a) (syracuse_odd a))
    have hweight :
        taoTupleWeight (syracuseValuationPNatList (k + 1) a ha) = syracuseExponent a + W := rfl
    have hcoeff :
        (3 : ℝ) ^ (k + 1) / (2 : ℝ) ^ taoTupleWeight (syracuseValuationPNatList (k + 1) a ha) =
          ((3 : ℝ) ^ k / (2 : ℝ) ^ W) * ((3 : ℝ) / (2 : ℝ) ^ syracuseExponent a) := by
      rw [hweight, pow_add (2 : ℝ) (syracuseExponent a) W, pow_succ (3 : ℝ) k, div_mul_div_comm,
        mul_comm ((2 : ℝ) ^ syracuseExponent a) ((2 : ℝ) ^ W)]
    have hstep := finiteSyracuseDensity_ge_syracuse_step ha q
    have htail := ih (syracuse_odd a) (q + 1)
    rw [hcoeff, mul_assoc, iterate_succ_apply, show q + (k + 1) = (q + 1) + k by omega]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (3 : ℝ) ^ k / (2 : ℝ) ^ W)).trans htail

/-- Relative to height, the contribution retained at a single Syracuse step
is the initial normalized density times `3a / (3a + 1)`. -/
theorem finiteSyracuseDensity_normalized_ge_syracuse_step {a : ℕ} (ha : Odd a) (q : ℕ) :
    (3 * (a : ℝ) / (3 * (a : ℝ) + 1)) * (finiteSyracuseDensity q a / (a : ℝ)) ≤
      finiteSyracuseDensity (q + 1) (syracuse a) / (syracuse a : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hbR : (0 : ℝ) < syracuse a := by exact_mod_cast syracuse_pos a
  have haff : (2 : ℝ) ^ syracuseExponent a * (syracuse a : ℝ) = 3 * (a : ℝ) + 1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse a
  have hpow : (2 : ℝ) ^ syracuseExponent a ≠ 0 := by positivity
  have heq :
      (3 * (a : ℝ) / (3 * (a : ℝ) + 1)) * (finiteSyracuseDensity q a / (a : ℝ)) =
        ((3 : ℝ) / (2 : ℝ) ^ syracuseExponent a * finiteSyracuseDensity q a) / (syracuse a : ℝ) := by
    rw [← haff]
    field_simp [haR.ne', hbR.ne', hpow]
  rw [heq]
  exact div_le_div_of_nonneg_right (finiteSyracuseDensity_ge_syracuse_step ha q) hbR.le

end CollatzConjecture
