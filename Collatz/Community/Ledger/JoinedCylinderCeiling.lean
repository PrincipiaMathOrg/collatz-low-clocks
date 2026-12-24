import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Joined-cylinder ceiling (lean-0105644e2c0d).
   Classification n-0b16f3c3b0; source note n-51c9732efe
   (tcejvan19, bounded-gaps race).

   Plain significance: in the bounded-gaps embedding mechanism,
   the drop slope `theta` and the cylinder embedding constant
   `C_cyl` cannot have product below `32/9`, so parameter tuning
   inside that mechanism cannot reach `theta * C < 1`.  This file
   formalizes the abstract arithmetic core: the numeric bound
   `32 * 3^k <= 9 * 2^(2*3^(k-1)-1)` for `k >= 2` (equality at
   `k = 2`), and its composition with an explicit phase floor
   `C_cyl >= 2^f * 2^(ord-1) / 3^k`, `ord = 2*3^(k-1)`, a theta
   lower bound `1/L' <= theta`, and `L' < 2^f`.  The embedding,
   the phase floor at actual cylinders, the theta bound, and
   `k >= 2` at actual joined cylinders (adjacent-pair argument)
   are explicit hypotheses here; instantiating them at landed
   definitions remains separate.  No callback is discharged. -/
namespace JoinedCylinderCeiling

/-- Odd count at least two, from positivity and exclusion of
    `k = 1` (the adjacent-pair contradiction at actual joined
    cylinders is an explicit hypothesis). -/
theorem k_ge_two {k : Nat} (hkpos : 0 < k) (hk1 : k ≠ 1) :
    2 ≤ k := by omega

/-- Numeric core, induction form: for `k = 2 + n`,
    `32 * 3^k <= 9 * 2^(2*3^(k-1)-1)`. -/
theorem numeric_aux : ∀ n : Nat,
    32 * 3 ^ (2 + n) ≤ 9 * 2 ^ (2 * 3 ^ (1 + n) - 1) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hexp : 2 * 3 ^ (1 + (n + 1)) - 1
        = (2 * 3 ^ (1 + n) - 1) + 4 * 3 ^ (1 + n) := by
      have h3 : 3 ^ (1 + (n + 1)) = 3 * 3 ^ (1 + n) := by
        rw [show 1 + (n + 1) = (1 + n) + 1 by omega, pow_succ]
        ring
      have hpos : 0 < 3 ^ (1 + n) := Nat.pow_pos (by decide)
      omega
    have hfactor : 16 ≤ 2 ^ (4 * 3 ^ (1 + n)) := by
      have h4 : 4 ≤ 4 * 3 ^ (1 + n) := by
        have hpos : 0 < 3 ^ (1 + n) := Nat.pow_pos (by decide)
        omega
      calc (16 : Nat) = 2 ^ 4 := by decide
        _ ≤ 2 ^ (4 * 3 ^ (1 + n)) :=
          Nat.pow_le_pow_right (by decide) h4
    have hleft : 32 * 3 ^ (2 + (n + 1)) = 3 * (32 * 3 ^ (2 + n)) := by
      rw [show 2 + (n + 1) = (2 + n) + 1 by omega, pow_succ]
      ring
    have hright : 9 * 2 ^ (2 * 3 ^ (1 + (n + 1)) - 1)
        = (9 * 2 ^ (2 * 3 ^ (1 + n) - 1)) * 2 ^ (4 * 3 ^ (1 + n)) := by
      rw [hexp, pow_add]
      ring
    rw [hleft, hright]
    calc 3 * (32 * 3 ^ (2 + n))
        ≤ 3 * (9 * 2 ^ (2 * 3 ^ (1 + n) - 1)) :=
          Nat.mul_le_mul_left 3 ih
      _ ≤ 16 * (9 * 2 ^ (2 * 3 ^ (1 + n) - 1)) := by
          apply Nat.mul_le_mul_right
          decide
      _ ≤ (9 * 2 ^ (2 * 3 ^ (1 + n) - 1)) * 2 ^ (4 * 3 ^ (1 + n)) := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ hfactor

/-- Numeric core: `32 * 3^k <= 9 * 2^(2*3^(k-1)-1)` for `k >= 2`,
    i.e. `32/9 <= 2^(2*3^(k-1)-1) / 3^k` cross-multiplied.
    Equality holds at `k = 2`. -/
theorem numeric_bound {k : Nat} (hk : 2 ≤ k) :
    32 * 3 ^ k ≤ 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 + n := ⟨k - 2, by omega⟩
  have h := numeric_aux n
  rwa [show 2 + n - 1 = 1 + n by omega]

/-- Equality case `k = 2`: the constant `32/9` is sharp for the
    numeric bound. -/
theorem numeric_eq_two :
    32 * 3 ^ 2 = 9 * 2 ^ (2 * 3 ^ (2 - 1) - 1) := by decide

/-- Phase-floor composition.  With `ord = 2*3^(k-1)`, an explicit
    phase floor `2^f * 2^(ord-1) / 3^k <= C_cyl`, a theta bound
    `1/L' <= theta`, and `0 < L' < 2^f`, the product satisfies
    `32/9 <= theta * C_cyl`.  All mechanism-specific inputs are
    explicit hypotheses. -/
theorem theta_mul_C_ge {k f L' : Nat} {theta C_cyl : Rat}
    (hk : 2 ≤ k) (hL : 0 < L') (hf : L' < 2 ^ f)
    (htheta : (1 : Rat) / L' ≤ theta)
    (hC : (2 ^ f : Rat) * 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k ≤ C_cyl) :
    (32 : Rat) / 9 ≤ theta * C_cyl := by
  have hLrat : (0 : Rat) < L' := by exact_mod_cast hL
  have hpow_pos : (0 : Rat) < 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k :=
    div_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have htheta_nonneg : (0 : Rat) ≤ theta :=
    le_trans (div_nonneg zero_le_one (le_of_lt hLrat)) htheta
  have hphase_nonneg : (0 : Rat)
      ≤ (2 ^ f : Rat) * 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k :=
    div_nonneg
      (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
      (pow_nonneg (by norm_num) _)
  have hnum : (32 : Rat) / 9
      ≤ 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k := by
    rw [div_le_div_iff₀ (by norm_num) (pow_pos (by norm_num) _)]
    have h := numeric_bound hk
    have hcast : ((32 * 3 ^ k : Nat) : Rat)
        ≤ ((9 * 2 ^ (2 * 3 ^ (k - 1) - 1) : Nat) : Rat) := by
      exact_mod_cast h
    push_cast at hcast
    linarith [hcast]
  have hstep : 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k
      ≤ theta * C_cyl := by
    calc 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k
        = (1 / (L' : Rat))
            * ((L' : Rat) * (2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k)) := by
          rw [one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hLrat),
            one_mul]
      _ ≤ (1 / (L' : Rat))
            * ((2 ^ f : Rat) * (2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (le_of_lt hLrat))
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hpow_pos)
          exact_mod_cast le_of_lt hf
      _ = (1 / (L' : Rat))
            * ((2 ^ f : Rat) * 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k) := by
          ring
      _ ≤ theta * C_cyl :=
          mul_le_mul htheta hC hphase_nonneg htheta_nonneg
  exact le_trans hnum hstep

/-- Strict form matching the source statement: under the same
    explicit hypotheses, `1 < theta * C_cyl`; in particular
    `theta * C_cyl < 1` is impossible in this mechanism. -/
theorem one_lt_theta_mul_C {k f L' : Nat} {theta C_cyl : Rat}
    (hk : 2 ≤ k) (hL : 0 < L') (hf : L' < 2 ^ f)
    (htheta : (1 : Rat) / L' ≤ theta)
    (hC : (2 ^ f : Rat) * 2 ^ (2 * 3 ^ (k - 1) - 1) / 3 ^ k ≤ C_cyl) :
    1 < theta * C_cyl := by
  have h := theta_mul_C_ge hk hL hf htheta hC
  norm_num at h ⊢
  linarith [h]

end JoinedCylinderCeiling

#print axioms JoinedCylinderCeiling.k_ge_two
#print axioms JoinedCylinderCeiling.numeric_bound
#print axioms JoinedCylinderCeiling.theta_mul_C_ge
#print axioms JoinedCylinderCeiling.one_lt_theta_mul_C
