import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace CollatzConjecture
namespace Mod9BridgeValuation

/-- Syracuse bridge step from an odd licence value `c`: strip every factor
of two from `3c+1`.  The exponent `v` is `v₂(3c+1)` and `q` is odd. -/
def BridgeStep (c q : Nat) : Prop :=
  ∃ v : Nat, 3 * c + 1 = 2 ^ v * q ∧ q % 2 = 1

theorem exists_pow_mul_odd : ∀ n : Nat, 0 < n →
    ∃ v q : Nat, n = 2 ^ v * q ∧ q % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases hodd : n % 2 = 1
      · exact ⟨0, n, by simp, hodd⟩
      · have heven : n % 2 = 0 := by omega
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hmpos : 0 < m := by omega
        have hmlt : m < n := by omega
        obtain ⟨v, q, hmq, hq⟩ := ih m hmlt hmpos
        refine ⟨v + 1, q, ?_, hq⟩
        rw [hm, hmq, pow_succ', Nat.mul_assoc]

theorem exists_bridgeStep (c : Nat) : ∃ q, BridgeStep c q := by
  obtain ⟨v, q, h, hq⟩ := exists_pow_mul_odd (3 * c + 1) (by omega)
  exact ⟨q, v, h, hq⟩

theorem pow64_mod_nine (k : Nat) : (64 ^ k) % 9 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]

theorem pow_two_mod_nine (v : Nat) :
    (2 ^ v) % 9 = [1, 2, 4, 8, 7, 5].getD (v % 6) 0 := by
  obtain ⟨k, r, hr, hv⟩ : ∃ k r, r < 6 ∧ v = 6 * k + r :=
    ⟨v / 6, v % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have hvr : v % 6 = r := by omega
  rw [hv, pow_add]
  have h64 : (2 : Nat) ^ (6 * k) = 64 ^ k := by
    have : (2 : Nat) ^ (6 * k) = (2 ^ 6) ^ k := by rw [← pow_mul]
    rw [this]; norm_num
  have hmod6 : (6 * k + r) % 6 = r := by omega
  rw [h64, Nat.mul_mod, pow64_mod_nine, hmod6]
  interval_cases r <;> rfl

/-- Exact residue table for the Syracuse quotient when `c ≡ 1 [MOD 9]`
(the admissible licence class).  In particular the quotient lands at
`1 mod 9` iff `v₂(3c+1) ≡ 2 [MOD 6]`. -/
theorem quotient_mod_nine_of_c_mod_nine_one {c v q : Nat}
    (hc : c % 9 = 1) (h : 3 * c + 1 = 2 ^ v * q) :
    q % 9 = [4, 2, 1, 5, 7, 8].getD (v % 6) 0 := by
  have hmod : (2 ^ v * q) % 9 = 4 := by
    rw [← h]; omega
  rw [Nat.mul_mod, pow_two_mod_nine] at hmod
  have hq : q % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hv : v % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : v % 6 <;> simp_all <;> omega

theorem bridgeStep_mod_nine_one_iff {c q : Nat}
    (hc : c % 9 = 1) (hstep : BridgeStep c q) :
    q % 9 = 1 ↔ ∃ v, 3 * c + 1 = 2 ^ v * q ∧ v % 6 = 2 := by
  obtain ⟨v, h, -⟩ := hstep
  constructor
  · intro hq
    refine ⟨v, h, ?_⟩
    have := quotient_mod_nine_of_c_mod_nine_one hc h
    have hv : v % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h6 : v % 6 <;> simp_all
  · rintro ⟨v', h', hv'⟩
    have := quotient_mod_nine_of_c_mod_nine_one hc h'
    rw [hv'] at this
    exact this

/-- General odd-`c` form: with no admissibility assumption, the Syracuse
quotient is `1 mod 9` exactly for
`(c mod 3, v₂(3c+1) mod 6) ∈ {(0,0), (1,2), (2,4)}`.
Oddness of `c` is not needed for this residue criterion. -/
theorem quotient_mod_nine_one_iff {c v q : Nat}
    (h : 3 * c + 1 = 2 ^ v * q) :
    q % 9 = 1 ↔
      (c % 3 = 0 ∧ v % 6 = 0) ∨ (c % 3 = 1 ∧ v % 6 = 2) ∨
        (c % 3 = 2 ∧ v % 6 = 4) := by
  have hmod : (2 ^ v * q) % 9 = (3 * c + 1) % 9 := by rw [h]
  rw [Nat.mul_mod, pow_two_mod_nine] at hmod
  have hq : q % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have hv : v % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hc : c % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h6 : v % 6 <;> interval_cases h3 : c % 3 <;>
    simp_all <;> omega

/-- Terminology check: one ordinary shortcut step from `c ≡ 1 [MOD 9]`
always lands at `2 mod 9`; the `v₂ mod 6` criterion above is for the
full Syracuse step that strips all factors of two. -/
theorem shortcut_step_mod_nine {c : Nat} (hc : c % 9 = 1) (hodd : c % 2 = 1) :
    ((3 * c + 1) / 2) % 9 = 2 := by
  omega

end Mod9BridgeValuation
end CollatzConjecture
