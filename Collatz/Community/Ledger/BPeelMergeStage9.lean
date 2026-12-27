import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage2
import Collatz.Community.Ledger.BPeelMergeStage6

/-! [lean-i] lean-d9e43b7b3385 stage9 BACKUP do-not-submit until
stages2,6 landed: exact dyadic exponent 3 for `3^d - 1` when
`d = 2e` with `e` odd (the `d ≡ 2 mod 4` LTE case
`v2 (3^d - 1) = 2 + v2 d = 3`). Proof: `3^e ≡ 3 mod 8`, so
`3^e - 1 = 2 * odd` and `3^e + 1 = 4 * odd`, and
`3^(2e) - 1 = (3^e - 1) * (3^e + 1) = 8 * odd`. The general LTE
equality for `4 ∣ d` is NOT proved here. Abstract only; Gamma
NOT established by this file. mu0.52 paper+finite NOT Lean;
mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage9

open CollatzConjecture.BPeelMergeStage2
open CollatzConjecture.BPeelMergeStage6

theorem three_pow_odd_mod8 {d : ℕ} (hd : Odd d) :
    3 ^ d % 8 = 3 := by
  obtain ⟨j, rfl⟩ := hd
  rw [pow_succ, pow_mul]
  show (9 : ℕ) ^ j * 3 % 8 = 3
  have h9 : (9 : ℕ) ^ j % 8 = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [pow_succ]
        omega
  omega

/-- `d = 2e`, `e` odd: `3^d - 1 = 2^3 * m` with `m` odd, so by
stage2 uniqueness the dyadic exponent is exactly 3. -/
theorem three_pow_two_mul_odd_sub_one {e : ℕ} (he : Odd e) :
    ∃ m, Odd m ∧ 3 ^ (2 * e) - 1 = 2 ^ 3 * m := by
  have hmod8 := three_pow_odd_mod8 he
  have hmod4 := three_pow_odd_mod4 he
  have hpos : 0 < 3 ^ e := by positivity
  obtain ⟨q, hq⟩ : ∃ q, 3 ^ e = 8 * q + 3 := ⟨3 ^ e / 8, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, 3 ^ e - 1 = 2 * (2 * a + 1) :=
    ⟨2 * q, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, 3 ^ e + 1 = 4 * (2 * b + 1) :=
    ⟨q, by omega⟩
  refine ⟨(2 * a + 1) * (2 * b + 1), Odd.mul ⟨a, rfl⟩ ⟨b, rfl⟩, ?_⟩
  have hfact : (3 ^ e - 1) * (3 ^ e + 1) = 3 ^ (2 * e) - 1 := by
    obtain ⟨y, hy⟩ : ∃ y, 3 ^ e = y + 1 := ⟨3 ^ e - 1, by omega⟩
    rw [hy]
    have hsq : (y + 1) ^ 2 = 3 ^ (2 * e) := by
      rw [← hy, ← pow_mul, mul_comm]
    have hexp : (y + 1) ^ 2 = y * (y + 2) + 1 := by ring
    have hL : (y + 1 - 1) * (y + 1 + 1) = y * (y + 2) := by
      rw [Nat.add_sub_cancel]
    omega
  rw [← hfact, ha, hb]
  ring

theorem three_pow_two_mul_odd_dyadic_exp {e k m : ℕ} (he : Odd e)
    (hm : Odd m) (h : 3 ^ (2 * e) - 1 = 2 ^ k * m) : k = 3 := by
  obtain ⟨m', hm', h'⟩ := three_pow_two_mul_odd_sub_one he
  have hEq : 2 ^ k * m = 2 ^ 3 * m' := by rw [← h, h']
  exact (dyadic_unique hm hm' hEq).1

theorem not_sixteen_dvd_three_pow_two_mul_odd {e : ℕ} (he : Odd e) :
    ¬ 16 ∣ 3 ^ (2 * e) - 1 := by
  obtain ⟨m, hm, h⟩ := three_pow_two_mul_odd_sub_one he
  obtain ⟨u, hu⟩ := hm
  rintro ⟨c, hc⟩
  omega

end CollatzConjecture.BPeelMergeStage9
