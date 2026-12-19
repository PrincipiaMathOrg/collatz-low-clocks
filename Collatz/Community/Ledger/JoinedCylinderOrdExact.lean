import Mathlib
import Collatz.Community.Ledger.JoinedCylinderConcrete

/-! JoinedCylinderOrdExact (lean-a, 2026-12-18, lean-35ce5d10a2a1).

Companion to landed JoinedCylinderConcrete (77b9d7a1, n-0e0b71f743):
the multiplicative order of 2 modulo 3^(k+1) is exactly 2*3^k, so the
phase-floor period ord = 2*3^(k-1) on lean-0105644e2c0d cannot be
reduced.  Embedding/theta at actual joined cylinders not claimed. -/

namespace CollatzConjecture.JoinedCylinderOrdExact

open CollatzConjecture.JoinedCylinderConcrete

/-- Divisors of `2 * 3^k`: either a divisor of `2`, or `3^(b+1)` /
`2 * 3^(b+1)` for some `b < k`. -/
theorem dvd_two_mul_pow_three (k o : ℕ) (h : o ∣ 2 * 3 ^ k) :
    o ∣ 2 ∨ ∃ b, b < k ∧ (o = 3 ^ (b + 1) ∨ o = 2 * 3 ^ (b + 1)) := by
  induction k generalizing o with
  | zero => exact Or.inl (by simpa using h)
  | succ k ih =>
    by_cases h3 : 3 ∣ o
    · obtain ⟨o', rfl⟩ := h3
      have h' : o' ∣ 2 * 3 ^ k := by
        have hmul : 3 * o' ∣ 3 * (2 * 3 ^ k) := by
          convert h using 1; ring
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hmul
      rcases ih o' h' with h2 | ⟨b, hb, hb2⟩
      · have ho' : o' = 1 ∨ o' = 2 := by
          have hle := Nat.le_of_dvd (by norm_num) h2
          interval_cases o' <;> simp_all
        rcases ho' with rfl | rfl
        · exact Or.inr ⟨0, Nat.succ_pos k, Or.inl (by norm_num)⟩
        · exact Or.inr ⟨0, Nat.succ_pos k, Or.inr (by norm_num)⟩
      · refine Or.inr ⟨b + 1, by omega, ?_⟩
        rcases hb2 with rfl | rfl
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
    · left
      have hcop : Nat.Coprime o (3 ^ (k + 1)) := by
        apply Nat.Coprime.pow_right
        exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3).symm
      exact hcop.dvd_of_dvd_mul_right h

/-- The order of `2` modulo `3^(k+1)` is exactly `2 * 3^k`. -/
theorem orderOf_two_mod_three_pow (k : ℕ)
    (hcop : Nat.Coprime 2 (3 ^ (k + 1))) :
    orderOf (ZMod.unitOfCoprime 2 hcop) = 2 * 3 ^ k := by
  haveI : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  set u := ZMod.unitOfCoprime 2 hcop with hu
  have hspec : (u : ZMod (3 ^ (k + 1))) = 2 :=
    ZMod.coe_unitOfCoprime 2 hcop
  have hpow : ∀ d : ℕ, u ^ d = 1 ↔ 2 ^ d ≡ 1 [MOD 3 ^ (k + 1)] := by
    intro d
    constructor
    · intro hd
      have hcast : ((2 ^ d : ℕ) : ZMod (3 ^ (k + 1)))
          = ((1 : ℕ) : ZMod (3 ^ (k + 1))) := by
        push_cast
        rw [← hspec, ← Units.val_pow_eq_pow_val, hd]
        simp
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    · intro hd
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, hspec]
      have hcast := (ZMod.natCast_eq_natCast_iff (2 ^ d) 1 (3 ^ (k + 1))).mpr hd
      push_cast at hcast
      exact hcast
  have ho_dvd : orderOf u ∣ 2 * 3 ^ k :=
    orderOf_dvd_iff_pow_eq_one.mpr ((hpow _).mpr (two_pow_ord_modEq k))
  have ho_not_pow : ¬ orderOf u ∣ 3 ^ k := by
    intro hd
    exact not_two_pow_odd_modEq k
      ((hpow _).mp (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hcontra : ∀ m : ℕ, orderOf u ∣ m →
      ¬ 2 ^ m ≡ 1 [MOD 3 ^ (k + 1)] → False := by
    intro m hm hnot
    exact hnot ((hpow _).mp (orderOf_dvd_iff_pow_eq_one.mp hm))
  have hnot_pred : 1 ≤ k → ¬ 2 ^ (2 * 3 ^ (k - 1)) ≡ 1 [MOD 3 ^ (k + 1)] := by
    intro hk
    have h := not_two_pow_ord_modEq_succ (k - 1)
    rwa [show k - 1 + 2 = k + 1 by omega] at h
  obtain ⟨o, ho_def⟩ : ∃ o, o = orderOf u := ⟨orderOf u, rfl⟩
  rw [← ho_def] at ho_dvd ho_not_pow hcontra ⊢
  rcases dvd_two_mul_pow_three k o ho_dvd with h2 | ⟨b, hb, hb2⟩
  · have ho : o = 1 ∨ o = 2 := by
      have hle := Nat.le_of_dvd (by norm_num) h2
      have ho0 : o ≠ 0 := by
        rintro rfl; simp at h2
      omega
    rcases ho with ho1 | ho2
    · exact (ho_not_pow (by rw [ho1]; exact one_dvd _)).elim
    · by_cases hk : k = 0
      · rw [ho2, hk]; norm_num
      · exact (hcontra (2 * 3 ^ (k - 1))
          (by rw [ho2]; exact Dvd.intro _ rfl) (hnot_pred (by omega))).elim
  · rcases hb2 with rfl | rfl
    · exact absurd (pow_dvd_pow 3 (by omega : b + 1 ≤ k)) ho_not_pow
    · by_cases hbk : b + 1 = k
      · rw [hbk]
      · have hk : 1 ≤ k := by omega
        have hdvd : 2 * 3 ^ (b + 1) ∣ 2 * 3 ^ (k - 1) :=
          Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega))
        exact (hcontra (2 * 3 ^ (k - 1)) hdvd (hnot_pred hk)).elim

end CollatzConjecture.JoinedCylinderOrdExact
