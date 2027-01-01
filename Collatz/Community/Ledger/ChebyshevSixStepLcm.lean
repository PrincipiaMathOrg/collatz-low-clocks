import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum

/-!
# Six-step Chebyshev LCM bound: `lcm(1..7·6^r) < 5000^(6^r)`

Strengthens the `4^n` bound on `Nat.lcmUpto n = (Finset.Icc 1 n).lcm id`
(definitionally equal to `ErichouLcmBound.lcmUpTo n`) via the six-step
multinomial recurrence:

* `dvd_step`: `Nat.lcmUpto (6 * t) ∣ Nat.lcmUpto t * ((6 * t).choose (3 * t) * (3 * t).choose t)`
  (via Kummer's carry count `Nat.factorization_choose`);
* `multinomial_le`: `(6 * t).choose (3 * t) * (3 * t).choose t ≤ 432 ^ t`;
* `lcmUpto_seven_mul_six_pow_lt`: `Nat.lcmUpto (7 * 6 ^ r) < 5000 ^ (6 ^ r)` for all `r : ℕ`,
  giving an effective exponential rate `(1/7) log 5000 ≈ 1.2167 < log 4 ≈ 1.3863`
  suitable for Beukers-type rational-integral bounds on linear forms in `log 2` and `log 3`.
-/

namespace CollatzConjecture.ChebyshevSixStepLcm

theorem dvd_lcmUpto {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk, hkn⟩)

private lemma mod_carry_of_lt_le_six_mul {t d : ℕ} (htd : t < d) (hd6 : d ≤ 6 * t) :
    d ≤ (3 * t) % d + (3 * t) % d ∨ d ≤ t % d + (2 * t) % d := by
  by_cases h3 : 3 * t < d
  · left
    rw [Nat.mod_eq_of_lt h3]
    omega
  · by_cases h2 : 2 * t < d
    · right
      rw [Nat.mod_eq_of_lt htd, Nat.mod_eq_of_lt h2]
      omega
    · by_cases h23 : 2 * d ≤ 3 * t
      · right
        have hmod2 : (2 * t) % d = 2 * t - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt htd, hmod2]
        omega
      · left
        have hmod3 : (3 * t) % d = 3 * t - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod3]
        omega

theorem dvd_step (t : ℕ) (ht : 0 < t) :
    Nat.lcmUpto (6 * t) ∣ Nat.lcmUpto t * ((6 * t).choose (3 * t) * (3 * t).choose t) := by
  have hL : Nat.lcmUpto (6 * t) ≠ 0 := Nat.lcmUpto_ne_zero _
  have hR1 : Nat.lcmUpto t ≠ 0 := Nat.lcmUpto_ne_zero _
  have hC1 : (6 * t).choose (3 * t) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hC2 : (3 * t).choose t ≠ 0 := Nat.choose_ne_zero (by omega)
  have hR : Nat.lcmUpto t * ((6 * t).choose (3 * t) * (3 * t).choose t) ≠ 0 :=
    mul_ne_zero hR1 (mul_ne_zero hC1 hC2)
  rw [← Nat.factorization_prime_le_iff_dvd hL hR]
  intro p hp
  rw [Nat.factorization_lcmUpto (6 * t) hp,
    Nat.factorization_mul hR1 (mul_ne_zero hC1 hC2),
    Nat.factorization_mul hC1 hC2,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_lcmUpto t hp]
  set b := Nat.log p (6 * t) + 1
  have hb6 : Nat.log p (6 * t) < b := Nat.lt_succ_self _
  have hb3 : Nat.log p (3 * t) < b := (Nat.log_mono_right (by omega)).trans_lt hb6
  have hf1 : ((6 * t).choose (3 * t)).factorization p =
      ((Finset.Ico 1 b).filter fun i => p ^ i ≤ (3 * t) % p ^ i + (3 * t) % p ^ i).card := by
    have h := Nat.factorization_choose (k := 3 * t) hp (by omega) hb6
    rwa [show 6 * t - 3 * t = 3 * t by omega] at h
  have hf2 : ((3 * t).choose t).factorization p =
      ((Finset.Ico 1 b).filter fun i => p ^ i ≤ t % p ^ i + (2 * t) % p ^ i).card := by
    have h := Nat.factorization_choose (k := t) hp (by omega) hb3
    rwa [show 3 * t - t = 2 * t by omega] at h
  set S1 := (Finset.Ico 1 b).filter fun i => p ^ i ≤ (3 * t) % p ^ i + (3 * t) % p ^ i
  set S2 := (Finset.Ico 1 b).filter fun i => p ^ i ≤ t % p ^ i + (2 * t) % p ^ i
  have hsub : Finset.Ico (Nat.log p t + 1) b ⊆ S1 ∪ S2 := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have htd : t < p ^ i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
    have hd6 : p ^ i ≤ 6 * t := Nat.pow_le_of_le_log (by omega) (by omega)
    have hi1b : i ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, hi.2⟩
    rcases mod_carry_of_lt_le_six_mul htd hd6 with hcarry | hcarry
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi1b, hcarry⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi1b, hcarry⟩)
  have hcard : (Finset.Ico (Nat.log p t + 1) b).card ≤ S1.card + S2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
  rw [Nat.card_Ico] at hcard
  have hlog : Nat.log p t ≤ Nat.log p (6 * t) := Nat.log_mono_right (by omega)
  rw [hf1, hf2]
  omega

theorem multinomial_le (t : ℕ) : (6 * t).choose (3 * t) * (3 * t).choose t ≤ 432 ^ t := by
  have h1 : 3 ^ (3 * t) * 3 ^ (3 * t) * (6 * t).choose (3 * t) ≤ 6 ^ (6 * t) := by
    have hpow := add_pow (3 : ℕ) 3 (6 * t)
    have hmem : 3 * t ∈ Finset.range (6 * t + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => 3 ^ m * 3 ^ (6 * t - m) * (6 * t).choose m)
      (fun _ _ => Nat.zero_le _) hmem
    rw [show 6 * t - 3 * t = 3 * t by omega] at hle
    exact hle.trans_eq (by simpa using hpow.symm)
  have h2 : 2 ^ (2 * t) * (3 * t).choose t ≤ 3 ^ (3 * t) := by
    have hpow := add_pow (2 : ℕ) 1 (3 * t)
    have hmem : 2 * t ∈ Finset.range (3 * t + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => 2 ^ m * 1 ^ (3 * t - m) * (3 * t).choose m)
      (fun _ _ => Nat.zero_le _) hmem
    have hsymm : (3 * t).choose (2 * t) = (3 * t).choose t := by
      rw [← Nat.choose_symm (show 2 * t ≤ 3 * t by omega), show 3 * t - 2 * t = t by omega]
    rw [one_pow, mul_one, hsymm] at hle
    exact hle.trans_eq (by simpa using hpow.symm)
  have hmul : 108 ^ t * ((6 * t).choose (3 * t) * (3 * t).choose t) ≤ 108 ^ t * 432 ^ t := by
    calc 108 ^ t * ((6 * t).choose (3 * t) * (3 * t).choose t)
        = (3 ^ (3 * t) * (6 * t).choose (3 * t)) * (2 ^ (2 * t) * (3 * t).choose t) := by
          have h108 : 108 ^ t = 3 ^ (3 * t) * 2 ^ (2 * t) := by
            rw [pow_mul, pow_mul, ← mul_pow]
            rfl
          rw [h108]
          ring
      _ ≤ (3 ^ (3 * t) * (6 * t).choose (3 * t)) * 3 ^ (3 * t) :=
          Nat.mul_le_mul_left _ h2
      _ = 3 ^ (3 * t) * 3 ^ (3 * t) * (6 * t).choose (3 * t) := by ring
      _ ≤ 6 ^ (6 * t) := h1
      _ = 108 ^ t * 432 ^ t := by
          rw [pow_mul, ← mul_pow]
          rfl
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma lcmUpto_seven_le : Nat.lcmUpto 7 ≤ 420 := by
  have hdvd : Nat.lcmUpto 7 ∣ 420 := by
    refine Finset.lcm_dvd fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Nat.le_of_dvd (by decide) hdvd

private lemma lcmUpto_seven_mul_six_pow_pow_five_lt (r : ℕ) :
    Nat.lcmUpto (7 * 6 ^ r) ^ 5 < 432 ^ (7 * 6 ^ r) := by
  induction r with
  | zero =>
    calc Nat.lcmUpto (7 * 6 ^ 0) ^ 5
        = Nat.lcmUpto 7 ^ 5 := by simp
      _ ≤ 420 ^ 5 := Nat.pow_le_pow_left lcmUpto_seven_le 5
      _ < 432 ^ 7 := by decide
      _ = 432 ^ (7 * 6 ^ 0) := by simp
  | succ r ih =>
    set t := 7 * 6 ^ r
    have ht : 0 < t := by positivity
    have h6t : 7 * 6 ^ (r + 1) = 6 * t := by
      dsimp only [t]
      ring
    rw [h6t]
    have hstep_dvd := dvd_step t ht
    have hpos : 0 < Nat.lcmUpto t * ((6 * t).choose (3 * t) * (3 * t).choose t) :=
      Nat.mul_pos (Nat.lcmUpto_pos t)
        (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    have hstep : Nat.lcmUpto (6 * t) ≤ Nat.lcmUpto t * 432 ^ t :=
      (Nat.le_of_dvd hpos hstep_dvd).trans (Nat.mul_le_mul_left _ (multinomial_le t))
    calc Nat.lcmUpto (6 * t) ^ 5
        ≤ (Nat.lcmUpto t * 432 ^ t) ^ 5 := Nat.pow_le_pow_left hstep 5
      _ = Nat.lcmUpto t ^ 5 * 432 ^ (5 * t) := by
          rw [mul_pow, ← pow_mul, mul_comm t 5]
      _ < 432 ^ t * 432 ^ (5 * t) :=
          Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ = 432 ^ (6 * t) := by
          rw [← pow_add, show t + 5 * t = 6 * t by omega]

theorem lcmUpto_seven_mul_six_pow_lt (r : ℕ) :
    Nat.lcmUpto (7 * 6 ^ r) < 5000 ^ (6 ^ r) := by
  have hpow : Nat.lcmUpto (7 * 6 ^ r) ^ 5 < (5000 ^ (6 ^ r)) ^ 5 := by
    calc Nat.lcmUpto (7 * 6 ^ r) ^ 5
        < 432 ^ (7 * 6 ^ r) := lcmUpto_seven_mul_six_pow_pow_five_lt r
      _ = (432 ^ 7) ^ (6 ^ r) := by rw [pow_mul]
      _ ≤ (5000 ^ 5) ^ (6 ^ r) := Nat.pow_le_pow_left (by decide) _
      _ = (5000 ^ (6 ^ r)) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm 5 (6 ^ r)]
  by_contra h
  exact Nat.not_le_of_gt hpow (Nat.pow_le_pow_left (Nat.le_of_not_lt h) 5)

end CollatzConjecture.ChebyshevSixStepLcm
