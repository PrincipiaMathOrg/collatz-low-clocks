import Mathlib

/- Abstract peel recurrence (lean-f, delegate lean-3938cc443551).
   b_i odd, g_i >= 1, b_{j+1} + 3^j = 2^{g_{j+1}} * b_j.
   h_i := v2(b_i + 3^i) = padicValNat 2 (b_i + 3^i).
   (1) h_{j+1} = 1 iff g_{j+1} >= 2; if g_{j+1} = 1 then
       h_{j+1} = 1 + h_j.
   (2) If b_d is not divisible by 3 and peel holds below d, then
       b_i is not divisible by 3 for 1 <= i <= d.
   Abstract hypotheses only; no census claim, absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelRecurrence

def h (b : ℕ → ℕ) (i : ℕ) : ℕ := padicValNat 2 (b i + 3 ^ i)

theorem v2_two_mul {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 (2 * m) = 1 + padicValNat 2 m := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (by norm_num) hm,
    Nat.multiplicity_self (by norm_num)]

theorem v2_two_mul_odd {m : ℕ} (hm : Odd m) :
    padicValNat 2 (2 * m) = 1 := by
  obtain ⟨k, hk⟩ := hm
  have hndvd : ¬ 2 ∣ m := by
    rintro ⟨c, hc⟩
    omega
  have hz : padicValNat 2 m = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd
  rw [v2_two_mul (by omega), hz]

theorem key_identity {b g : ℕ → ℕ} {j : ℕ}
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j) :
    b (j + 1) + 3 ^ (j + 1) = 2 ^ g (j + 1) * b j + 2 * 3 ^ j := by
  have h3 : (3 : ℕ) ^ (j + 1) = 3 ^ j + 2 * 3 ^ j := by ring
  omega

theorem h_succ_of_g_eq_one {b g : ℕ → ℕ} {j : ℕ}
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hg : g (j + 1) = 1) :
    h b (j + 1) = 1 + h b j := by
  have hid : b (j + 1) + 3 ^ (j + 1) = 2 * (b j + 3 ^ j) := by
    have h3 : (3 : ℕ) ^ (j + 1) = 3 ^ j + 2 * 3 ^ j := by ring
    rw [hg] at hpeel
    simp at hpeel
    omega
  unfold h
  rw [hid, v2_two_mul (by positivity)]

theorem h_succ_eq_one_of_g_ge_two {b g : ℕ → ℕ} {j : ℕ}
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hg : 2 ≤ g (j + 1)) :
    h b (j + 1) = 1 := by
  have hpow : (2 : ℕ) ^ g (j + 1) = 2 * 2 ^ (g (j + 1) - 1) := by
    conv_lhs => rw [show g (j + 1) = (g (j + 1) - 1) + 1 by omega]
    rw [pow_succ']
  have hid : b (j + 1) + 3 ^ (j + 1)
      = 2 * (2 ^ (g (j + 1) - 1) * b j + 3 ^ j) := by
    have hk := key_identity hpeel
    rw [hpow] at hk
    linear_combination hk
  have hodd : Odd (2 ^ (g (j + 1) - 1) * b j + 3 ^ j) := by
    apply Even.add_odd _ (Odd.pow (by norm_num : Odd (3 : ℕ)))
    rw [even_iff_two_dvd]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  unfold h
  rw [hid, v2_two_mul_odd hodd]

theorem h_succ_eq_one_iff {b g : ℕ → ℕ} {j : ℕ}
    (hb : ∀ i, Odd (b i))
    (hg1 : 1 ≤ g (j + 1))
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j) :
    h b (j + 1) = 1 ↔ 2 ≤ g (j + 1) := by
  constructor
  · intro hh
    by_contra hcon
    push Not at hcon
    have hg : g (j + 1) = 1 := by omega
    rw [h_succ_of_g_eq_one hpeel hg] at hh
    have hpos : 1 ≤ h b j := by
      obtain ⟨k, hk⟩ := hb j
      have hodd3 : Odd (3 ^ j) := Odd.pow (by norm_num)
      obtain ⟨t, ht⟩ := hodd3
      have hsum : b j + 3 ^ j = 2 * (k + t + 1) := by omega
      unfold h
      rw [hsum, v2_two_mul (by omega)]
      omega
    omega
  · exact h_succ_eq_one_of_g_ge_two hpeel

theorem nonmult3_of_top {b g : ℕ → ℕ} {d : ℕ}
    (hpeel : ∀ j, j < d → b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hd : ¬ 3 ∣ b d) :
    ∀ i, 1 ≤ i → i ≤ d → ¬ 3 ∣ b i := by
  have aux : ∀ k i, 1 ≤ i → i + k = d → ¬ 3 ∣ b i := by
    intro k
    induction k with
    | zero =>
      intro i _ hik
      simp at hik
      rw [hik]
      exact hd
    | succ k ih =>
      intro i hi hik
      intro h3i
      have hilt : i < d := by omega
      have h3pow : 3 ∣ (3 : ℕ) ^ i := dvd_pow_self 3 (by omega)
      have h3next : 3 ∣ b (i + 1) := by
        have hp := hpeel i hilt
        have h3rhs : 3 ∣ 2 ^ g (i + 1) * b i :=
          Dvd.dvd.mul_left h3i _
        omega
      exact ih (i + 1) (by omega) (by omega) h3next
  intro i hi hid
  exact aux (d - i) i hi (by omega)

end Collatz.Community.Ledger.HPeelRecurrence
