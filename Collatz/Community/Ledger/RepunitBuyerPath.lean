import Collatz.Ledger.MixedResiduesMore

/-! Exact buyer path of the repunit `Z_n = 3^n - 1` at fixed valuation `h`
(`lean-0f65fceda2d5`, source `n-16bf817f88`, "Signed rational control and actual q classes").

If `1 ≤ h`, `h + 3 ≤ J` and `2^J ∣ 9·3^n + 2^(h+2) - 3`, then the first `J` shortcut steps of
`Z_n` are: one even, one odd, `h` even, one odd and `J - h - 3` even. In particular
`2^J T^J(Z_n) = 3^(n+2) + 2^(h+2) - 3`, i.e. affine error `E_h = 2^(h+2) - 3`, and
`ν₂(3^(n+1) - 1) = h + 2`. -/

namespace CollatzConjecture.RepunitBuyerPath
open Function

local notation "T" => shortcutStep

lemma step_double (y : ℕ) : T (2 * y) = y := by
  show (if Even (2 * y) then 2 * y / 2 else (3 * (2 * y) + 1) / 2) = y
  rw [if_pos (even_two_mul y)]; omega

lemma step_odd (y : ℕ) : T (2 * y + 1) = 3 * y + 2 := by
  have h : ¬ Even (2 * y + 1) := Nat.not_even_iff_odd.mpr ⟨y, rfl⟩
  show (if Even (2 * y + 1) then (2 * y + 1) / 2 else (3 * (2 * y + 1) + 1) / 2) = 3 * y + 2
  rw [if_neg h]; omega

lemma div_iter (k y : ℕ) : T^[k] (2 ^ k * y) = y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, step_double, ih]

/-- The buyer path: exact endpoint at clock `J`. -/
theorem buyer_path {h J n : ℕ} (hh : 1 ≤ h) (hJ : h + 3 ≤ J)
    (hc : 2 ^ J ∣ 9 * 3 ^ n + 2 ^ (h + 2) - 3) :
    2 ^ J * T^[J] (3 ^ n - 1) = 9 * 3 ^ n + 2 ^ (h + 2) - 3 ∧
      ∃ w, 3 ^ (n + 1) - 1 = 2 ^ (h + 2) * w ∧ Odd w := by
  obtain ⟨K, rfl⟩ : ∃ K, J = K + h + 3 := ⟨J - h - 3, by omega⟩
  obtain ⟨N, hN⟩ := hc
  have e1 : 2 ^ (h + 2) = 2 ^ h * 4 := by rw [pow_add]; norm_num
  have e2 : 2 ^ (K + h + 3) = 2 ^ h * (8 * 2 ^ K) := by rw [pow_add, pow_add]; ring
  rw [e1, e2] at hN
  have hX : 3 ^ n % 8 = 3 := by
    obtain ⟨p, hp⟩ : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega)
    have h1 : 9 * 3 ^ n + 2 * p * 4 - 3 = 8 * (2 * p * 2 ^ K * N) := by
      rw [← hp, hN]; ring
    have hX1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    generalize 3 ^ n = X at h1 hX1 ⊢
    generalize 2 * p * 2 ^ K * N = Q at h1
    omega
  obtain ⟨u, hu⟩ : ∃ u, 3 ^ n = 4 * u + 3 := ⟨3 ^ n / 4, by omega⟩
  have hL : 3 * (3 * u + 2) + 2 ^ h = 2 ^ h * (2 * 2 ^ K * N) := by
    have h1 : 4 * (3 * (3 * u + 2) + 2 ^ h) = 4 * (2 ^ h * (2 * 2 ^ K * N)) := by
      rw [show 4 * (3 * (3 * u + 2) + 2 ^ h) = 9 * 3 ^ n + 2 ^ h * 4 - 3 by rw [hu]; omega, hN]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  have hpos : 1 ≤ 2 * 2 ^ K * N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, mul_zero, mul_zero] at hL; have := Nat.one_le_two_pow (n := h); omega
    · have := Nat.one_le_two_pow (n := K); nlinarith
  obtain ⟨L, hLdef⟩ : ∃ L, 2 * 2 ^ K * N = L + 1 := ⟨2 * 2 ^ K * N - 1, by omega⟩
  have h3 : 3 * (3 * u + 2) = 2 ^ h * L := by
    have h4 : 3 * (3 * u + 2) + 2 ^ h = 2 ^ h * L + 2 ^ h := by rw [hL, hLdef]; ring
    exact Nat.add_right_cancel h4
  have hdvd : 3 ∣ L := by
    have : 3 ∣ 2 ^ h * L := ⟨3 * u + 2, h3.symm⟩
    exact (Nat.Coprime.pow_left h (by norm_num : Nat.Coprime 2 3)).symm.dvd_of_dvd_mul_left this
  obtain ⟨w, rfl⟩ := hdvd
  have hw : 3 * u + 2 = 2 ^ h * w := by
    have h1 : 3 * (3 * u + 2) = 3 * (2 ^ h * w) := by rw [h3]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  have hwodd : w % 2 = 1 := by
    have h1 : 2 * (2 ^ K * N) = 3 * w + 1 := by rw [← hLdef]; ring
    generalize 2 ^ K * N = Q at h1
    omega
  obtain ⟨v, rfl⟩ : ∃ v, w = 2 * v + 1 := ⟨w / 2, by omega⟩
  have hv : 3 * v + 2 = 2 ^ K * N := by
    have h1 : 2 * (2 ^ K * N) = 3 * (2 * v + 1) + 1 := by rw [← hLdef]; ring
    generalize 2 ^ K * N = Q at h1 ⊢
    omega
  refine ⟨?_, 2 * v + 1, ?_, ⟨v, rfl⟩⟩
  · have path : T^[K + h + 3] (3 ^ n - 1) = N := by
      rw [show K + h + 3 = K + 1 + h + 1 + 1 by omega, iterate_add_apply, iterate_add_apply,
        iterate_add_apply, iterate_add_apply, iterate_one,
        show 3 ^ n - 1 = 2 * (2 * u + 1) by omega, step_double, step_odd, hw, div_iter, step_odd,
        hv, div_iter]
    rw [path, e2, e1, hN]
  · rw [pow_succ, hu, e1]
    rw [show (4 * u + 3) * 3 - 1 = 4 * (3 * u + 2) by omega, hw]; ring

end CollatzConjecture.RepunitBuyerPath
