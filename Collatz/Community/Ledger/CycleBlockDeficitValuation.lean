import Mathlib
import Collatz.Community.Ledger.CycleBlockDeficit

/-!
# Valuations of the block deficit (n-9915964eea)

`Def = ∑_{j<t} 3^(t-1-j) 2^(P_j) (2^(b_j-1) - 2)`, drops `b_j ≥ 2`.
* `σ` trailing drops equal to `2` give `3^σ ∣ Def`.
* If the first `ρ` drops are `2` and `b_ρ ≥ 3` (`ρ < t`), then `v₂(Def) = 2ρ + 1`.
-/

namespace CollatzConjecture.CycleBlockDeficit


open Finset

theorem P_two_prefix (b : ℕ → ℕ) {ρ : ℕ} (h : ∀ j < ρ, b j = 2) : P b ρ = 2 * ρ := by
  induction ρ with
  | zero => simp [P]
  | succ n ih =>
    have : P b (n + 1) = P b n + b n := sum_range_succ _ _
    rw [this, ih (fun j hj => h j (by omega)), h n (by omega)]; ring

theorem P_mono (b : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : P b i + ∑ k ∈ Ico i j, b k = P b j := by
  unfold P; exact sum_range_add_sum_Ico _ hij

theorem three_pow_dvd_Def (b : ℕ → ℕ) (t σ : ℕ) (hσ : ∀ j < t, t - σ ≤ j → b j = 2) :
    (3 : ℤ) ^ σ ∣ Def b t := by
  refine dvd_sum fun j hj => ?_
  have hj' := mem_range.1 hj
  by_cases h : t - σ ≤ j
  · rw [hσ j hj' h]; norm_num
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _) _

/-- `v₂(Def) = 2ρ + 1` when the first non-2 drop sits at index `ρ < t`. -/
theorem two_adic_Def (b : ℕ → ℕ) (t ρ : ℕ) (hρt : ρ < t) (hb : ∀ j < t, 2 ≤ b j)
    (hpre : ∀ j < ρ, b j = 2) (hρ : 3 ≤ b ρ) :
    (2 : ℤ) ^ (2 * ρ + 1) ∣ Def b t ∧ ¬ (2 : ℤ) ^ (2 * ρ + 2) ∣ Def b t := by
  -- split the sum at ρ
  have hsplit : Def b t = ∑ j ∈ range ρ, (3 : ℤ) ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 2)
      + 3 ^ (t - 1 - ρ) * 2 ^ P b ρ * (2 ^ (b ρ - 1) - 2)
      + ∑ j ∈ Ioo ρ t, (3 : ℤ) ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 2) := by
    unfold Def
    rw [← sum_range_succ, ← sum_range_add_sum_Ico _ (show ρ + 1 ≤ t by omega)]
    rfl
  have hzero : ∑ j ∈ range ρ, (3 : ℤ) ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 2) = 0 :=
    sum_eq_zero fun j hj => by rw [hpre j (mem_range.1 hj)]; norm_num
  -- the tail is divisible by 2^(2ρ+3+1)
  have htail : (2 : ℤ) ^ (2 * ρ + 2) ∣
      ∑ j ∈ Ioo ρ t, (3 : ℤ) ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 2) := by
    refine dvd_sum fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hj
    have hPj : 2 * ρ + 3 ≤ P b j := by
      have := P_mono b (show ρ + 1 ≤ j by omega)
      have h3 : P b (ρ + 1) = P b ρ + b ρ := sum_range_succ _ _
      rw [P_two_prefix b hpre] at h3
      omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _) _
  -- the ρ term is 2^(2ρ+1) times an odd number
  have hterm : 3 ^ (t - 1 - ρ) * 2 ^ P b ρ * (2 ^ (b ρ - 1) - 2) =
      (2 : ℤ) ^ (2 * ρ + 1) * (3 ^ (t - 1 - ρ) * (2 ^ (b ρ - 2) - 1)) := by
    rw [P_two_prefix b hpre]
    have e : (2 : ℤ) ^ (b ρ - 1) = 2 * 2 ^ (b ρ - 2) := by rw [← pow_succ']; congr 1; omega
    rw [e, pow_succ]; ring
  have hodd : Odd ((3 : ℤ) ^ (t - 1 - ρ) * (2 ^ (b ρ - 2) - 1)) := by
    refine Odd.mul (Odd.pow (by decide)) ?_
    have e : (2 : ℤ) ^ (b ρ - 2) = 2 * 2 ^ (b ρ - 3) := by rw [← pow_succ']; congr 1; omega
    rw [e]; exact ⟨2 ^ (b ρ - 3) - 1, by ring⟩
  rw [hsplit, hzero, zero_add, hterm]
  obtain ⟨c, hc⟩ := htail
  rw [hc]
  constructor
  · exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _)
  · intro hd
    have h2 : (2 : ℤ) ^ (2 * ρ + 2) ∣ 2 ^ (2 * ρ + 1) * (3 ^ (t - 1 - ρ) * (2 ^ (b ρ - 2) - 1)) :=
      (dvd_add_left (dvd_mul_right _ _)).1 hd
    rw [pow_succ, mul_dvd_mul_iff_left (by positivity)] at h2
    exact (Int.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

end CollatzConjecture.CycleBlockDeficit
