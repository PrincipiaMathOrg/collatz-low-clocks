import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseOrders

/- [lean-i] BACKUP do-not-submit until queue slot frees.
Q(B) 4-phase parameter bounds (lean-a1ad7c370e95):
X=(1/2)^a, Y=(1/2)^g, U=(3/2)^d, V=(3/2)^e, t=(1/2)^e with
g>=e+2, e>=2, r=a+e; sharp c>=(2/3)(1-(1/2)^r) floors.
Abstract only; optimality/Q(B)/Collatz NOT established. -/

namespace SharpFourPhaseParams

theorem half_pow_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity

theorem half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem pow_antitone_of_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {n m : ℕ} (h : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ m * a ^ k ≤ a ^ m * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) (pow_nonneg ha0 m)
    _ = a ^ m := mul_one _

theorem half_pow_le_of_ge {n m : ℕ} (h : m ≤ n) :
    (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
  pow_antitone_of_le_one (by norm_num) (by norm_num) h

theorem three_half_pow_ge_one (n : ℕ) : 1 ≤ (3 / 2 : ℝ) ^ n :=
  one_le_pow₀ (by norm_num)

theorem three_half_pow_ge_of_ge {n m : ℕ} (h : m ≤ n) :
    (3 / 2 : ℝ) ^ m ≤ (3 / 2 : ℝ) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

theorem V_ge_e2 {e : ℕ} (he : 2 ≤ e) : 9 / 4 ≤ (3 / 2 : ℝ) ^ e := by
  have h := three_half_pow_ge_of_ge he
  norm_num at h ⊢
  linarith

theorem Y_le_g4 {g : ℕ} (hg : 4 ≤ g) : (1 / 2 : ℝ) ^ g ≤ 1 / 16 := by
  have h := half_pow_le_of_ge hg
  norm_num at h ⊢
  linarith

theorem Vt_le_e2 {e : ℕ} (he : 2 ≤ e) :
    (3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e ≤ 9 / 16 := by
  have hid : (3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e = (3 / 4 : ℝ) ^ e := by
    rw [← mul_pow]; norm_num
  rw [hid]
  have h : (3 / 4 : ℝ) ^ e ≤ (3 / 4 : ℝ) ^ 2 :=
    pow_antitone_of_le_one (by norm_num) (by norm_num) he
  norm_num at h ⊢
  linarith

theorem VY_le {e g : ℕ} (he : 2 ≤ e) (hg : e + 2 ≤ g) :
    (3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ g ≤ 9 / 64 := by
  have hsplit : (1 / 2 : ℝ) ^ g = (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ (g - e) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : (3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e ≤ 9 / 16 := Vt_le_e2 he
  have h2 : (1 / 2 : ℝ) ^ (g - e) ≤ 1 / 4 := by
    have h := half_pow_le_of_ge (m := 2) (n := g - e) (by omega)
    norm_num at h ⊢
    linarith
  have hpos : 0 ≤ (3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e := by positivity
  calc (3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ g
      = ((3 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e) * (1 / 2 : ℝ) ^ (g - e) := by
        rw [hsplit]; ring
    _ ≤ (9 / 16) * (1 / 4) :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 9 / 64 := by norm_num

theorem sharp_floor_r2 {c : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hc : (2 / 3) * (1 - (1 / 2 : ℝ) ^ r) ≤ c) : 1 / 2 ≤ c := by
  have h : (1 / 2 : ℝ) ^ r ≤ 1 / 4 := by
    have h' := half_pow_le_of_ge hr
    norm_num at h' ⊢
    linarith
  linarith

theorem sharp_floor_r3 {c : ℝ} {r : ℕ} (hr : 3 ≤ r)
    (hc : (2 / 3) * (1 - (1 / 2 : ℝ) ^ r) ≤ c) : 7 / 12 ≤ c := by
  have h : (1 / 2 : ℝ) ^ r ≤ 1 / 8 := by
    have h' := half_pow_le_of_ge hr
    norm_num at h' ⊢
    linarith
  linarith

end SharpFourPhaseParams
