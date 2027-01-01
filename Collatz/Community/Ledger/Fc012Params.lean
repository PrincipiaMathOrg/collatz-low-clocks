import Mathlib

/-! Fc012Params stage4+5 combined (one queue slot).
Parameter relations + sandwich assembly + lower-family params
for lean-0f0d6887cae1. E_peak/gap identification NOT established. -/

namespace Fc012Params

theorem V_ge {s : ℕ} (hs : 4 ≤ s) : 81 / 16 ≤ (3 / 2 : ℝ) ^ s := by
  have h : (3 / 2 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ s :=
    pow_le_pow_right₀ (by norm_num) hs
  norm_num at h ⊢
  linarith

theorem U_ge_one (t : ℕ) : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (t + 2) :=
  one_le_pow₀ (by norm_num)

theorem w_le {s delta : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ 1 / 256 := by
  have h : (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ (1 / 2 : ℝ) ^ 8 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h ⊢
  linarith

theorem Vw_le {s delta : ℕ} (hs : 4 ≤ s) (hd : 2 ≤ delta) :
    (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta) ≤ 81 / 4096 := by
  have heq : (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
      = (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 + delta) := by
    rw [show s + 2 + delta = s + (2 + delta) by omega, pow_add,
      ← mul_assoc, ← mul_pow, show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num]
  rw [heq]
  have h1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h2 : (1 / 2 : ℝ) ^ (2 + delta) ≤ (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 + delta)
      ≤ (3 / 4 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 4 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  norm_num at h3 ⊢
  linarith

theorem sandwich_of_bounds {S V : ℝ}
    (hlo : 5 / 8 - 4 / V ≤ S) (hhi : S ≤ 5 / 8 - 1 / V) :
    1 / V ≤ 5 / 8 - S ∧ 5 / 8 - S ≤ 4 / V := by
  constructor <;> linarith

end Fc012Params

namespace Fc012LowerParams

theorem U_eq (s : ℕ) : (3 / 2 : ℝ) ^ (2 * s + 2)
    = 9 / 4 * ((3 / 2 : ℝ) ^ s) ^ 2 := by
  rw [show 2 * s + 2 = s * 2 + 2 by omega, pow_add, pow_mul]
  ring

theorem c0_eq (s : ℕ) : 9 / 4 / (3 / 2 : ℝ) ^ (2 * s + 2)
    = 1 / ((3 / 2 : ℝ) ^ s) ^ 2 := by
  rw [U_eq]
  field_simp

theorem W_eq (s : ℕ) : (3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4)
    = 9 / 64 * (9 / 8 : ℝ) ^ s := by
  rw [U_eq, pow_add]
  have h1 : ((3 / 2 : ℝ) ^ s) ^ 2 * (1 / 2 : ℝ) ^ s = (9 / 8 : ℝ) ^ s := by
    rw [← pow_mul, show s * 2 = 2 * s by omega, pow_mul, ← mul_pow]
    norm_num
  have h2 : (9 / 4 * ((3 / 2 : ℝ) ^ s) ^ 2) * ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ 4)
      = 9 / 64 * (((3 / 2 : ℝ) ^ s) ^ 2 * (1 / 2 : ℝ) ^ s) := by ring
  rw [h2, h1]

theorem two_c0W_eq (s : ℕ) :
    2 * (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
        * ((3 / 2 : ℝ) ^ (2 * s + 2) * (1 / 2 : ℝ) ^ (s + 4))
      = 9 / 32 * (1 / 2 : ℝ) ^ s := by
  rw [W_eq]
  have hV2 : ((3 / 2 : ℝ) ^ s) ^ 2 = (9 / 4 : ℝ) ^ s := by
    rw [← pow_mul, show s * 2 = 2 * s by omega, pow_mul]
    norm_num
  rw [hV2]
  have h3 : (9 / 8 : ℝ) / (9 / 4) = 1 / 2 := by norm_num
  rw [show (2 : ℝ) * (1 / (9 / 4 : ℝ) ^ s) * (9 / 64 * (9 / 8 : ℝ) ^ s)
      = 9 / 32 * ((9 / 8 : ℝ) ^ s / (9 / 4 : ℝ) ^ s) by ring, ← div_pow, h3]

theorem twoW_ge {s : ℕ} (hs : 16 ≤ s) :
    183 / 100 ≤ 2 * (9 / 64 * (9 / 8 : ℝ) ^ s) := by
  have h : (9 / 8 : ℝ) ^ 16 ≤ (9 / 8 : ℝ) ^ s :=
    pow_le_pow_right₀ (by norm_num) hs
  norm_num at h ⊢
  linarith

theorem sixW_ge {s : ℕ} (hs : 16 ≤ s) :
    551 / 100 ≤ 6 * (9 / 64 * (9 / 8 : ℝ) ^ s) := by
  have h : (9 / 8 : ℝ) ^ 16 ≤ (9 / 8 : ℝ) ^ s :=
    pow_le_pow_right₀ (by norm_num) hs
  norm_num at h ⊢
  linarith

theorem c0_quarter_le {s : ℕ} (hs : 4 ≤ s) :
    (1 / ((3 / 2 : ℝ) ^ s) ^ 2) / 4 ≤ 5 / 100 / (3 / 2 : ℝ) ^ s := by
  have hV : (81 : ℝ) / 16 ≤ (3 / 2 : ℝ) ^ s := by
    have h : (3 / 2 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) hs
    norm_num at h ⊢
    linarith
  have hV0 : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have hcoef : 1 / (4 * (3 / 2 : ℝ) ^ s) ≤ 5 / 100 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (3 / 2 : ℝ) ^ s)]
    nlinarith
  have heq1 : (1 / ((3 / 2 : ℝ) ^ s) ^ 2) / 4
      = (1 / (4 * (3 / 2 : ℝ) ^ s)) * (1 / (3 / 2 : ℝ) ^ s) := by
    ring
  have heq2 : 5 / 100 / (3 / 2 : ℝ) ^ s
      = 5 / 100 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

end Fc012LowerParams

/-! Fc012LowerDeficit stage6: abstract deficit assembly for
lean-0f0d6887cae1 item (3) (thinking-k n-28e88f0e77 case bounds).
Gap formulas themselves are explicit hypotheses, NOT established. -/
namespace Fc012LowerDeficit

theorem gap_ge_of_deficit_le {gap V D : ℝ} (hV : 0 < V)
    (hgap : 5 / 8 - D ≤ gap) (hD : D ≤ 4 / V) :
    5 / 8 - 4 / V ≤ gap := by linarith

theorem deac_deficit_le {V c0 W xy : ℝ} (hV : 0 < V)
    (h1 : c0 / 4 ≤ 5 / 100 / V) (h2 : 2 * c0 * W ≤ 9 / 100 / V)
    (h3 : c0 / V ≤ 1 / 100 / V) (h4 : 4 * xy / V ≤ 2 / 100 / V) :
    1 / V + c0 * (1 / 4 + 2 * W + 1 / V) + 4 * xy / V ≤ 4 / V := by
  have h5 : c0 * (1 / 4 + 2 * W + 1 / V)
      = c0 / 4 + 2 * c0 * W + c0 / V := by ring
  rw [h5]
  have h6 : (0 : ℝ) < 1 / V := by positivity
  have h1' : c0 / 4 ≤ 5 / 100 * (1 / V) := by
    have e : 5 / 100 / V = 5 / 100 * (1 / V) := by ring
    rwa [e] at h1
  have h2' : 2 * c0 * W ≤ 9 / 100 * (1 / V) := by
    have e : 9 / 100 / V = 9 / 100 * (1 / V) := by ring
    rwa [e] at h2
  have h3' : c0 / V ≤ 1 / 100 * (1 / V) := by
    have e : 1 / 100 / V = 1 / 100 * (1 / V) := by ring
    rwa [e] at h3
  have h4' : 4 * xy / V ≤ 2 / 100 * (1 / V) := by
    have e : 2 / 100 / V = 2 / 100 * (1 / V) := by ring
    rwa [e] at h4
  have e4 : 4 / V = 4 * (1 / V) := by ring
  rw [e4]
  linarith

theorem acde_r_deficit_le {V c0 W w : ℝ} (hV : 0 < V)
    (h1 : c0 / 4 ≤ 5 / 100 / V) (h2 : c0 * W ≤ 5 / 100 / V)
    (h3 : 0 ≤ c0 * (w + 9 / 4)) :
    3 / V + c0 * (1 / 4 + W) - c0 * (w + 9 / 4) ≤ 4 / V := by
  have h5 : c0 * (1 / 4 + W) = c0 / 4 + c0 * W := by ring
  rw [h5]
  have h6 : (0 : ℝ) < 1 / V := by positivity
  have h1' : c0 / 4 ≤ 5 / 100 * (1 / V) := by
    have e : 5 / 100 / V = 5 / 100 * (1 / V) := by ring
    rwa [e] at h1
  have h2' : c0 * W ≤ 5 / 100 * (1 / V) := by
    have e : 5 / 100 / V = 5 / 100 * (1 / V) := by ring
    rwa [e] at h2
  have e3 : 3 / V = 3 * (1 / V) := by ring
  have e4 : 4 / V = 4 * (1 / V) := by ring
  rw [e3, e4]
  linarith

theorem eacd_deficit_le {V A c0 W P B : ℝ} (hV : 0 < V)
    (hA : A ≤ 29 / 10 / V) (h1 : c0 * (1 / 4 + W) ≤ 1 / 10 / V)
    (hP : 0 ≤ P) (hB : B ≤ 2 * W) (hW : 0 ≤ W) :
    1 / V + A + c0 * (1 / 4 + W) + B - P - 2 * W ≤ 4 / V := by
  have h6 : (0 : ℝ) < 1 / V := by positivity
  have hA' : A ≤ 29 / 10 * (1 / V) := by
    have e : 29 / 10 / V = 29 / 10 * (1 / V) := by ring
    rwa [e] at hA
  have h1' : c0 * (1 / 4 + W) ≤ 1 / 10 * (1 / V) := by
    have e : 1 / 10 / V = 1 / 10 * (1 / V) := by ring
    rwa [e] at h1
  have e4 : 4 / V = 4 * (1 / V) := by ring
  rw [e4]
  linarith

theorem eacd_deficit_le_weak {V A c0 W P B : ℝ} (hV : 0 < V)
    (hA : A ≤ 3 / V) (h1 : c0 * (1 / 4 + W) ≤ 1 / 10 / V)
    (hP : 0 ≤ P) (hB : B ≤ 2 * W) (hW : 0 ≤ W) :
    1 / V + A + c0 * (1 / 4 + W) + B - P - 2 * W ≤ 41 / 10 / V := by
  have h6 : (0 : ℝ) < 1 / V := by positivity
  have hA' : A ≤ 3 * (1 / V) := by
    have e : 3 / V = 3 * (1 / V) := by ring
    rwa [e] at hA
  have h1' : c0 * (1 / 4 + W) ≤ 1 / 10 * (1 / V) := by
    have e : 1 / 10 / V = 1 / 10 * (1 / V) := by ring
    rwa [e] at h1
  have e4 : 41 / 10 / V = 41 / 10 * (1 / V) := by ring
  rw [e4]
  linarith

end Fc012LowerDeficit
