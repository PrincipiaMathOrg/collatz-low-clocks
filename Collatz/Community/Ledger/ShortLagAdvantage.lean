import Collatz.Community.Ledger.CommonContinuation

/- The two rational slopes below have determinant one. They bound every
   strict gain improvement with lag up to 1538 without testing individual
   parity words or even individual lags. -/
namespace CollatzConjecture.ShortLagAdvantage
open CommonContinuation
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
noncomputable section

private theorem high : 1001*(3:ℝ)^306 ≤ 1000*2^485 := by norm_num
private theorem low : (2:ℝ)^1054 < 3^665 := by norm_num

theorem separation {d e : ℕ} (hd : d ≤ 1538) (hr : (3:ℝ)^e < 2^d) :
    1001*(3:ℝ)^e ≤ 1000*2^d := by
  have hor : 1054*e < d*665 := by
    have ha : (2:ℝ)^(1054*e) ≤ (3:ℝ)^(e*665) := by
      rw [Nat.mul_comm e,pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by positivity) low.le e
    have hb : (3:ℝ)^(e*665) < (2:ℝ)^(d*665) := by
      rw [pow_mul,pow_mul]
      exact pow_lt_pow_left₀ (n:=665) hr (by positivity) (by decide)
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (ha.trans_lt hb)
  let u := d*665 - 1054*e
  let v := d*306 - 485*e
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hv : 485*e ≤ d*306 := by omega
  have h1 : 485*u=d+1054*v := by dsimp [u,v]; omega
  have h2 : 306*u=e+665*v := by dsimp [u,v]; omega
  have hrat : (1001:ℝ)/1000 ≤ 2^485/3^306 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ 1000]
    exact high
  have hm : (1001:ℝ)/1000 ≤ (2^485/3^306)^u :=
    hrat.trans (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 1001/1000).trans hrat)
      (by omega))
  rw [div_pow,← pow_mul,← pow_mul,h1,h2,pow_add,pow_add,
    div_le_div_iff₀ (by norm_num) (by positivity)] at hm
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(3:ℝ)^(665*v))
  rw [mul_assoc]
  apply hm.trans
  rw [mul_comm _ (1000:ℝ),mul_assoc]
  gcongr
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) low.le _

private theorem elementary {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (1+u)^k * (1-k*u) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [show 0 ≤ (k:ℝ)*u^2 by positivity]

theorem linear_rate {n k : ℕ} (hn : 0<n) (hk : k ≤ n) :
    rate n ^ k ≤ 1+(k:ℝ)/(2*n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hk' : (k:ℝ)≤n := by exact_mod_cast hk
  have hp : (0:ℝ) < 1-k*(1/(3*(n:ℝ))) := by field_simp; linarith
  apply le_of_mul_le_mul_right _ hp
  apply (elementary (show (0:ℝ) ≤ 1/(3*(n:ℝ)) by positivity) k).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hk' (by positivity : (0:ℝ)≤k)]

theorem short_rate {n d : ℕ} (hn : 2^20 ≤ n) (hd : d ≤ 1538) :
    rate n ^ d < 1001/1000 := by
  have hn' : (1048576:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (d:ℝ) ≤ 1538 := by exact_mod_cast hd
  apply lt_of_le_of_lt (linear_rate (by omega : 0<n) (by omega : d≤n))
  have hp : (0:ℝ)<n := by linarith
  field_simp
  linarith

theorem shorter {n d k a : ℕ} (hn : 2^20 ≤ n) (hd : d ≤ 1538) (hp : 0<d)
    (hg : (3:ℝ)^k < 2^d*3^a) :
    (3:ℝ)^k * rate n ^ d < 2^d * 3^a := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left (short_rate hn hd) (by positivity : (0:ℝ)<3^k))
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num)]
  rcases le_total a k with h | h
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_comm] at hg
    have ha := lt_of_mul_lt_mul_right hg (by positivity : (0:ℝ)≤3^a)
    have hb := mul_le_mul_of_nonneg_right (separation hd ha) (by positivity : (0:ℝ)≤3^a)
    rw [pow_add]
    linarith only [hb]
  · have ha : (3:ℝ)^k ≤ 3^a := pow_le_pow_right₀ (by norm_num) h
    have hb : (2:ℝ) ≤ 2^d := le_self_pow₀ (by norm_num) hp.ne'
    have hc := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 3^a)
    linarith only [ha,hc,show (0:ℝ)≤3^a by positivity]

/-- For every prefix of a protected source, a visitor with any number
    of extra steps or at most 1538 fewer steps can never gain more. -/
theorem undiluted {n H y h m j : ℕ} (hn : 2^20 ≤ n)
    (hs : Survives n H y) (hh : h ≤ H) (hl : h ≤ j+1538)
    (hm : 0 < m) (he : shortcutStep^[h] y = shortcutStep^[j] m) :
    gain j m ≤ gain h y := by
  have hs' := (hs h hh m j hm he).1
  rcases le_or_gt h j with hle | hlt
  · simpa [Nat.sub_eq_zero_of_le hle] using hs'
  by_contra! hc
  let d := h-j
  have hd : h=j+d := by dsimp [d]; omega
  have hg : (3:ℝ)^shortcutOddCount h y < 2^d * 3^shortcutOddCount j m := by
    rw [gain_formula,gain_formula,div_lt_div_iff₀ (by positivity) (by positivity),
      show (2:ℝ)^h=2^d*2^j by rw [←pow_add,show d+j=h by omega],
      ← mul_assoc,mul_comm ((3:ℝ)^shortcutOddCount j m)] at hc
    exact lt_of_mul_lt_mul_right hc (by positivity : (0:ℝ)≤2^j)
  have hwin := shorter hn (by omega : d ≤ 1538) (by omega : 0<d) hg
  apply not_lt_of_ge hs'
  rw [gain_formula,gain_formula,div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by positivity),
      show (2:ℝ)^h=2^d*2^j by rw [←pow_add,show d+j=h by omega],
      ← mul_assoc,mul_comm ((3:ℝ)^shortcutOddCount j m)]
  exact mul_lt_mul_of_pos_right hwin (by positivity)

theorem protected_counts {n H y h m j : ℕ} (hn : 2^20 ≤ n)
    (hs : Survives n H y) (hh : h ≤ H) (hl : h ≤ j+1538)
    (hm : 0 < m) (he : shortcutStep^[h] y = shortcutStep^[j] m) :
    2^h * 3^shortcutOddCount j m ≤ (2:ℕ)^j * 3^shortcutOddCount h y := by
  have hu := undiluted hn hs hh hl hm he
  rw [gain_formula,gain_formula,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm,mul_comm ((3:ℝ)^shortcutOddCount h y)] at hu
  exact_mod_cast hu

theorem near {n H : ℕ} (hn : 0<n) (hno : ¬MeetsSmaller n) (hh : H≤n) :
    ∃ y, Linked n y ∧ n ≤ y ∧ 2*y ≤ 2*n + H ∧ Survives n H y := by
  obtain ⟨y,hy,hl,hu,hs⟩ := protected_source hn hno H
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he := (hu.trans (relative hn (self hn) hno _)).trans
    (mul_le_mul_of_nonneg_left (linear_rate hn hh) hn'.le)
  have final : (2:ℝ)*y ≤ 2*n+H := by
    field_simp at he
    linarith
  exact ⟨y,hy,hl,by exact_mod_cast final,hs⟩

/-- Only a short interval must be covered. No bound on the visitor's
    start or clock. The hypothesis permits repeated visits. -/
theorem by_gains {n H : ℕ} (hn : 2^20 ≤ n) (hh : H≤n)
    (cover : ∀ y : ℕ, n ≤ y → 2*y ≤ 2*n+H →
      ∃ h m j : ℕ, h ≤ H ∧ h ≤ j+1538 ∧ 0 < m ∧
        shortcutStep^[h] y = shortcutStep^[j] m ∧
        2^j * 3^shortcutOddCount h y < (2:ℕ)^h * 3^shortcutOddCount j m) :
    MeetsSmaller n := by
  by_contra hno
  obtain ⟨y,_,hl,hu,hs⟩ := near (by omega : 0<n) hno hh
  obtain ⟨h,m,j,hH,hj,hm,he,hg⟩ := cover y hl hu
  exact (not_lt_of_ge (protected_counts hn hs hH hj hm he)) hg

#print axioms protected_counts
#print axioms near
#print axioms by_gains
#print axioms separation
#print axioms linear_rate
end
end CollatzConjecture.ShortLagAdvantage
