import Collatz.Ledger.OddSevenStrip

/-! # Transport of the bounded discrepancy at one odd inverse step -/

namespace CollatzConjecture.OddSeven

set_option maxHeartbeats 6000000

theorem small_pow {j : ℤ} (hj : j < 0) : (2:ℚ)^j ≤ 1/2 := by
  have h : (2:ℚ)^j ≤ (2:ℚ)^(-1:ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  norm_num at h ⊢
  linarith

theorem coeff_lt {l : ℤ} {t T : ℚ} {e : ℕ}
    (h : (l:ℚ) < 64*t) (ht : 3*T = 1 + (2:ℚ)^e*t) (hi : T < 7) :
    64+(2:ℤ)^e*l < 1344 := by
  have u := mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℚ)^e)
  have v : 64+(2:ℚ)^e*l < 1344 := by linarith
  exact_mod_cast v

theorem cone {m j : ℤ} {y x Y X e : ℕ} {t T : ℚ}
    (s : Strip m (gap m y x) t) (he : 0 < e) (h4 : e ≤ 4)
    (a : 3 * gap j Y X = (2:ℚ)^e * gap m y x + (2:ℚ)^j - 1)
    (ht : 3*T = 1 + (2:ℚ)^e*t) (hi : T < 7) (hj : j < 0) :
    gap j Y X < 2*T := by
  have bound := small_pow hj
  rcases s.2 with ⟨_,h⟩ | ⟨d,l,hr,hd,hl⟩
  · have u := mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℚ)^e)
    linarith
  rw [hd] at a
  have p := step_out hr he h4 (coeff_lt hl ht hi) (outward_residue hj a)
  have v : 64*(2*(2:ℚ)^e*d-1)≤4*(64+(2:ℚ)^e*l) := by exact_mod_cast p
  have u := mul_lt_mul_of_pos_left hl (by positivity : 0 < (2:ℚ)^e)
  linarith

theorem finite {m : ℤ} {j y x Y X e : ℕ} {t T : ℚ}
    (s : Strip m (gap m y x) t) (he : 0 < e) (h4 : e ≤ 4)
    (hlo : 1 < t) (hhi : t < 7) (hx : Odd x)
    (hY : Odd Y) (hX : Odd X)
    (a : 3 * gap j Y X = (2:ℚ)^e * gap m y x + (2:ℚ)^j - 1)
    (ht : 3*T = 1 + (2:ℚ)^e*t) (hi : T < 7)
    (hj : (j:ℤ) < m + e) (htop : (2:ℚ)^j-gap j Y X < T) :
    ∃ b l : ℤ, ((j:ℤ),b,l) ∈ rows ∧ gap j Y X = b ∧ (l:ℚ) < 64*T := by
  obtain ⟨q,l,hc,hq,hl⟩ := s.encode (by omega) hx hlo hhi
  obtain ⟨d,hd,hmod⟩ := gap_congr hY hX
  rw [hd] at a htop
  have hq' := congrArg (fun z : ℚ => 2^e*z) hq
  -- The eighths in the entry encode all three possible negative exponents.
  have hn : (2:ℚ)^e*q+8*(2^j-1)=24*d := by linarith
  have hn' : (2:ℤ)^e*q+8*(2^j-1)=24*d := by exact_mod_cast hn
  have hseven : (2:ℤ)^j-d < 7 := by exact_mod_cast htop.trans hi
  obtain ⟨v,hv,hb⟩ := step_check hc he h4 hj (coeff_lt hl ht hi) hn' hmod hseven
  refine ⟨d,v,hv,hd,?_⟩
  rcases hb with hb | hb
  · have b : 3*(v:ℚ) ≤ 64+(2:ℚ)^e*l := by exact_mod_cast hb
    have u := mul_lt_mul_of_pos_left hl (by positivity : 0 < (2:ℚ)^e)
    linarith
  · have b : (v:ℚ) ≤ 64*((2:ℚ)^j-d) := by exact_mod_cast hb
    linarith

theorem step {m : ℤ} {y x Y X e p : ℕ} {t T : ℚ}
    (s : Strip m (gap m y x) t)
    (hlo : 1 < t) (hhi : t < 7) (ht : 3*T = 1 + (2:ℚ)^e*t) (hi : T < 7)
    (he : 0 < e) (hp : 0 < p)
    (hx : Odd x) (hY : Odd Y) (hX : Odd X)
    (hyx : 3*Y+1 = 2^e*y) (hxx : 3*X+1 = 2^p*x) :
    Strip (m+e-p) (gap (m+e-p) Y X) T := by
  have h4 : e ≤ 4 := by
    by_contra! hb
    have u : (2:ℚ)^5 ≤ 2^e := pow_le_pow_right₀ (by norm_num) hb
    have v := mul_lt_mul_of_pos_left hlo (by positivity : 0 < (2:ℚ)^e)
    linarith
  let j : ℤ := m+e-p
  have hj : j < m + e := by dsimp [j]; omega
  have a : 3 * gap j Y X = (2:ℚ)^e * gap m y x + (2:ℚ)^j - 1 :=
    gap_step hyx hxx
  have u : (2:ℚ)^j * 2 ≤ 2^m * (2:ℚ)^e := by
    calc
      _ = (2:ℚ)^(j+1) := by rw [zpow_add₀ (by norm_num : (2:ℚ)≠0), zpow_one]
      _ ≤ (2:ℚ)^(m+e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [zpow_add₀ (by norm_num : (2:ℚ)≠0), zpow_natCast]
  have top : (2:ℚ)^j-gap j Y X < T := by
    have v := mul_lt_mul_of_pos_left s.1 (by positivity : 0 < (2:ℚ)^e)
    linarith
  refine ⟨top,?_⟩
  change (j < 0 ∧ gap j Y X < 2*T) ∨
      ∃ b l : ℤ, (j,b,l) ∈ rows ∧ gap j Y X = b ∧ (l:ℚ) < 64*T
  by_cases hj0 : j < 0
  · exact Or.inl ⟨hj0,cone s he h4 a ht hi hj0⟩
  right
  have eq : j = (j.toNat:ℤ) := by omega
  rw [eq] at a top hj ⊢
  rw [zpow_natCast] at a top
  exact finite s he h4 hlo hhi hx hY hX a ht hi hj top

#print axioms cone
#print axioms finite
#print axioms step

end CollatzConjecture.OddSeven
