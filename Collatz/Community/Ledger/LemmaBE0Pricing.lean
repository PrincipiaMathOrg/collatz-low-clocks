import Mathlib

namespace LemmaBE0Pricing

/-- Word constant `C(w) = ∑_{j<k} 3^(k-1-j) 2^(p j)` for odd positions `p`. -/
def wordC (k : ℕ) (p : ℕ → ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * (2 : ℤ) ^ (p j)

theorem wordC_succ (k : ℕ) (p : ℕ → ℕ) :
    wordC (k + 1) p = 3 * wordC k p + (2 : ℤ) ^ (p k) := by
  unfold wordC
  rw [Finset.sum_range_succ]
  have h : ∀ j ∈ Finset.range k,
      (3 : ℤ) ^ (k + 1 - 1 - j) * (2 : ℤ) ^ (p j)
        = 3 * ((3 : ℤ) ^ (k - 1 - j) * (2 : ℤ) ^ (p j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  simp

/-- Geometric lower bound: positions `p j ≥ e0 + j` give
`C ≥ 2^e0 (3^k - 2^k)`. -/
theorem wordC_lower (k e0 : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j < k, e0 + j ≤ p j) :
    (2 : ℤ) ^ e0 * ((3 : ℤ) ^ k - (2 : ℤ) ^ k) ≤ wordC k p := by
  induction k with
  | zero => simp [wordC]
  | succ k ih =>
    have ih' := ih (fun j hj => hp j (by omega))
    have hpk : (2 : ℤ) ^ (e0 + k) ≤ (2 : ℤ) ^ (p k) := by
      apply pow_le_pow_right₀ (by norm_num)
      exact hp k (by omega)
    rw [wordC_succ]
    have h2 : (2 : ℤ) ^ (e0 + k) = (2 : ℤ) ^ e0 * (2 : ℤ) ^ k := pow_add _ _ _
    have h3 : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ]; ring
    have h22 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    have key : (2 : ℤ) ^ e0 * ((3 : ℤ) ^ (k + 1) - (2 : ℤ) ^ (k + 1))
        = 3 * ((2 : ℤ) ^ e0 * ((3 : ℤ) ^ k - (2 : ℤ) ^ k)) + (2 : ℤ) ^ (e0 + k) := by
      rw [h3, h22, h2]; ring
    linarith [ih', hpk, key]

/-- Lemma B' (e0 form): last odd at `L-1`, earlier positions `≥ e0 + j`. -/
theorem cb_lower (ob L e0 : ℕ) (p : ℕ → ℕ) (hob : 1 ≤ ob)
    (hlast : p (ob - 1) = L - 1)
    (hp : ∀ j < ob - 1, e0 + j ≤ p j) :
    (2 : ℤ) ^ (L - 1) + 3 * (2 : ℤ) ^ e0 * ((3 : ℤ) ^ (ob - 1) - (2 : ℤ) ^ (ob - 1))
      ≤ wordC ob p := by
  have hdecomp : wordC ob p = 3 * wordC (ob - 1) p + (2 : ℤ) ^ (L - 1) := by
    conv_lhs => rw [show ob = (ob - 1) + 1 by omega]
    rw [wordC_succ, hlast]
  rw [hdecomp]
  have := wordC_lower (ob - 1) e0 p hp
  linarith

/-- Lemma B'' (prev-gap form): previous odd at `L-1-g`. -/
theorem cb_lower_prev_gap (ob L g : ℕ) (p : ℕ → ℕ) (hob : 2 ≤ ob)
    (hlast : p (ob - 1) = L - 1) (hprev : p (ob - 2) = L - 1 - g) :
    (2 : ℤ) ^ (L - 1) + 3 * (2 : ℤ) ^ (L - 1 - g) ≤ wordC ob p := by
  have hdecomp : wordC ob p = 3 * wordC (ob - 1) p + (2 : ℤ) ^ (L - 1) := by
    conv_lhs => rw [show ob = (ob - 1) + 1 by omega]
    rw [wordC_succ, hlast]
  rw [hdecomp]
  have hterm : (2 : ℤ) ^ (L - 1 - g) ≤ wordC (ob - 1) p := by
    unfold wordC
    have hmem : ob - 2 ∈ Finset.range (ob - 1) := by
      rw [Finset.mem_range]; omega
    have hsingle := Finset.single_le_sum
      (f := fun j => (3 : ℤ) ^ (ob - 1 - 1 - j) * (2 : ℤ) ^ (p j))
      (fun j _ => by positivity) hmem
    have hexp : ob - 1 - 1 - (ob - 2) = 0 := by omega
    rw [hexp, hprev] at hsingle
    simpa using hsingle
  linarith

/-- Ca bound from Lemma B' and the swap0 identity `Cb - Ca = 3^oa (3^d - 1)`,
`ob = oa + d`. -/
theorem ca_lower (ob oa d L e0 : ℕ) (p : ℕ → ℕ) (Ca : ℤ)
    (hob : 1 ≤ ob) (hob_eq : ob = oa + d)
    (hlast : p (ob - 1) = L - 1)
    (hp : ∀ j < ob - 1, e0 + j ≤ p j)
    (hswap : wordC ob p - Ca = (3 : ℤ) ^ oa * ((3 : ℤ) ^ d - 1)) :
    (2 : ℤ) ^ (L - 1) + ((2 : ℤ) ^ e0 - 1) * (3 : ℤ) ^ ob
        - 3 * (2 : ℤ) ^ (e0 + ob - 1) + (3 : ℤ) ^ oa ≤ Ca := by
  have hcb := cb_lower ob L e0 p hob hlast hp
  have h3 : (3 : ℤ) ^ oa * (3 : ℤ) ^ d = (3 : ℤ) ^ ob := by
    rw [← pow_add, ← hob_eq]
  have h4 : 3 * (2 : ℤ) ^ e0 * (3 : ℤ) ^ (ob - 1) = (2 : ℤ) ^ e0 * (3 : ℤ) ^ ob := by
    conv_rhs => rw [show ob = (ob - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h5 : 3 * (2 : ℤ) ^ e0 * (2 : ℤ) ^ (ob - 1) = 3 * (2 : ℤ) ^ (e0 + ob - 1) := by
    have : e0 + ob - 1 = e0 + (ob - 1) := by omega
    rw [this, pow_add]
    ring
  nlinarith [hcb, hswap, h3, h4, h5]

/-- Pricing corollary: `oa ≤ 5` forces `q = 2`. -/
theorem q_eq_two_of_oa_le_five (oa q : ℕ) (hq : 2 ≤ q) (hqeven : Even q)
    (hprice : 1 + (2 : ℚ) ^ (q - 1) < (3 / 2 : ℚ) ^ oa) (hoa : oa ≤ 5) :
    q = 2 := by
  by_contra hne
  have hq4 : 4 ≤ q := by
    obtain ⟨r, hr⟩ := hqeven
    omega
  have h1 : (9 : ℚ) ≤ 1 + (2 : ℚ) ^ (q - 1) := by
    have : (2 : ℚ) ^ 3 ≤ (2 : ℚ) ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this ⊢
    linarith
  have h2 : (3 / 2 : ℚ) ^ oa ≤ 243 / 32 := by
    have : (3 / 2 : ℚ) ^ oa ≤ (3 / 2 : ℚ) ^ 5 :=
      pow_le_pow_right₀ (by norm_num) hoa
    norm_num at this ⊢
    linarith
  linarith

/-- Pricing corollary: `q ≥ 4` forces `oa ≥ 6`. -/
theorem oa_ge_six_of_q_ge_four (oa q : ℕ) (hq : 4 ≤ q)
    (hprice : 1 + (2 : ℚ) ^ (q - 1) < (3 / 2 : ℚ) ^ oa) :
    6 ≤ oa := by
  by_contra h
  push_neg at h
  have h1 : (9 : ℚ) ≤ 1 + (2 : ℚ) ^ (q - 1) := by
    have : (2 : ℚ) ^ 3 ≤ (2 : ℚ) ^ (q - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this ⊢
    linarith
  have h2 : (3 / 2 : ℚ) ^ oa ≤ 243 / 32 := by
    have : (3 / 2 : ℚ) ^ oa ≤ (3 / 2 : ℚ) ^ 5 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this ⊢
    linarith
  linarith

end LemmaBE0Pricing
