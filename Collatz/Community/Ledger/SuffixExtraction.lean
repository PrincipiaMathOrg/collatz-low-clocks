import Collatz.Community.Ledger.ShortRivalExclusion

/-! Convert a meeting to a high-gain suffix of the same incoming path.
The additive loss is at most half the clock times the largest suffix gain.
No lower bound on the competing start or on any of its iterates is used. -/
namespace CollatzConjecture.SuffixExtraction
open Function CommonContinuation ExactArrival ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 6000
noncomputable section

private theorem first (m : ℕ) :
    (shortcutStep m:ℝ) ≤ gain 1 m * m + 1/2 := by
  have hu : 2*shortcutStep m ≤ shortcutSlope 1 m*m+1 := by
    by_cases hm : Even m <;> simp [shortcutStep,shortcutSlope,hm] <;> omega
  have ht : 2*(shortcutStep m:ℝ) ≤ (shortcutSlope 1 m:ℝ)*m+1 := by exact_mod_cast hu
  unfold gain
  rw [pow_one]
  linarith

theorem affine (m j : ℕ) (C : ℝ)
    (hs : ∀ i t : ℕ, i+t=j → gain t (shortcutStep^[i] m) ≤ C) :
    (shortcutStep^[j] m:ℝ) ≤ gain j m*m + j*C/2 := by
  induction j generalizing m with
  | zero => simp [gain,shortcutSlope]
  | succ j ih =>
    have hr := ih (shortcutStep m) (by
      intro i t h
      rw [← iterate_succ_apply]
      exact hs (i+1) t (by omega))
    have ht := hs 1 j (by omega)
    rw [iterate_one] at ht
    have hg : gain (j+1) m = gain 1 m * gain j (shortcutStep m) := by
      rw [gain,gain,gain,add_comm j 1,shortcutSlope_add,Nat.cast_mul,pow_add,
        div_mul_div_comm,iterate_one]
    rw [iterate_succ_apply,hg,Nat.cast_succ]
    linarith only [hr,mul_le_mul_of_nonneg_left (first m) (gain_pos j (shortcutStep m)).le,ht]

private theorem below : ∀ d : Fin 1539, d.val=0 ∨
    (1000*3^(306*d.val/485) ≤ 999*2^d.val ∧ 2^d.val < 3^(306*d.val/485+1)) :=
  by decide +kernel

private theorem above : ∀ d : Fin 102, d.val=0 ∨
    1000*2^d.val ≤ 999*3^(306*d.val/485+1) := by decide +kernel

private theorem separate (a b j h : ℕ) (hj : j≤1538) (hh : h≤101)
    (hl : 3^a*2^h < 3^b*2^j) :
    1000*(3^a*2^h) ≤ 999*(3^b*2^j) := by
  rcases lt_trichotomy j h with hlt|he|hgt
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlt.le
    subst h
    have h0 : 0<d := by omega
    have ha : a<b := by
      by_contra! hb
      exact not_lt_of_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
        (Nat.pow_le_pow_right (by decide) (by omega))) hl
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha.le
    subst b
    have u : 2^d < 3^k := by
      rw [pow_add,pow_add] at hl
      apply Nat.lt_of_mul_lt_mul_left (a:=3^a*2^j)
      convert hl using 1 <;> ring
    have hk : 306*d/485+1 ≤ k := by
      have hb := (below ⟨d,by omega⟩).resolve_left (by simpa using h0.ne')
      have vx : 1000*3^(306*d/485) ≤ 999*2^d := hb.1
      by_contra! h
      have hw := Nat.pow_le_pow_right (by decide : 0<3) (show k ≤ 306*d/485 by omega)
      omega
    have hb : 1000*2^d ≤ 999*3^(306*d/485+1) :=
      (above ⟨d,by omega⟩).resolve_left (by simpa using h0.ne')
    have v := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
    rw [pow_add,pow_add]
    convert Nat.mul_le_mul_left (3^a*2^j) v using 1 <;> ring
  · subst h
    have ha : a<b := by
      by_contra! hb
      exact not_lt_of_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)) hl
    have hw := Nat.pow_le_pow_right (by decide : 0<3) (show a+1 ≤ b by omega)
    rw [pow_succ] at hw
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hgt.le
    subst j
    have h0 : 0<d := by omega
    have hb := (below ⟨d,by omega⟩).resolve_left (by simpa using h0.ne')
    have vx : 1000*3^(306*d/485) ≤ 999*2^d := hb.1
    have vy : 2^d < 3^(306*d/485+1) := hb.2
    have hw : a ≤ b+306*d/485 := by
      by_contra! hc
      have hv := Nat.pow_le_pow_right (by decide : 0<3)
        (show b+(306*d/485+1)≤a by omega)
      rw [pow_add] at hv
      rw [pow_add] at hl
      apply not_lt_of_ge _ hl
      calc
        _ = 3^b*2^d*2^h := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ vy.le).trans hv)
    rw [pow_add]
    calc
      _ ≤ 1000*(3^(b+306*d/485)*2^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw))
      _ = 3^b*2^h*(1000*3^(306*d/485)) := by rw [pow_add];ring
      _ ≤ _ := by convert Nat.mul_le_mul_left (3^b*2^h) vx using 1 <;> ring

theorem gap {m n j h : ℕ} (hj : j≤1538) (hh : h≤101) (hg : gain j m < gain h n) :
    1000*gain j m ≤ 999*gain h n := by
  rw [gain_formula,gain_formula,div_lt_div_iff₀ (by positivity) (by positivity)] at hg
  have h1 : 3^shortcutOddCount j m * 2^h < 3^shortcutOddCount h n * 2^j := by exact_mod_cast hg
  have ht := separate _ _ _ _ hj hh h1
  rw [gain_formula,gain_formula,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
  exact_mod_cast ht

theorem extract {m n h j : ℕ} (hn : 2^20 ≤ n) (hm : m < n)
    (hh : h ≤ 101) (hj : j ≤ 1538)
    (he : shortcutStep^[j] m = shortcutStep^[h] n) :
    ∃ i t : ℕ, i+t=j ∧ gain h n ≤ gain t (shortcutStep^[i] m) := by
  by_contra! hno
  have hb := affine m j (gain h n) (fun i t ht => (hno i t ht).le)
  have hg := gap hj hh (show gain j m < gain h n by simpa using hno 0 j (by omega))
  rw [he,← price_mul] at hb
  have hc : (n:ℝ) ≤ price h n := start_le _ _
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm.le
  have hj' : (j:ℝ) ≤ 1538 := by exact_mod_cast hj
  have hn' : (2:ℝ)^20 ≤ n := by exact_mod_cast hn
  have ht : 999*(m:ℝ)+500*j < 1000*n := by linarith
  linarith only [hb,mul_le_mul_of_nonneg_right hc (gain_pos h n).le,
    mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg m),mul_lt_mul_of_pos_right ht (gain_pos h n)]

#print axioms affine
#print axioms gap
#print axioms extract
end
end CollatzConjecture.SuffixExtraction
