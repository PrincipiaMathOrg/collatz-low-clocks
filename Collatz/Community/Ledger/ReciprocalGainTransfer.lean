import Collatz.Ledger.ShortcutOddCountMoment

/- A finite reciprocal budget turns a gain advantage for any competing path
   into a smaller positive source. The tail can have arbitrary duration.
   The endpoint term is kept through induction and discarded only at the end. -/
namespace CollatzConjecture.ReciprocalGainTransfer
open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

def mass (n h : ℕ) : ℝ := ∑ i ∈ range h, 1 / (shortcutStep^[i] n : ℝ)

theorem mass_next (n h : ℕ) :
    mass n (h+1) = 1/(n:ℝ) + mass (shortcutStep n) h := by
  unfold mass
  rw [sum_range_succ',add_comm]
  simp only [iterate_succ_apply,iterate_zero,id_eq]

theorem positive_step {n : ℕ} (hn : 0<n) : 0 < shortcutStep n := by
  rw [shortcutStep]
  split_ifs with he <;> rw [Nat.even_iff] at he <;> omega

theorem positive_iter {n : ℕ} (hn : 0<n) (h : ℕ) :
    0 < shortcutStep^[h] n := by
  induction h with
  | zero => exact hn
  | succ h ih => rw [iterate_succ_apply']; exact positive_step ih

private theorem odd_price {x y : ℝ} (hx : 0<x) (hy : 0<y) (he : 2*y=3*x+1) :
    2*y ≤ 3*x*Real.exp ((2/x-1/y)/4) := by
  have hp : 1/(3*x) ≤ (2/x-1/y)/4 := by
    field_simp
    nlinarith
  have hh := mul_le_mul_of_nonneg_left
    ((add_le_add_left hp 1).trans (Real.add_one_le_exp _)) (show 0≤3*x by positivity)
  calc
    2*y = 3*x*(1/(3*x)+1) := by rw [he]; field_simp; ring
    _ ≤ _ := hh

theorem step_price {n : ℕ} (hn : 0<n) :
    2*(shortcutStep n:ℝ) ≤ (if Even n then (1:ℝ) else 3)*n*
      Real.exp ((2/(n:ℝ)-1/(shortcutStep n:ℝ))/4) := by
  have hs := positive_step hn
  have hx : (0:ℝ)<n := by exact_mod_cast hn
  have hy : (0:ℝ)<shortcutStep n := by exact_mod_cast hs
  by_cases h : Even n
  · have he : 2*(shortcutStep n:ℝ)=n := by
      exact_mod_cast (show 2*shortcutStep n=n by
        rw [shortcutStep,ite_eq_left h]; rw [Nat.even_iff] at h; omega)
    rw [ite_eq_left h, show 2/(n:ℝ)-1/(shortcutStep n:ℝ)=0 by field_simp; linarith,he]
    simp
  · rw [ite_eq_right h]
    apply odd_price hx hy
    exact_mod_cast (show 2*shortcutStep n=3*n+1 by
      rw [shortcutStep,ite_eq_right h]; rw [Nat.even_iff] at h; omega)

theorem trajectory_price (h : ℕ) {n : ℕ} (hn : 0<n) :
    (2:ℝ)^h * (shortcutStep^[h] n : ℝ) ≤
    (shortcutSlope h n:ℝ)*n*
      Real.exp ((mass n h + 1/(n:ℝ) - 1/(shortcutStep^[h] n:ℝ))/4) := by
  induction h generalizing n with
  | zero => simp [mass,shortcutSlope]
  | succ h ih =>
    have hi := ih (positive_step hn)
    have he := step_price hn
    let r := (mass (shortcutStep n) h + 1/(shortcutStep n:ℝ)
      - 1/(shortcutStep^[h] (shortcutStep n):ℝ))/4
    let s := (2/(n:ℝ)-1/(shortcutStep n:ℝ))/4
    let p : ℝ := if Even n then 1 else 3
    let b : ℝ := shortcutSlope h (shortcutStep n)
    have hmul := mul_le_mul_of_nonneg_left he
      (show 0 ≤ b*Real.exp r by unfold b; positivity)
    have hs : (shortcutSlope (h+1) n:ℝ)=p*b := by
      simp only [shortcutSlope,Nat.cast_mul,Nat.cast_ite,p,b]
      split_ifs <;> norm_num
    rw [iterate_succ_apply,pow_succ,hs,mass_next]
    rw [show (1/(n:ℝ)+mass (shortcutStep n) h+1/(n:ℝ)-
      1/(shortcutStep^[h] (shortcutStep n):ℝ))/4=r+s by dsimp [r,s]; ring, Real.exp_add]
    calc
      _ = 2*((2:ℝ)^h*(shortcutStep^[h] (shortcutStep n):ℝ)) := by ring
      _ ≤ 2*(b*(shortcutStep n:ℝ)*Real.exp r) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = b*Real.exp r*(2*(shortcutStep n:ℝ)) := by ring
      _ ≤ b*Real.exp r*(p*n*Real.exp s) := hmul
      _ = _ := by ring

/-- No restrictions on the visitor clock or on the number of odd steps.
    A sufficient advantage in 3^odds/2^time forces a strictly smaller visitor. -/
theorem smaller_of_advantage {n m h j : ℕ} (hn : 0<n) (hm : 0 < m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (D : ℝ)
    (hD : Real.exp ((mass n h + 1/(n:ℝ))/4) ≤ D)
    (hg : D * (shortcutSlope h n:ℝ) * 2^j ≤ (shortcutSlope j m:ℝ) * 2^h) :
    m < n ∧ MeetsSmaller n := by
  have h0 : (0:ℝ)<n := by exact_mod_cast hn
  have hy : (0:ℝ)<shortcutStep^[h] n := by exact_mod_cast positive_iter hn h
  have hp : (0:ℝ)<shortcutSlope h n := by exact_mod_cast shortcutSlope_pos h n
  have ht := trajectory_price h hn
  have hlt : (2:ℝ)^h * (shortcutStep^[h] n:ℝ) < (shortcutSlope h n:ℝ)*n*D := by
    apply lt_of_le_of_lt ht
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply lt_of_lt_of_le _ hD
    apply Real.exp_lt_exp.mpr
    linarith [show 0 < 1/(shortcutStep^[h] n:ℝ) by positivity]
  have hv : (shortcutSlope j m:ℝ)*m ≤ (2:ℝ)^j * (shortcutStep^[h] n:ℝ) := by
    rw [he]
    exact_mod_cast shortcutSlope_mul_le_shortcutIterate j m
  have hsmall : m<n := by
    by_contra! hle
    have hnm : (n:ℝ)≤ m := by exact_mod_cast hle
    have hs := mul_le_mul_of_nonneg_left hnm (show (0:ℝ)≤ shortcutSlope j m by positivity)
    have hl := mul_le_mul_of_nonneg_left (hs.trans hv) (show (0:ℝ)≤2^h by positivity)
    have hu := mul_lt_mul_of_pos_left hlt (show (0:ℝ)<2^j by positivity)
    have hg' := mul_le_mul_of_nonneg_right hg h0.le
    nlinarith only [hl,hu,hg']
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate h n
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate j m
  exact ⟨hsmall,m,i,k,hm,hsmall,hi.trans (he.trans hk.symm)⟩

#print axioms trajectory_price
#print axioms smaller_of_advantage
end
end CollatzConjecture.ReciprocalGainTransfer
