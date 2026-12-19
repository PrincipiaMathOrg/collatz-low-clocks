import Collatz.Community.Ledger.LongClockLattice

/-!
For a short actual path, a possibly much longer competitor only needs
one side of the gain gap. The lower bound here uses the row corresponding
to negative time difference. The other row just fixes the signs.
-/
namespace CollatzConjecture.AsymmetricRivalGap
open CommonContinuation LongClockLattice HercherFloor.Num
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

theorem asymmetric {A B C D x y : ℤ} (ha : 0<A) (hc : 0<C)
    (hd : A*D-B*C=1) (hl : -(A+C)<x) (hu : x<A)
    (hp : 0 < (A:ℝ)*Real.log 2 - (B:ℝ)*Real.log 3)
    (hq : 0 < (D:ℝ)*Real.log 3 - (C:ℝ)*Real.log 2)
    (hg : 0 < (x:ℝ)*Real.log 2 + (y:ℝ)*Real.log 3) :
    (D:ℝ)*Real.log 3 - (C:ℝ)*Real.log 2 ≤ (x:ℝ)*Real.log 2 + (y:ℝ)*Real.log 3 := by
  let u := D*x+C*y
  let v := B*x+A*y
  have he : x = A*u-C*v := by
    dsimp [u,v]
    linear_combination -x*hd
  have hf : y = D*v-B*u := by
    dsimp [u,v]
    linear_combination -y*hd
  have ht : (x:ℝ)*Real.log 2 + (y:ℝ)*Real.log 3 =
      (u:ℝ)*((A:ℝ)*Real.log 2-(B:ℝ)*Real.log 3) +
      (v:ℝ)*((D:ℝ)*Real.log 3-(C:ℝ)*Real.log 2) := by
    have he' : (x:ℝ) = (A:ℝ)*u-(C:ℝ)*v := by exact_mod_cast he
    have hf' : (y:ℝ) = (D:ℝ)*v-(B:ℝ)*u := by exact_mod_cast hf
    rw [he',hf']
    ring
  have hv : 1 ≤ v := by
    by_contra! h
    have hv0 : v ≤ 0 := by omega
    by_cases h : 1 ≤ u
    · have h1 := mul_le_mul_of_nonneg_left h ha.le
      have h2 := mul_nonpos_of_nonneg_of_nonpos hc.le hv0
      linarith only [hu,he,h1,h2]
    have hu0 : u ≤ 0 := by omega
    have ru : (u:ℝ) ≤ 0 := by exact_mod_cast hu0
    have rv : (v:ℝ) ≤ 0 := by exact_mod_cast hv0
    rw [ht] at hg
    exact not_lt_of_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ru hp.le)
      (mul_nonpos_of_nonpos_of_nonneg rv hq.le)) hg
  have hn : 0 ≤ u := by
    by_contra! h
    have hn' : u ≤ -1 := by omega
    have h1 := mul_le_mul_of_nonneg_left hn' ha.le
    have h2 := mul_le_mul_of_nonneg_left hv hc.le
    linarith only [hl,he,h1,h2]
  rw [ht]
  exact le_add_of_nonneg_of_le
    (mul_nonneg (by exact_mod_cast hn) hp.le)
    (le_mul_of_one_le_left hq.le (by exact_mod_cast hv))

theorem margin {A B C D : ℤ} {h j n m : ℕ} {e : ℝ}
    (ha : 0<A) (hc : 0<C) (hd : A*D-B*C=1)
    (hl : (j:ℤ) < h+(A+C)) (hu : (h:ℤ) < j+A)
    (hp : 0 < (A:ℝ)*Real.log 2 - (B:ℝ)*Real.log 3)
    (he : 0 < e) (hq : e ≤ (D:ℝ)*Real.log 3 - (C:ℝ)*Real.log 2)
    (hg : gain h n < gain j m) :
    gain h n * (1+e) ≤ gain j m := by
  have heq : Real.log (gain j m) - Real.log (gain h n) =
      (((h:ℤ)-j:ℤ):ℝ)*Real.log 2 +
      (((shortcutOddCount j m:ℤ)-shortcutOddCount h n:ℤ):ℝ)*Real.log 3 := by
    rw [gain_eq,gain_eq,logarithm,logarithm]
    push_cast
    ring
  have hg' : 0 < Real.log (gain j m) - Real.log (gain h n) :=
    sub_pos.mpr (Real.log_lt_log (gain_pos _ _) hg)
  rw [heq] at hg'
  have hgap : e ≤ Real.log (gain j m) - Real.log (gain h n) := by
    rw [heq]
    exact hq.trans (asymmetric ha hc hd (by omega) (by omega) hp (he.trans_le hq) hg')
  apply le_trans (b:=gain h n * Real.exp e)
  · exact mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp e)
      (gain_pos _ _).le
  apply (Real.log_le_log_iff (mul_pos (gain_pos _ _) (Real.exp_pos _)) (gain_pos _ _)).mp
  rw [Real.log_mul (gain_pos _ _).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [hgap]

def lag101 : ℕ := 79641170620168673833
def lag783 : ℕ := 14079228501968881301

theorem early {h j n m : ℕ} (hh : h ≤ 101) (hj : j < h+lag101)
    (hg : gain h n < gain j m) :
    gain h n * (1+168/10000000000000000000000) ≤ gain j m := by
  unfold lag101 at hj
  apply margin (A:=43497921996957973433) (B:=27444133206411171953)
    (C:=36143248623210700400) (D:=22803850947114245497)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    _ (by norm_num) _ hg
  · push_cast
    linarith only [log_two_lo,log_three_hi]
  · push_cast
    linarith only [log_two_hi,log_three_lo]

theorem late {h j n m : ℕ} (hh : h ≤ 783) (hj : j < h+lag783)
    (hg : gain h n < gain j m) :
    gain h n * (1+124/1000000000000000000000) ≤ gain j m := by
  unfold lag783 at hj
  apply margin (A:=7354673373747273033) (B:=4640282259296926456)
    (C:=6724555128221608268) (D:=4242721909926539673)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    _ (by norm_num) _ hg
  · push_cast
    linarith only [log_two_lo,log_three_hi]
  · push_cast
    linarith only [log_two_hi,log_three_lo]

#print axioms asymmetric
#print axioms margin
#print axioms early
#print axioms late
end
end CollatzConjecture.AsymmetricRivalGap
