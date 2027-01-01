import Collatz.Community.Ledger.ParityGainSum
import Collatz.Community.Ledger.ShortLagAdvantage
import Collatz.Community.Ledger.TernaryVisitForcing

/- Apply the finite power gap to the exact reciprocal sum. Only the
   difference in clocks is restricted, with no simplicity condition. -/
namespace CollatzConjecture.DirectLagMerger
open Function Finset CommonContinuation ShortLagAdvantage ParityGainSum ReciprocalGainTransfer
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
noncomputable section

theorem gap {d k a : ℕ} (hd : d ≤ 1538) (hp : 0<d)
    (hg : (3:ℝ)^k < 2^d*3^a) :
    1001*(3:ℝ)^k ≤ 1000*(2^d * 3^a) := by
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

theorem gain_gap {n m h j : ℕ} (hle : j < h) (hl : h ≤ j+1538)
    (hg : 2^j * 3^shortcutOddCount h n < (2:ℕ)^h * 3^shortcutOddCount j m) :
    1001*gain h n ≤ 1000*gain j m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle.le
  rw [pow_add,mul_assoc] at hg
  have hh := Nat.lt_of_mul_lt_mul_left hg
  have hx : (3:ℝ)^shortcutOddCount (j+d) n < 2^d*3^shortcutOddCount j m := by exact_mod_cast hh
  have hy := gap (by omega : d≤1538) (by omega : 0<d) hx
  rw [gain_formula,gain_formula,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  linarith only [mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ)≤2^j)]

/-- A gain improvement by a factor 1+e beats a total weight of 4en. -/
theorem direct {n m h j : ℕ} (hm : 0 < m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m)
    {e : ℝ} (hp : 0<e) (hw : weight h n ≤ 4*e*n)
    (hg : (1+e)*gain h n ≤ gain j m) : m < n ∧ MeetsSmaller n := by
  have hi : 0 ≤ weight j m := by
    unfold weight
    exact sum_nonneg (fun i _ => (one_div_pos.mpr (gain_pos i m)).le)
  have hstep := exact_sum h n
  rw [he,exact_sum j m] at hstep
  have hmt : m < n := by
    by_contra! hge
    have hge' : (n:ℝ) ≤ m := by exact_mod_cast hge
    have ht : gain h n*(4*n+1+weight h n) < gain j m*(4*m+1+weight j m) := by
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hg (by positivity))
      rw [mul_comm (1+e),mul_assoc]
      apply mul_lt_mul_of_pos_left _ (gain_pos _ _)
      nlinarith only [hp,hw,hge',hi,mul_le_mul_of_nonneg_left hge' hp.le,
        mul_nonneg hp.le hi]
    exact (ne_of_lt ht) hstep.symm
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate h n
  obtain ⟨l,hl⟩ := exists_collatzIterate_eq_shortcutIterate j m
  exact ⟨hmt,m,i,l,hm,hmt,hi.trans (he.trans hl.symm)⟩

theorem smaller {n m h j : ℕ} (hm : 0 < m)
    (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hle : j<h) (hl : h ≤ j+1538)
    (hg : 2^j * 3^shortcutOddCount h n < (2:ℕ)^h * 3^shortcutOddCount j m)
    (hw : 250 * weight h n ≤ (n:ℝ)) : m < n ∧ MeetsSmaller n := by
  apply direct hm he (e:=1/1000) (by norm_num) (by linarith)
  linarith only [gain_gap hle hl hg]

/-- No visitor is needed as input. Only a divisibility and two inequalities. -/
theorem ternary {n h a b : ℕ} (hn : 0<n) (ha : 0<a)
    (hd : 3^a ∣ 2^b*shortcutStep^[h] n + 1)
    (hle : a+b<h) (hl : h ≤ a+b+1538)
    (hg : 2^(a+b) * 3^shortcutOddCount h n < (2:ℕ)^h * 3^a)
    (hw : 250*(∑ i ∈ range h, (2:ℝ)^i/3^shortcutOddCount i n) ≤ (n:ℝ)) :
    MeetsSmaller n := by
  obtain ⟨m,hm,he,hk⟩ := TernaryVisitForcing.visitor _ a b (positive_iter hn h) ha hd
  rw [←odd_count_sum] at hw
  exact (smaller hm he.symm hle hl (by rwa [hk]) hw).2

/-- The final odd step followed by two halves has the form
    8u+5 -> 12u+8 -> 6u+4 -> 3u+2. -/
theorem oee (u : ℕ) :
    shortcutStep^[3] (8*u+5) = shortcutStep (2*u+1) := by
  have ea : shortcutStep (8*u+5) = 12*u+8 := by
    rw [shortcutStep,ite_eq_right (show ¬Even (8*u+5) by rw [Nat.even_iff]; omega)]
    omega
  have eb : shortcutStep (12*u+8) = 6*u+4 := by
    rw [shortcutStep,ite_eq_left (show Even (12*u+8) by rw [Nat.even_iff]; omega)]
    omega
  have ec : shortcutStep (6*u+4) = 3*u+2 := by
    rw [shortcutStep,ite_eq_left (show Even (6*u+4) by rw [Nat.even_iff]; omega)]
    omega
  have ed : shortcutStep (2*u+1) = 3*u+2 := by
    rw [shortcutStep,ite_eq_right (show ¬Even (2*u+1) by rw [Nat.even_iff]; omega)]
    omega
  change shortcutStep (shortcutStep (shortcutStep (8*u+5)))=_
  rw [ea,eb,ec,ed]

theorem weight_le_time {h n : ℕ}
    (hs : ∀ i < h, (2:ℕ)^i ≤ 3^shortcutOddCount i n) :
    weight h n ≤ (h:ℝ) := by
  rw [odd_count_sum]
  apply le_trans (b:=∑ _i ∈ range h, (1:ℝ))
  · apply sum_le_sum
    intro i hi
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hs i (mem_range.mp hi)
  simp

/-- No bound on the length. An explicit smaller predecessor even
    when all proper prefix gains are at least one. -/
theorem oee_arbitrary {n t u : ℕ} (he : shortcutStep^[t] n=8*u+5)
    (hs : ∀ i < t+3, (2:ℕ)^i ≤ 3^shortcutOddCount i n)
    {e : ℝ} (hp : 0<e) (hw : ((t+3:ℕ):ℝ) ≤ 4*e*n)
    (hg : (1+e)*gain (t+3) n ≤ 3/2) : 2*u+1 < n ∧ MeetsSmaller n := by
  have hv : shortcutStep^[t+3] n=shortcutStep^[1] (2*u+1) := by
    rw [add_comm,iterate_add_apply,he,oee,iterate_one]
  have hq : gain 1 (2*u+1) = 3/2 := by
    have ho : ¬ Even (2*u+1) := by rw [Nat.even_iff]; omega
    norm_num [gain,shortcutSlope,ho]
  exact direct (by omega) hv hp ((weight_le_time hs).trans hw) (by rwa [hq])

theorem no_drop {n i : ℕ} (hn : 0<n) (hs : (2:ℕ)^i < 3^shortcutOddCount i n) :
    n < shortcutStep^[i] n := by
  have hh := shortcutSlope_mul_le_shortcutIterate i n
  rw [shortcutSlope_eq_three_pow] at hh
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right hs hn).trans_le hh)

/-- A family with no descent for all 66 dates and a one-step merger.
    The conclusion includes the explicit smaller integer. -/
theorem family66 {n u : ℕ} (hn : 1500 ≤ n)
    (he : shortcutStep^[63] n=8*u+5) (hk : shortcutOddCount 66 n=42)
    (hs : ∀ i : ℕ, 0 < i → i ≤ 66 → (2:ℕ)^i < 3^shortcutOddCount i n) :
    (∀ i : ℕ, 0 < i → i ≤ 66 → n<shortcutStep^[i] n) ∧
      0 < 2*u+1 ∧ 2*u+1 < n ∧ MeetsSmaller n := by
  refine ⟨fun i hi hh => no_drop (by omega) (hs i hi hh),by omega,?_⟩
  have hg : (1+11/1000)*gain (63+3) n ≤ 3/2 := by
    rw [gain_formula,show 63+3=66 by rfl,hk]
    norm_num
  have hn' : (1500:ℝ) ≤ n := by exact_mod_cast hn
  apply oee_arbitrary he _ (by norm_num : (0:ℝ)<11/1000) _ hg
  · intro i hi
    by_cases hi' : i=0
    · simp [hi',shortcutOddCount]
    exact (hs i (by omega) (by omega)).le
  · push_cast
    linarith

/-- The merger part of family66 needs no condition on earlier prefixes
    once n is at least 3000. The odd count can also be smaller. -/
theorem family66_no_prefix {n u : ℕ} (hn : 3000 ≤ n)
    (he : shortcutStep^[63] n=8*u+5) (hk : shortcutOddCount 66 n ≤ 42) :
    MeetsSmaller n := by
  by_contra hno
  have hp : 0<n := by omega
  have hv : shortcutStep^[66] n=shortcutStep^[1] (2*u+1) := by
    rw [show 66=3+63 by rfl,iterate_add_apply,he,oee,iterate_one]
  have hq : gain 1 (2*u+1) = 3/2 := by
    have ho : ¬ Even (2*u+1) := by rw [Nat.even_iff]; omega
    norm_num [gain,shortcutSlope,ho]
  have ha : gain 66 n ≤ (3:ℝ)^42/2^66 := by
    rw [gain_formula]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have hn' : (3000:ℝ) ≤ n := by exact_mod_cast hn
  have hr : rate n ^ 66 ≤ 1011/1000 := by
    apply (linear_rate hp (by omega : 66≤n)).trans
    have : (0:ℝ)<n := by positivity
    field_simp
    push_cast
    linarith
  have hlt : rate n ^ 66 * gain 66 n < gain 1 (2*u+1) := by
    rw [hq]
    apply lt_of_le_of_lt (mul_le_mul hr ha (gain_pos 66 n).le (by norm_num))
    norm_num
  have hb : n ≤ 2*u+1 := (show Linked n (2*u+1) from ⟨by omega,66,1,hv⟩).floor hno
  have hb' : (n:ℝ) ≤ ((2*u+1:ℕ):ℝ) := by exact_mod_cast hb
  have hl := mul_le_mul_of_nonneg_right (hb'.trans (start_le 1 (2*u+1))) (gain_pos 1 (2*u+1)).le
  have hu := mul_le_mul_of_nonneg_right (relative hp (self hp) hno 66) (gain_pos 66 n).le
  rw [price_mul] at hl
  rw [price_mul,hv,mul_assoc] at hu
  exact not_lt_of_ge (hl.trans hu) (mul_lt_mul_of_pos_left hlt (by positivity))

/-- Every five consecutive exponents contain a ratio in this window.
    Only the normalization 3^a ≤ 2^q < 3^(a+1) is needed. -/
theorem five (q : ℕ) :
    ∃ b p : ℕ, q ≤ b ∧ b ≤ q+4 ∧
      9*3^p ≤ 8*2^b ∧ 2*2^b < 3*3^p := by
  let a := Nat.log 3 (2^q)
  have ha : 3^a ≤ 2^q := Nat.pow_log_le_self _ (by positivity)
  have hb : 2^q < 3^a*3 := by
    rw [←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1<3) _
  have ex : ∃ b p : ℕ, q≤b ∧ b≤q+2 ∧ 3^p ≤ 2^b ∧ 2*2^b < 3*3^p := by
    by_cases hc : 2*2^q < 3*3^a
    · exact ⟨q,a,le_rfl,by omega,ha,hc⟩
    by_cases hd : 4*2^q < 9*3^a
    · refine ⟨q+1,a+1,by omega,by omega,?_⟩
      rw [pow_succ,pow_succ]
      omega
    refine ⟨q+2,a+2,by omega,le_rfl,?_⟩
    rw [pow_add,pow_add]
    norm_num
    omega
  obtain ⟨b,p,hq,hq',hu,hv⟩ := ex
  by_cases he : 9*3^p ≤ 8*2^b
  · exact ⟨b,p,hq,by omega,he,hv⟩
  refine ⟨b+2,p+1,by omega,by omega,?_⟩
  rw [pow_succ,pow_add]
  norm_num
  omega

/-- A length-independent family. End an above-unit-gain prefix in OEE.
    The interval for the final gain is (1,4/3]. -/
theorem family_any_length {n t u : ℕ} (hn : 2*(t+3) ≤ n)
    (he : shortcutStep^[t] n=8*u+5)
    (hs : ∀ i : ℕ, 0 < i → i ≤ t+3 → (2:ℕ)^i < 3^shortcutOddCount i n)
    (hg : 3*3^shortcutOddCount (t+3) n ≤ (4:ℕ)*2^(t+3)) :
    (∀ i : ℕ, 0 < i → i ≤ t+3 → n<shortcutStep^[i] n) ∧
      0 < 2*u+1 ∧ 2*u+1 < n ∧ MeetsSmaller n := by
  refine ⟨fun i hi hh => no_drop (by omega) (hs i hi hh),by omega,?_⟩
  have ha : (3:ℝ)*3^shortcutOddCount (t+3) n ≤ 4*2^(t+3) := by exact_mod_cast hg
  have hb : (1+1/8)*gain (t+3) n ≤ 3/2 := by
    rw [gain_formula,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [ha]
  have hn' : 2*((t+3:ℕ):ℝ) ≤ n := by exact_mod_cast hn
  apply oee_arbitrary he _ (by norm_num : (0:ℝ)<1/8) _ hb
  · intro i hi
    by_cases hi' : i=0
    · simp [hi',shortcutOddCount]
    exact (hs i (by omega) (by omega)).le
  · linarith

#print axioms five
#print axioms family_any_length
#print axioms family66_no_prefix
#print axioms oee_arbitrary
#print axioms family66
#print axioms gain_gap
#print axioms direct
#print axioms smaller
#print axioms ternary
end
end CollatzConjecture.DirectLagMerger
