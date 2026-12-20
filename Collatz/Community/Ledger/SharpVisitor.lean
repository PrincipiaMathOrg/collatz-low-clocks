import Collatz.Community.Ledger.AllLateClocks
import Collatz.Community.Ledger.FirstHighVisit

/- Three visitor steps always suffice for the existence theorem, and
   two cannot work uniformly, already at prescribed length eight. -/
namespace CollatzConjecture.SharpVisitor
open Function Finset CommonContinuation ParityGainSum DirectLagMerger LongMergerConstruction
open AllLateClocks
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def Short (H n : ℕ) : Prop :=
  (∀ i : ℕ, 0 < i → i ≤ H → n < shortcutStep^[i] n) ∧
  (∃ m j : ℕ, 0 < m ∧ m < n ∧ Odd m ∧ 1 ≤ j ∧ j ≤ 3 ∧
    shortcutStep^[H] n = shortcutStep^[j] m) ∧ MeetsSmaller n


theorem three (q : ℕ) (hq : 3≤q) :
    ∃ b p : ℕ, q ≤ b ∧ b ≤ q+2 ∧
      3^p < 2^b ∧ 2*2^b < 3*3^p := by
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
  obtain ⟨b,p,hb,hq',hu,hv⟩ := ex
  have ho : 3^p %2=1 := Nat.odd_iff.mp (Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩))
  have he : 2^b %2=0 := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    rw [pow_succ]
    omega
  exact ⟨b,p,hb,hq',by omega,hv⟩

theorem construct_three {t p H : ℕ} (ht : 0<t) (hp : p≤t)
    (hu : 3^p < 2^(t+2)) (hl : 2*2^(t+2)<3*3^p)
    (haH : t+3 ≤ H) (hbH : H≤t+5) (N : ℕ) :
    ∃ n>N, Short H n := by
  have hr : 2^t < 3^p := by rw [pow_add] at hl; norm_num at hl; omega
  obtain ⟨h0,hend,hd,hbal⟩ := rises_spec ht hp
  obtain ⟨n,hn,u,he,hk,hodd⟩ := pad haH h0 hd (N+3^p*(t+3))
  have hlast : ∀ i, t < i → i≤t+3 → shortcutOddCount i n=p+1 := by
    intro i hi hh
    rw [last_three he i hi hh,hk t le_rfl,hend]
  have hs : ∀ i : ℕ, 0 < i → i ≤ t+3 → (2:ℕ)^i < 3^shortcutOddCount i n := by
    intro i hi hh
    by_cases hb : i≤t
    · rw [hk i hb]
      have hpow : (2^i)^t < (3^rises t p i)^t := by
        rw [←pow_mul,←pow_mul,Nat.mul_comm i,Nat.mul_comm _ t,pow_mul]
        apply lt_of_lt_of_le (Nat.pow_lt_pow_left hr hi.ne')
        rw [←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (hbal i)
      by_contra! hle
      exact (not_le_of_gt hpow) (Nat.pow_le_pow_left hle t)
    rw [hlast i (by omega) hh]
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) hh)
    rw [pow_succ (2:ℕ) (t+2),pow_succ (3:ℕ) p]
    omega
  have hhq : (1+1/(3:ℝ)^p)*gain (t+3) n ≤ 3/2 := by
    have h' : (3:ℝ)^p+1 ≤ 2^(t+2) := by exact_mod_cast Nat.succ_le_of_lt hu
    rw [gain_formula,hlast _ (by omega) le_rfl,pow_succ (3:ℝ) p,pow_succ (2:ℝ) (t+2)]
    rw [←mul_div_assoc,←mul_assoc,add_mul,one_mul,one_div,inv_mul_cancel₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    linarith only [h']
  have hn' : (3:ℝ)^p * ((t+3:ℕ):ℝ) ≤ n := by
    exact_mod_cast (show 3^p*(t+3)≤n by omega)
  have hw : ((t+3:ℕ):ℝ) ≤ 4*(1/(3:ℝ)^p)*n := by
    field_simp
    nlinarith only [hn',show (0:ℝ)≤n by positivity]
  have ha : ∀ i : ℕ, 0 < i → i ≤ t+3 → n<shortcutStep^[i] n :=
    fun i hi hh => no_drop (by omega) (hs i hi hh)
  have hb : 0<2*u+1 := by omega
  obtain ⟨hc,hm⟩ := oee_arbitrary he (by
    intro i hi
    by_cases h : i=0
    · simp [h,shortcutOddCount]
    exact (hs i (by omega) (by omega)).le) (by positivity) hw hhq
  refine ⟨n,by omega,?_,⟨2*u+1,H-(t+3)+1,hb,hc,⟨u,rfl⟩,by omega,by omega,?_⟩,hm⟩
  · intro i hi hh
    by_cases hh' : i≤t+3
    · exact ha i hi hh'
    have hh'' : t+3 ≤ i := by omega
    clear hi hh'
    induction i,hh'' using Nat.le_induction with
    | base => exact ha _ (by omega) le_rfl
    | succ i hi ih =>
      have hv := ih (by omega)
      rw [iterate_succ_apply',shortcutStep,ite_eq_right (hodd i hi (by omega))]
      omega
  · have he' : shortcutStep^[t+3] n=shortcutStep (2*u+1) := by
      rw [add_comm,iterate_add_apply,he,oee]
    rw [iterate_succ_apply,←he',←iterate_add_apply,Nat.sub_add_cancel haH]


theorem every_length (H : ℕ) (hH : 6≤H) (N : ℕ) : ∃ n>N, Short H n := by
  obtain ⟨b,p,hb,hu,h1,h2⟩ := three (H-3) (by omega)
  have hbp : 3≤b := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2≤b by omega)
  rw [add_comm] at ht
  subst b
  have hpow : 2^(t+2) < 3^(t+1) := by
    have ht' : 1≤t := by omega
    clear hb hu h1 h2 hbp
    induction t,ht' using Nat.le_induction with
    | base => norm_num
    | succ t _ ih =>
      rw [pow_succ (2:ℕ) (t+2),pow_succ (3:ℕ) (t+1)]
      omega
  have hp : p ≤ t := by
    by_contra! hlt
    have hle := Nat.pow_le_pow_right (by decide : 0<3) hlt
    omega
  exact construct_three (by omega) hp h1 h2 (by omega) (by omega) N


/-- No smaller integer can reach a higher eighth iterate in two or fewer
    steps once n is at least 1200. Only the endpoint inequality is needed. -/
theorem eight {n m j : ℕ} (hn : 1200≤n) (hh : n < shortcutStep^[8] n)
    (hm : m < n) (hj : j≤2) :
    shortcutStep^[8] n ≠ shortcutStep^[j] m := by
  intro he
  have hn' : (1200:ℝ) ≤ n := by exact_mod_cast hn
  have hh' : (n:ℝ) < shortcutStep^[8] n := by exact_mod_cast hh
  by_cases hk : shortcutOddCount 8 n ≤ 5
  · have hw : weight 8 n ≤ 255 := by
      rw [odd_count_sum]
      apply le_trans (b:= ∑ i ∈ range 8, (2:ℝ)^i)
      · apply sum_le_sum
        intro i _
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      rw [geom_sum_eq (by norm_num : (2:ℝ)≠1)]
      norm_num
    have hi : gain 8 n ≤ 243/256 := by
      rw [gain_formula]
      have hl : (3:ℝ)^shortcutOddCount 8 n ≤ 3^5 := pow_le_pow_right₀ (by norm_num) hk
      norm_num
      linarith
    have hbd := mul_le_mul hi
      (add_le_add_right hw (4*(n:ℝ)+1)) (by
        unfold weight
        have : 0 ≤ ∑ i ∈ range 8, 1/gain i n := sum_nonneg (fun i _ => (one_div_pos.mpr (gain_pos i n)).le)
        linarith) (by norm_num)
    linarith only [exact_sum 8 n, hn',hh',hbd]
  have hlow := shortcutSlope_mul_le_shortcutIterate 8 n
  rw [shortcutSlope_eq_three_pow,he] at hlow
  have h6 := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 6 ≤ shortcutOddCount 8 n)
  have hl := (Nat.mul_le_mul_right n h6).trans hlow
  have hu := FirstHighVisit.upward_bound m j
  have hv : (3/2:ℝ)^j ≤ (3/2)^2 := pow_le_pow_right₀ (by norm_num) hj
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at hv
  have hu' : 3^j * 2^2 ≤ (3:ℕ)^2*2^j := by exact_mod_cast hv
  have hcap : 4*(shortcutStep^[j] m+1) ≤ 9*(m+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^j)
    nlinarith only [hu,Nat.mul_le_mul_right (m+1) hu']
  norm_num at hl
  omega

theorem recurrent_gap (q : ℕ) (hq : 3≤q) :
    ∃ H p : ℕ, q ≤ H ∧ H ≤ q+5 ∧ 3^p < 2^H ∧ 3*2^H < 4*3^p := by
  obtain ⟨H,p,hl,hu,ha,hb⟩ := three q hq
  by_cases hc : 3*2^H < 4*3^p
  · exact ⟨H,p,hl,by omega,ha,hc⟩
  refine ⟨H+3,p+2,by omega,by omega,?_⟩
  rw [pow_add,pow_add]
  norm_num
  omega

theorem gain_of_survival {H n : ℕ} (hn : 4^H ≤ n) (hh : n < shortcutStep^[H] n) :
    2^H < 3^shortcutOddCount H n := by
  by_contra! hle
  have he : 0<H := by
    by_contra! hz
    rw [show H=0 by omega] at hh
    exact Nat.lt_irrefl n hh
  have hor : 3^shortcutOddCount H n %2=1 :=
    Nat.odd_iff.mp (Odd.pow (show Odd (3:ℕ) from ⟨1,rfl⟩))
  have hev : 2^H %2=0 := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [pow_succ]
    omega
  have hd : (3:ℝ)^shortcutOddCount H n+1 ≤ 2^H :=
    by exact_mod_cast (show 3^shortcutOddCount H n + 1 ≤ 2^H by omega)
  have hi : (2:ℝ)^H * 2^H ≤ n := by
    rw [←mul_pow]
    norm_num
    exact_mod_cast hn
  have hw : weight H n ≤ (2:ℝ)^H-1 := by
    rw [odd_count_sum]
    apply le_trans (b:= ∑ i ∈ range H, (2:ℝ)^i)
    · apply sum_le_sum
      intro i _
      exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    rw [geom_sum_eq (by norm_num : (2:ℝ)≠1)]
    norm_num
  have iden := exact_sum H n
  rw [gain_formula,div_mul_eq_mul_div,eq_div_iff (by positivity)] at iden
  have ha := mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 3^shortcutOddCount H n)
  have hb := mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 4*n+2^H)
  have hc := mul_lt_mul_of_pos_right (by exact_mod_cast hh : (n:ℝ)<shortcutStep^[H] n)
    (by positivity : (0:ℝ)<2^H)
  linarith only [iden,ha,hb,hc,hi,show (0:ℝ)≤n by positivity,show (0:ℝ)<2^H by positivity]

/-- Three steps are necessary at arbitrarily large prescribed dates. -/
theorem sharp_often (q : ℕ) (hq : 6≤q) :
    ∃ H : ℕ, q≤H ∧ H≤q+5 ∧
      ∀ n m j : ℕ, 4^H ≤ n → n < shortcutStep^[H] n → m < n → j≤2 →
        shortcutStep^[H] n ≠ shortcutStep^[j] m := by
  obtain ⟨H,p,hlo,hup,hp,hg⟩ := recurrent_gap q (by omega)
  refine ⟨H,hlo,hup,?_⟩
  intro n m j hn hh hm hj he
  have hk : p+1 ≤ shortcutOddCount H n := by
    by_contra! hu
    have hle := Nat.pow_le_pow_right (by decide : 0<3)
      (show shortcutOddCount H n ≤ p by omega)
    have := gain_of_survival hn hh
    omega
  have h1 := Nat.pow_le_pow_right (by decide : 0<3) hk
  rw [pow_succ] at h1
  have h2 : 9*2^H ≤ 4*3^shortcutOddCount H n := by omega
  have hlow := shortcutSlope_mul_le_shortcutIterate H n
  rw [shortcutSlope_eq_three_pow,he] at hlow
  have hu := FirstHighVisit.upward_bound m j
  have hv : (3/2:ℝ)^j ≤ (3/2)^2 := pow_le_pow_right₀ (by norm_num) hj
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at hv
  have hu' : 3^j * 2^2 ≤ (3:ℕ)^2*2^j := by exact_mod_cast hv
  have hcap : 4*(shortcutStep^[j] m+1) ≤ 9*(m+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^j)
    nlinarith only [hu,Nat.mul_le_mul_right (m+1) hu']
  have hbound : 9*n ≤ 4*shortcutStep^[j] m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^H)
    linarith only [Nat.mul_le_mul_right n h2,hlow]
  omega

#print axioms sharp_often
#print axioms three
#print axioms every_length
#print axioms eight
end CollatzConjecture.SharpVisitor
