import Collatz.Community.Ledger.FourStretchPhysical

namespace CollatzConjecture.FourStretchBudgets
open Function TwoBlockWords ThreeStretchPhysical ThreeStretchWords

def fourWord (u v w t a b c d : List ℕ) (l m n h : ℕ) : List ℕ :=
  blockPow u l ++ a ++ blockPow v m ++ b ++ blockPow w n ++ c ++ blockPow t h ++ d

theorem fourWord_length (u v w t a b c d : List ℕ) (l m n h : ℕ) :
    (fourWord u v w t a b c d l m n h).length =
      l*u.length+m*v.length+n*w.length+h*t.length+(a.length+b.length+c.length+d.length) := by
  simp only [fourWord,List.length_append,length_blockPow]; omega

theorem fourWord_sum (u v w t a b c d : List ℕ) (l m n h : ℕ) :
    (fourWord u v w t a b c d l m n h).sum =
      l*u.sum+m*v.sum+n*w.sum+h*t.sum+(a.sum+b.sum+c.sum+d.sum) := by
  simp only [fourWord,List.sum_append,sum_blockPow]; omega

theorem fourWord_positive_iff (u v w t a b c d : List ℕ) (l m n h : ℕ)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) :
    (∀ x ∈ fourWord u v w t a b c d l m n h, 0 < x) ↔
      (∀ x ∈ u, 0 < x) ∧ (∀ x ∈ v, 0 < x) ∧ (∀ x ∈ w, 0 < x) ∧ (∀ x ∈ t, 0 < x) ∧
      (∀ x ∈ a, 0 < x) ∧ (∀ x ∈ b, 0 < x) ∧ (∀ x ∈ c, 0 < x) ∧ (∀ x ∈ d, 0 < x) := by
  simp only [fourWord,List.forall_mem_append,mem_blockPow_iff hl,mem_blockPow_iff hm,
    mem_blockPow_iff hn,mem_blockPow_iff hh]
  tauto

noncomputable def pWord (A m : ℕ) (u : List ℕ) : ℝ := (m:ℝ)*u.length*Real.logb 2 3/A
noncomputable def qWord (A m : ℕ) (u : List ℕ) : ℝ := (m:ℝ)*u.sum/A
noncomputable def gapF (A e : ℕ) : ℝ := (e:ℝ)/A
noncomputable def gapG (A r : ℕ) : ℝ := (r:ℝ)*Real.logb 2 3/A

theorem lg3_nonneg : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)

theorem lg3_eight_fifths : 5 * Real.logb 2 3 ≤ 8 := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (y:=(2:ℝ)^8)
    (by positivity) (by norm_num)
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),Nat.cast_ofNat,mul_one] using h

theorem positive_denominator_power_budget {s : List ℕ} (hd : 0 < cycleDenominator s) :
    (s.length:ℝ) * Real.logb 2 3 ≤ s.sum := by
  have hz : (3:ℤ)^s.length ≤ (2:ℤ)^s.sum := by
    unfold cycleDenominator at hd
    omega
  have hR : (3:ℝ)^s.length ≤ (2:ℝ)^s.sum := by exact_mod_cast hz
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) hR
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using h

theorem four_word_counts (u v w t a b c d : List ℕ) (l m n h : ℕ)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hz : ∀ x ∈ fourWord u v w t a b c d l m n h, 0 < x) :
    let A := (fourWord u v w t a b c d l m n h).sum
    0 < A ∧ l+m+n+h ≤ A := by
  obtain ⟨pu,pv,pw,pt,_,_,_,_⟩ := (fourWord_positive_iff _ _ _ _ _ _ _ _ _ _ _ _ hl hm hn hh).mp hz
  have one (s : List ℕ) (hs : s ≠ []) (hp : ∀ x ∈ s, 0 < x) : 1 ≤ s.sum :=
    (List.length_pos_iff.mpr hs).trans_le (positive_word_length_le_sum _ hp)
  have hu' := Nat.mul_le_mul_left l (one u hu pu)
  have hv' := Nat.mul_le_mul_left m (one v hv pv)
  have hw' := Nat.mul_le_mul_left n (one w hw pw)
  have ht' := Nat.mul_le_mul_left h (one t ht pt)
  simp only [Nat.mul_one] at hu' hv' hw' ht'
  dsimp only
  rw [fourWord_sum]
  omega

theorem charge_coefficient {m n h A : ℕ} (hA : 0 < A) (hs : m+n+h ≤ A) :
    2*(4+m+n+h) ≤ 14*A := by omega

theorem p_nonneg (A m : ℕ) (u : List ℕ) : 0 ≤ pWord A m u :=
  div_nonneg (mul_nonneg (by positivity) lg3_nonneg) (by positivity)
theorem q_nonneg (A m : ℕ) (u : List ℕ) : 0 ≤ qWord A m u := by
  unfold qWord; positivity

theorem word_ratio (A m : ℕ) (u : List ℕ) (hu : u.length ≤ u.sum) :
    5*pWord A m u/8 ≤ qWord A m u := by
  have hu' : (u.length:ℝ) ≤ u.sum := by exact_mod_cast hu
  have hc := mul_le_mul_of_nonneg_left lg3_eight_fifths
    (show 0 ≤ (m:ℝ)*(u.length:ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ (m:ℝ) by positivity)
  unfold pWord qWord
  calc
    _ = (5*((m:ℝ)*u.length)*Real.logb 2 3/8)/A := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hc,hh]) (by positivity)

theorem gap_ratio (A r e : ℕ) (hr : r ≤ e) : gapG A r ≤ 8*gapF A e/5 := by
  have hr' : (r:ℝ) ≤ e := by exact_mod_cast hr
  have hc := mul_le_mul_of_nonneg_left lg3_eight_fifths (show 0 ≤ (r:ℝ) by positivity)
  unfold gapG gapF
  calc
    _ ≤ (8*(e:ℝ)/5)/A := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- The actual count and length identities become exactly the LP simplex budgets. -/
theorem four_word_budgets (u v w t a b c d : List ℕ) (l m n h : ℕ)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hz : ∀ x ∈ fourWord u v w t a b c d l m n h, 0 < x)
    (hd : 0 < cycleDenominator (fourWord u v w t a b c d l m n h)) :
    let A := (fourWord u v w t a b c d l m n h).sum
    let p : Fin 4 → ℝ := ![pWord A l u,pWord A m v,pWord A n w,pWord A h t]
    let q : Fin 4 → ℝ := ![qWord A l u,qWord A m v,qWord A n w,qWord A h t]
    let f := gapF A (a.sum+b.sum+c.sum+d.sum)
    let g := gapG A (a.length+b.length+c.length+d.length)
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, 5*p i/8 ≤ q i) ∧
      0 ≤ f ∧ 0 ≤ g ∧ g ≤ 8*f/5 ∧
      p 0+p 1+p 2+p 3+g ≤ 1 ∧ q 0+q 1+q 2+q 3+f = 1 := by
  let W := fourWord u v w t a b c d l m n h
  let A := W.sum
  have hA := (four_word_counts _ _ _ _ _ _ _ _ _ _ _ _ hu hv hw ht hl hm hn hh hz).1
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hs : ((l:ℝ)*u.sum + m*v.sum + n*w.sum + h*t.sum +
      (a.sum+b.sum+c.sum+d.sum:ℕ)) = A := by exact_mod_cast (fourWord_sum u v w t a b c d l m n h).symm
  have hlw : ((l:ℝ)*u.length+m*v.length+n*w.length+h*t.length+
      (a.length+b.length+c.length+d.length:ℕ)) = W.length := by
    exact_mod_cast (fourWord_length u v w t a b c d l m n h).symm
  have hpow : (W.length:ℝ)*Real.logb 2 3 ≤ A := positive_denominator_power_budget hd
  obtain ⟨pu,pv,pw,pt,pa,pb,pc,pd⟩ := (fourWord_positive_iff _ _ _ _ _ _ _ _ _ _ _ _ hl hm hn hh).mp hz
  have hgap : a.length+b.length+c.length+d.length ≤ a.sum+b.sum+c.sum+d.sum := by
    gcongr <;> apply positive_word_length_le_sum <;> assumption
  refine ⟨?_,?_,?_,by unfold gapF; positivity,?_,gap_ratio _ _ _ hgap,?_,?_⟩
  · intro i; fin_cases i <;> apply p_nonneg
  · intro i; fin_cases i <;> apply q_nonneg
  · intro i; fin_cases i <;> apply word_ratio <;> apply positive_word_length_le_sum <;> assumption
  · exact div_nonneg (mul_nonneg (by positivity) lg3_nonneg) (by positivity)
  · change pWord A l u + pWord A m v + pWord A n w + pWord A h t + gapG A _ ≤ 1
    unfold pWord gapG
    rw [← add_div,← add_div,← add_div,← add_div]
    apply (div_le_one hA').mpr
    convert hpow using 1
    linear_combination (Real.logb 2 3)*hlw
  · change qWord A l u + qWord A m v + qWord A n w + qWord A h t + gapF A _ = 1
    unfold qWord gapF
    rw [← add_div,← add_div,← add_div,← add_div,hs]
    exact div_self hA'.ne'

/-- All four observed cut coefficients actually cost at most 2(A+1). -/
theorem four_charge_coefficients {A l m n h : ℕ} (hs : l+m+n+h ≤ A)
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h) :
    2*(4+m+n+h) ≤ 2*(A+1) ∧ 2*(4+n+h+l) ≤ 2*(A+1) ∧
    2*(4+h+l+m) ≤ 2*(A+1) ∧ 2*(4+l+m+n) ≤ 2*(A+1) := by omega

/-- Every observed word of a genuine positive odd period supplies the positivity
and denominator hypotheses required by the normalized LP budgets. -/
theorem observed_budget_inputs {x k : ℕ} {W : List ℕ}
    (hx : Odd x) (hper : minimalPeriod oddStep x = k) (hk : 0 < k)
    (hword : oddWord x k = W) :
    (∀ e ∈ W, 0 < e) ∧ 0 < cycleDenominator W ∧ W.length = k := by
  subst W
  have hne : oddWord x k ≠ [] := by
    intro h
    have he := congrArg List.length h
    simp [oddWord_length] at he
    omega
  have hret : oddStep^[k] x = x := hper ▸ isPeriodicPt_minimalPeriod oddStep x
  have ha := oddWord_affine x k
  rw [hret] at ha
  exact ⟨oddWord_positive x k hx,cycleDenominator_pos_of_affineWord hne ha,oddWord_length x k⟩

/-- Strict positivity of the common denominator supplies the extra date that pays
the fourth gap in the coefficient, even when the omitted stretch has exactly three copies. -/
theorem four_word_counts_strict (u v w t a b c d : List ℕ) (l m n h : ℕ)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hd : 0 < cycleDenominator (fourWord u v w t a b c d l m n h)) :
    l+m+n+h < (fourWord u v w t a b c d l m n h).sum := by
  let W := fourWord u v w t a b c d l m n h
  have hlt : W.length < W.sum := by
    by_contra! h₀
    have hc : (2:ℤ)^W.sum ≤ 3^W.length := (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) h₀).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    change 0 < (2:ℤ)^W.sum - 3^W.length at hd
    omega
  apply lt_of_le_of_lt _ hlt
  change l+m+n+h ≤ (fourWord u v w t a b c d l m n h).length
  have i := Nat.mul_le_mul_left l (List.length_pos_iff.mpr hu)
  have j := Nat.mul_le_mul_left m (List.length_pos_iff.mpr hv)
  have f := Nat.mul_le_mul_left n (List.length_pos_iff.mpr hw)
  have g := Nat.mul_le_mul_left h (List.length_pos_iff.mpr ht)
  simp only [Nat.mul_one] at i j f g
  rw [fourWord_length]
  omega

theorem four_charge_coefficients_sharp {A l m n h : ℕ} (hs : l+m+n+h < A)
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h) :
    2*(4+m+n+h) ≤ 2*A ∧ 2*(4+n+h+l) ≤ 2*A ∧
    2*(4+h+l+m) ≤ 2*A ∧ 2*(4+l+m+n) ≤ 2*A := by omega

end CollatzConjecture.FourStretchBudgets
#print axioms CollatzConjecture.FourStretchBudgets.charge_coefficient
#print axioms CollatzConjecture.FourStretchBudgets.four_word_budgets

#print axioms CollatzConjecture.FourStretchBudgets.four_word_counts_strict
#print axioms CollatzConjecture.FourStretchBudgets.observed_budget_inputs
