import Collatz.Community.Ledger.FourStretchCosts
import Collatz.Community.Ledger.FourStretchBudgets
import Collatz.Community.Ledger.FourPeriodicCuts
import Collatz.Community.Ledger.FourStretchEndgame

namespace CollatzConjecture.FourStretchFinal
open Function TwoBlockWords ThreeStretchPhysical ThreeStretchWords
open FourStretchPhysical FourStretchBudgets FourStretchCosts FourPeriodicCuts
open scoped BigOperators

private noncomputable def center (pi qi pj qj : ℝ) : ℝ :=
  max pj qj + (qi+3*pi/8 + (qj+3*pj/8) - max pj qj)/3

private theorem p_div (A m : ℕ) (u : List ℕ) : FourStretchCosts.p u m / A = pWord A m u := by
  unfold FourStretchCosts.p pWord; ring
private theorem q_div (A m : ℕ) (u : List ℕ) : FourStretchCosts.q u m / A = qWord A m u := rfl
private theorem center_div (A m n : ℕ) (i j : List ℕ) :
    central i j m n / A = center (pWord A m i) (qWord A m i) (pWord A n j) (qWord A n j) := by
  rw [← p_div,← p_div,← q_div,← q_div]
  have hmax : max (FourStretchCosts.p j n) (FourStretchCosts.q j n) / A =
      max (FourStretchCosts.p j n / A) (FourStretchCosts.q j n / A) := by
    rcases le_total (FourStretchCosts.p j n) (FourStretchCosts.q j n) with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg A))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h (Nat.cast_nonneg A))]
  simp only [central,FourStretchCosts.s,FourStretchCosts.w,center,← hmax]
  ring
private theorem cut_first (p q : Fin 4 → ℝ) (i : Fin 4) : cutCost p q i 0 =
    p (i+2)+p (i+3)+center (p i) (q i) (p (i+1)) (q (i+1)) := by
  rw [cutCost_eq]; unfold center; rw [add_assoc]; fin_cases i <;> rfl
private theorem cut_mid (p q : Fin 4 → ℝ) (i : Fin 4) : cutCost p q i 1 =
    q (i+1)+p (i+3)+center (p i) (q i) (p (i+2)) (q (i+2)) := by
  rw [cutCost_eq]; unfold center; rw [add_assoc]; fin_cases i <;> rfl
private theorem cut_last (p q : Fin 4 → ℝ) (i : Fin 4) : cutCost p q i 2 =
    q (i+1)+q (i+2)+center (p i) (q i) (p (i+3)) (q (i+3)) := by
  rw [cutCost_eq]; unfold center; rw [add_assoc]; fin_cases i <;> rfl

private theorem selected_costs (A e r G : ℕ) (U : Fin 4 → List ℕ) (m : Fin 4 → ℕ) (i : Fin 4)
    (hA : 0 < A) (hm : ∀ j, 3 ≤ m j) (hu : ∀ j x, x ∈ U j → 0 < x)
    (hG : bits G ≤ (e:ℝ) + (3/8:ℝ)*((r:ℝ)*Real.logb 2 3))
    (hLP : ∀ o, gapF A e + 3*gapG A r/8 +
      cutCost (fun j => pWord A (m j) (U j)) (fun j => qWord A (m j) (U j)) i o ≤ 37195697/37197000) :
    let F₁ := factorFirst (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m (i+1)) (m (i+2)) (m (i+3))
    let F₂ := factorMiddle (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m (i+1)) (m (i+2)) (m (i+3))
    let F₃ := factorLast (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m (i+1)) (m (i+2)) (m (i+3))
    bits G + bits F₁ ≤ (37195697/37197000:ℝ)*A ∧
    bits G + bits F₂ ≤ (37195697/37197000:ℝ)*A ∧
    bits G + bits F₃ ≤ (37195697/37197000:ℝ)*A := by
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  obtain ⟨hf,hs,ht⟩ := all_three_costs (U i) (U (i+1)) (U (i+2)) (U (i+3))
    (m i) (m (i+1)) (m (i+2)) (m (i+3))
    (hm _) (hm _) (hm _) (hm _) (hu _) (hu _) (hu _) (hu _)
  have f0 := hLP 0
  have f1 := hLP 1
  have f2 := hLP 2
  rw [cut_first] at f0
  rw [cut_mid] at f1
  rw [cut_last] at f2
  rw [← center_div] at f0 f1 f2
  simp only [← p_div,← q_div,gapF,gapG] at f0 f1 f2
  have combine {F : ℕ} {a b c : ℝ} (hl : bits F ≤ a+b+c)
      (hz : (e:ℝ)/A+3*((r:ℝ)*Real.logb 2 3/A)/8+(a/A+b/A+c/A) ≤ 37195697/37197000) :
      bits G + bits F ≤ (37195697/37197000:ℝ)*A := by
    have h' : ((e:ℝ)+(3/8:ℝ)*((r:ℝ)*Real.logb 2 3)+a+b+c)/(A:ℝ) ≤ 37195697/37197000 := by
      convert hz using 1; ring
    linarith only [(div_le_iff₀ hA').mp h',hG,hl]
  exact ⟨combine hf f0,combine hs f1,combine ht f2⟩

/-- A physical word whose four gaps use at most 1/150 of the clock has this small
relative positive denominator, without any period or minimum-height input. -/
theorem physical_four_denominator (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = fourWord u v w t a b c d l m n h)
    (hsmall : 150*(a.sum+b.sum+c.sum+d.sum) ≤ (oddWord x k).sum) :
    let A := (oddWord x k).sum
    ((2:ℝ)^A - 3^k)/2^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A) := by
  let W := fourWord u v w t a b c d l m n h
  let A := W.sum
  let D := cycleDenominator (oddWord x k)
  let G := L a*L b*L c*L d
  let e := a.sum+b.sum+c.sum+d.sum
  let r := a.length+b.length+c.length+d.length
  let U : Fin 4 → List ℕ := ![u,v,w,t]
  let m₀ : Fin 4 → ℕ := ![l,m,n,h]
  let P : Fin 4 → ℝ := fun j => pWord A (m₀ j) (U j)
  let Q : Fin 4 → ℝ := fun j => qWord A (m₀ j) (U j)
  obtain ⟨hd,h0,h1,h2,h3⟩ := physical_four_charge_bounds x k l m n h u v w t a b c d
    hx hp hu hv hw ht (by omega) (by omega) (by omega) (by omega) hword
  have hz : ∀ z ∈ W, 0 < z := by simpa only [W,← hword] using oddWord_positive x k hx
  have hdW : 0 < cycleDenominator W := by simpa only [W,← hword] using hd
  have strict := four_word_counts_strict _ _ _ _ _ _ _ _ _ _ _ _ hu hv hw ht hdW
  have hA : 0 < A := by change 0 < W.sum; change l+m+n+h < W.sum at strict; omega
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  have small : 150*e ≤ A := by simpa only [A,W,e,← hword] using hsmall
  have boundf : gapF A e ≤ 1/150 := by
    apply (div_le_iff₀ hA').mpr
    have hs : (150:ℝ)*e ≤ A := by exact_mod_cast small
    linarith
  obtain ⟨pu,pv,pw,pt,pa,pb,pc,pd⟩ := (fourWord_positive_iff u v w t a b c d l m n h
    (by omega) (by omega) (by omega) (by omega)).mp hz
  obtain ⟨hP,hQ,hRatio,hf,hg,hgf,hps,hqs⟩ := four_word_budgets u v w t a b c d l m n h
    hu hv hw ht (by omega) (by omega) (by omega) (by omega) hz hdW
  have hp0 : ∀ j, 0 ≤ P j := by intro j; fin_cases j <;> first | exact hP 0 | exact hP 1 | exact hP 2 | exact hP 3
  have hq0 : ∀ j, 0 ≤ Q j := by intro j; fin_cases j <;> first | exact hQ 0 | exact hQ 1 | exact hQ 2 | exact hQ 3
  have hpr : ∀ j, 5*P j/8 ≤ Q j := by intro j; fin_cases j <;> first | exact hRatio 0 | exact hRatio 1 | exact hRatio 2 | exact hRatio 3
  have ps : (∑ j, P j)+gapG A r ≤ 1 := by rw [Fin.sum_univ_four]; change pWord A l u + pWord A m v + pWord A n w + pWord A h t + gapG A r ≤ 1; exact hps
  have qs : (∑ j, Q j)+gapF A e ≤ 1 := by rw [Fin.sum_univ_four]; change qWord A l u + qWord A m v + qWord A n w + qWord A h t + gapF A e ≤ 1; exact hqs.le
  obtain ⟨i,hi⟩ := normalized_four_cut_bound P Q (gapF A e) (gapG A r)
    hp0 hq0 hf hg hpr ps qs boundf hgf
  have muc (i : Fin 4) : 3 ≤ m₀ i := by fin_cases i <;> first | exact hl | exact hm | exact hn | exact hh
  have upos (i : Fin 4) : ∀ z ∈ U i, 0 < z := by fin_cases i <;> first | exact pu | exact pv | exact pw | exact pt
  have gb := four_gap_bits a b c d (positive_word_length_le_sum _ pa) (positive_word_length_le_sum _ pb)
    (positive_word_length_le_sum _ pc) (positive_word_length_le_sum _ pd)
  obtain ⟨b1,b2,b3⟩ := selected_costs A e r G U m₀ i hA muc upos gb hi
  obtain ⟨c0,c1,c2,c3⟩ := four_charge_coefficients_sharp strict hl hm hn hh
  let co := 2*(4+m₀ (i+1)+m₀ (i+2)+m₀ (i+3))
  let F₁ := factorFirst (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m₀ (i+1)) (m₀ (i+2)) (m₀ (i+3))
  let F₂ := factorMiddle (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m₀ (i+1)) (m₀ (i+2)) (m₀ (i+3))
  let F₃ := factorLast (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m₀ (i+1)) (m₀ (i+2)) (m₀ (i+3))
  have coef : co ≤ 2*A := by dsimp only [co]; fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3
  have raw : D ≤ ((co*G*max F₁ (max F₂ F₃):ℕ):ℤ) := by
    dsimp only [co,F₁,F₂,F₃]
    fin_cases i
    · exact h0
    · convert h1 using 1; unfold cutCharge; congr 2; dsimp [U,m₀,G]; ring
    · convert h2 using 1; unfold cutCharge; congr 2; dsimp [U,m₀,G]; ring
    · convert h3 using 1; unfold cutCharge; congr 2; dsimp [U,m₀,G]; ring
  have posL (s : List ℕ) : 0 < L s := by unfold L ThreeStretchWords.P; positivity
  have posP (s : List ℕ) : 0 < ThreeStretchWords.P s := by unfold ThreeStretchWords.P; positivity
  have posQ (s : List ℕ) : 0 < ThreeStretchWords.Q s := by unfold ThreeStretchWords.Q; positivity
  have posM (s : List ℕ) : 0 < M s := (posP s).trans_le (le_max_left _ _)
  have gpos : 0 < G := by dsimp [G]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (posL a) (posL b)) (posL c)) (posL d)
  have v1 : 0 < F₁ := by
    dsimp [F₁,factorFirst]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (posM _) _) (pow_pos (posP _) _)) (pow_pos (posP _) _)) (posL _)) (posL _)
  have v2 : 0 < F₂ := by
    dsimp [F₂,factorMiddle]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (posQ _) _) (pow_pos (posM _) _)) (pow_pos (posP _) _)) (posL _)) (posL _)
  have v3 : 0 < F₃ := by
    dsimp [F₃,factorLast]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (posQ _) _) (pow_pos (posQ _) _)) (pow_pos (posM _) _)) (posL _)) (posL _)
  have res := charge_bits_to_bound raw coef gpos v1 v2 v3 b1 b2 b3
  simpa only [D,A,W,← hword, cycleDenominator,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,oddWord_length] using res
end CollatzConjecture.FourStretchFinal
#print axioms CollatzConjecture.FourStretchFinal.physical_four_denominator

namespace CollatzConjecture.FourStretchFinal
open Function TwoBlockWords ThreeStretchPhysical ThreeStretchWords
open FourStretchPhysical FourStretchBudgets FourPeriodicCuts BinaryAlphabet

/-- The rotated word's root is the observed odd iterate at the same date. -/
theorem observed_phase_height (x k : ℕ) (hp : minimalPeriod oddStep x = k)
    (i : Fin (oddWord x k).length) :
    phaseHeight (oddWord x k) i = oddStep^[i.val] x := by
  let W := oddWord x k
  let A := W.take i.val
  let B := W.drop i.val
  have hcut : W = A++B := (List.take_append_drop i.val W).symm
  have hal : A.length = i.val := by
    simp [A,List.length_take]
    exact i.isLt.le
  have hk : oddStep^[k] x = x := hp ▸ isPeriodicPt_minimalPeriod oddStep x
  have hh := oddWord_at_cut x k A B hk hcut
  rw [hal] at hh
  have hnext : oddStep^[k] (oddStep^[i.val] x) = oddStep^[i.val] x := by
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,hk]
  have ha := oddWord_affine (oddStep^[i.val] x) k
  rw [hnext,hh] at ha
  have hrot : W.rotate i.val = B ++ A := by
    rw [List.rotate_eq_drop_append_take_mod,Nat.mod_eq_of_lt i.isLt]
  have hne : B++A ≠ [] := by
    intro he
    have le := congrArg List.length he
    rw [← hrot, List.length_rotate, List.length_nil] at le
    have hi := i.isLt
    change i.val < W.length at hi
    omega
  have hroot := cycleRoot_of_affineWord hne ha
  change ((cycleRoot (W.rotate i.val)).num).toNat = _
  rw [hrot,hroot]
  simp

private theorem actual_root_data (x k : ℕ) (hp : minimalPeriod oddStep x = k) (hk : 1 < k) :
    0 < cycleDenominator (oddWord x k) ∧ (cycleRoot (oddWord x k)).den = 1 ∧
    cycleRoot (oddWord x k) ≠ 1 := by
  have ha := oddWord_affine x k
  have hclose : oddStep^[k] x = x := hp ▸ isPeriodicPt_minimalPeriod oddStep x
  rw [hclose] at ha
  have hn : oddWord x k ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [oddWord_length] at hh
    omega
  have hr := cycleRoot_of_affineWord hn ha
  have hx1 : x ≠ 1 := by
    intro he
    have hf : IsPeriodicPt oddStep 1 1 := by
      change 4 / 2^((2^2 : ℕ).factorization 2) = 1
      rw [Nat.factorization_pow_self Nat.prime_two]
      decide
    have hh := hf.minimalPeriod_le (by decide : 0<1)
    rw [he] at hp
    omega
  exact ⟨cycleDenominator_pos_of_affineWord hn ha,by simp [hr],by rw [hr]; exact_mod_cast hx1⟩

private theorem four_word_period_nontrivial (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hu : u ≠ []) (hl : 3 ≤ l) (hword : oddWord x k = fourWord u v w t a b c d l m n h) :
    1 < k := by
  have hw' := congrArg List.length hword
  rw [oddWord_length, fourWord_length] at hw'
  have huu := Nat.mul_le_mul_left l (List.length_pos_iff.mpr hu)
  simp only [Nat.mul_one] at huu
  omega

private theorem weaken_bound {A k : ℕ}
    (h : ((2:ℝ)^A-3^k)/2^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A)) :
    ((2:ℝ)^A-3^k)/2^A ≤ 14*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A) :=
  h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α:=ℝ) A]) (by positivity))

/-- A period floor, an actual orbit-height floor, or finite convergence below 2^40
suffices for the four-stretch uncovered-clock conclusion. -/
theorem physical_four_uncovered_clock (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = fourWord u v w t a b c d l m n h)
    (hfloor : 2^20 ≤ k ∨ (∀ j < k, 2^40 ≤ oddStep^[j] x) ∨ CycleHeightGap.LowConverges (2^40)) :
    (oddWord x k).sum < 150*(a.sum+b.sum+c.sum+d.sum) := by
  have kpos := four_word_period_nontrivial x k l m n h u v w t a b c d hu hl hword
  obtain ⟨hd,hi,hnon⟩ := actual_root_data x k hp kpos
  have hk : 2^20 ≤ k := by
    rcases hfloor with h|h|h
    · exact h
    · simpa only [oddWord_length] using period_floor_of_phase_floor (oddWord x k) hd hi (fun i => by
        rw [observed_phase_height x k hp i]
        exact h i.val (by simpa only [oddWord_length] using i.isLt))
    · simpa only [oddWord_length] using period_floor_of_low_converges h (oddWord x k)
        (oddWord_positive x k hx) hd hi hnon
  apply four_stretch_uncovered_clock _ _ _ hk
  · have hnat : (3:ℕ)^(oddWord x k).length < 2^(oddWord x k).sum := by exact_mod_cast sub_pos.mp hd
    simpa only [oddWord_length] using hnat
  · intro small
    exact weaken_bound (physical_four_denominator x k l m n h u v w t a b c d hx hp hu hv hw ht hl hm hn hh hword small)

/-- No lower-height/period assumption is needed for this explicit finite residual. -/
theorem physical_four_finite_residual (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = fourWord u v w t a b c d l m n h)
    (hsmall : 150*(a.sum+b.sum+c.sum+d.sum) ≤ (oddWord x k).sum) :
    3631 ≤ k ∧ k < 2^20 ∧ (oddWord x k).sum ≤ 1661952 ∧
      ∃ j < k, oddStep^[j] x < 2^40 := by
  obtain ⟨hd,hi,hnon⟩ := actual_root_data x k hp
    (four_word_period_nontrivial x k l m n h u v w t a b c d hu hl hword)
  have bound := weaken_bound (physical_four_denominator x k l m n h u v w t a b c d hx hp hu hv hw ht hl hm hn hh hword hsmall)
  obtain ⟨hlo,hhi,hs,i,hit⟩ := four_cut_finite_residual (oddWord x k) (oddWord_positive x k hx) hd hi hnon
    (by simpa only [oddWord_length] using bound)
  rw [observed_phase_height x k hp i] at hit
  exact ⟨by simpa only [oddWord_length] using hlo,by simpa only [oddWord_length] using hhi,hs,
    i.val,by simpa only [oddWord_length] using i.isLt,hit⟩

end CollatzConjecture.FourStretchFinal
#print axioms CollatzConjecture.FourStretchFinal.observed_phase_height
#print axioms CollatzConjecture.FourStretchFinal.physical_four_uncovered_clock
#print axioms CollatzConjecture.FourStretchFinal.physical_four_finite_residual
