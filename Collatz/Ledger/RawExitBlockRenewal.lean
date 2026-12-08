import Collatz.Ledger.ShortcutEndpointResidue

/-! # Finite renewal over physical dyadic source blocks -/

namespace CollatzConjecture

open Finset Function

noncomputable def blockWindowMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, f (i+1))/(N : ℝ)

noncomputable def blockProgressionMean (f : ℕ → ℝ) (q a J : ℕ) : ℝ :=
  (∑ j ∈ range J, f (a+q*j))/(J : ℝ)

private theorem sum_positive_block_progressions (f : ℕ → ℝ) {q : ℕ}
    (hq : 0 < q) (J : ℕ) :
    (∑ i ∈ range (q*J), f (i+1)) = ∑ r ∈ range q, ∑ j ∈ range J, f (r+1+q*j) := by
  have hprod : (∑ ij ∈ (range q).product (range J), f (ij.1+1+q*ij.2)) =
      ∑ r ∈ range q, ∑ j ∈ range J, f (r+1+q*j) :=
    sum_product' (range q) (range J) (fun r j => f (r+1+q*j))
  rw [← hprod]
  symm
  have hquot (r j : ℕ) (hr : r < q) : (r+q*j)/q = j := by
    rw [Nat.mul_comm q j, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr, zero_add]
  apply sum_bij (fun ij _ => ij.1+q*ij.2)
  · rintro ⟨r, j⟩ h
    obtain ⟨hr, hj⟩ := mem_product.mp h
    have hr' := mem_range.mp hr
    have hj' : j+1 ≤ J := Nat.succ_le_of_lt (mem_range.mp hj)
    have hlim := Nat.mul_le_mul_left q hj'
    rw [Nat.mul_succ] at hlim
    apply mem_range.mpr
    change r+q*j < q*J
    omega
  · rintro ⟨r, j⟩ h ⟨r', j'⟩ h' he
    have hr := mem_range.mp (mem_product.mp h).1
    have hr' := mem_range.mp (mem_product.mp h').1
    change r+q*j = r'+q*j' at he
    have hj : j = j' := (hquot r j hr).symm.trans ((congrArg (fun n : ℕ => n/q) he).trans (hquot r' j' hr'))
    subst j'
    exact Prod.ext (Nat.add_right_cancel he) rfl
  · intro i hi
    have hJ : i/q < J := (Nat.div_lt_iff_lt_mul hq).2 (by simpa [Nat.mul_comm] using mem_range.mp hi)
    exact ⟨(i%q,i/q), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), mem_range.mpr hJ⟩,
      Nat.mod_add_div i q⟩
  · rintro ⟨r, j⟩ _
    exact congrArg f (by omega : r+1+q*j = r+q*j+1)

/-- Averaging all positive residue representatives gives exactly the ordinary
block average. There is no unmatched endpoint in a complete block. -/
theorem blockWindowMean_eq_progression_average (f : ℕ → ℝ) {q : ℕ}
    (hq : 0 < q) (J : ℕ) :
    blockWindowMean f (q*J) = (∑ r ∈ range q, blockProgressionMean f q (r+1) J)/(q : ℝ) := by
  unfold blockWindowMean blockProgressionMean
  rw [sum_positive_block_progressions f hq J, ← sum_div, Nat.cast_mul, div_div, mul_comm (J : ℝ)]

private theorem abs_progressionMean_sub_blockWindow_le (f : ℕ → ℝ) {q a J : ℕ}
    (hq : 0 < q) {e : ℝ}
    (h : ∀ b, 0 < b → b ≤ q → |blockProgressionMean f q a J - blockProgressionMean f q b J| ≤ e) :
    |blockProgressionMean f q a J - blockWindowMean f (q*J)| ≤ e := by
  rw [blockWindowMean_eq_progression_average f hq J]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiff : blockProgressionMean f q a J -
    (∑ i ∈ range q, blockProgressionMean f q (i+1) J)/(q : ℝ) =
    (∑ i ∈ range q, (blockProgressionMean f q a J - blockProgressionMean f q (i+1) J))/(q : ℝ) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hqR]
  apply (div_le_iff₀ hqR).2
  calc
    _ ≤ ∑ i ∈ range q, |blockProgressionMean f q a J - blockProgressionMean f q (i+1) J| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range q, e := sum_le_sum (fun i hi => h (i+1) (by omega) (Nat.succ_le_of_lt (mem_range.mp hi)))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- Full odd-source fibres contract to a binomially weighted collection of
unweighted window means once an all-residues shift bound is supplied. The
function can be the indicator of an unrestricted future hit. -/
theorem shortcut_odd_fullBlock_renewal_bound {m : ℕ} (hm : 0 < m) (J : ℕ) (f : ℕ → ℝ)
    (e : ℕ → ℝ)
    (hshift : ∀ k a b : ℕ, 0 < a → a ≤ 3^k → 0 < b → b ≤ 3^k →
      |blockProgressionMean f (3^k) a J - blockProgressionMean f (3^k) b J| ≤ e k) :
    |blockWindowMean (fun n => if Odd n then f (shortcutStep^[m] n) else 0) (2^m*J) -
     blockWindowMean (fun r => if Odd r then blockWindowMean f (3^shortcutOddCount m r*J) else 0) (2^m)| ≤
      blockWindowMean (fun r => if Odd r then e (shortcutOddCount m r) else 0) (2^m) := by
  let P := 2^m
  have hP : 0 < P := by dsimp [P]; positivity
  have heven : Even P := by
    dsimp only [P]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ]
    exact ⟨2^t, by ring⟩
  have hpar (r j : ℕ) : Odd (r+P*j) ↔ Odd r := by
    obtain ⟨v, hv⟩ := heven
    rw [show P*j = 2*(v*j) by rw [hv]; ring, Nat.odd_iff, Nat.odd_iff]
    omega
  let A (r : ℕ) := if Odd r then blockProgressionMean f (3^shortcutOddCount m r) (shortcutStep^[m] r) J else 0
  let B (r : ℕ) := if Odd r then blockWindowMean f (3^shortcutOddCount m r*J) else 0
  let E (r : ℕ) := if Odd r then e (shortcutOddCount m r) else 0
  have hA : blockWindowMean (fun n => if Odd n then f (shortcutStep^[m] n) else 0) (P*J) =
      blockWindowMean A P := by
    rw [blockWindowMean_eq_progression_average _ hP J]
    unfold blockWindowMean
    congr 1
    apply sum_congr rfl
    intro r _
    change (∑ j ∈ range J, if Odd (r+1+P*j) then f (shortcutStep^[m] (r+1+P*j)) else 0)/(J : ℝ) = A (r+1)
    by_cases hr : Odd (r+1)
    · rw [show A (r+1) = blockProgressionMean f (3^shortcutOddCount m (r+1)) (shortcutStep^[m] (r+1)) J
        from ite_eq_left hr]
      unfold blockProgressionMean
      apply congrArg (fun b : ℝ => b/(J : ℝ))
      apply sum_congr rfl
      intro j _
      rw [ite_eq_left ((hpar (r+1) j).mpr hr)]
      dsimp only [P]
      rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    · rw [show A (r+1) = 0 from ite_eq_right hr]
      have hsum : (∑ j ∈ range J, if Odd (r+1+P*j) then f (shortcutStep^[m] (r+1+P*j)) else 0) = 0 := by
        apply sum_eq_zero
        intro j _
        exact ite_eq_right (fun h => hr ((hpar (r+1) j).mp h))
      rw [hsum, zero_div]
  change |blockWindowMean (fun n => if Odd n then f (shortcutStep^[m] n) else 0) (P*J) -
    blockWindowMean B P| ≤ blockWindowMean E P
  rw [hA]
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  unfold blockWindowMean
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hP']
  apply div_le_div_of_nonneg_right _ hP'.le
  calc
    _ ≤ ∑ i ∈ range P, |A (i+1)-B (i+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      by_cases ho : Odd (i+1)
      · have hc := shortcut_endpoint_pos_le_three_pow (M := m) (n := i+1) (by omega)
          (show i+1 ≤ 2^m from Nat.succ_le_of_lt (mem_range.mp hi))
        simp only [A, B, E, ho, ite_true]
        exact abs_progressionMean_sub_blockWindow_le f (by positivity)
          (fun b hb hbl => hshift _ _ b hc.1 hc.2 hb hbl)
      · simp [A, B, E, ho]

/-- Omitting a terminal incomplete block changes a bounded mean by at most
the fraction of omitted slots, including the change in normalization. -/
theorem blockWindowMean_truncate_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    |blockWindowMean f N - blockWindowMean f M| ≤ ((N-M : ℕ) : ℝ)/(N : ℝ) := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hMN
  let a := ∑ i ∈ range M, f (i+1)
  let b := ∑ i ∈ range D, f (M+i+1)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < (M : ℝ)+(D : ℝ) := by positivity
  have ha : 0 ≤ a := sum_nonneg (fun _ _ => (hf _).1)
  have haM : a ≤ (M : ℝ) := by
    calc
      a ≤ ∑ _i ∈ range M, (1:ℝ) := sum_le_sum (fun _ _ => (hf _).2)
      _ = _ := by simp
  have hb : 0 ≤ b := sum_nonneg (fun _ _ => (hf _).1)
  have hbD : b ≤ (D : ℝ) := by
    calc
      b ≤ ∑ _i ∈ range D, (1:ℝ) := sum_le_sum (fun _ _ => (hf _).2)
      _ = _ := by simp
  have hc : 0 ≤ (D : ℝ)*(a/(M : ℝ)) := by positivity
  have hcD : (D : ℝ)*(a/(M : ℝ)) ≤ D := by
    calc
      _ ≤ (D : ℝ)*1 := mul_le_mul_of_nonneg_left ((div_le_one hM').2 haM) (by positivity)
      _ = _ := mul_one _
  have hdiff : (a+b)/((M : ℝ)+(D : ℝ)) - a/(M : ℝ) =
      (b-(D : ℝ)*(a/(M : ℝ)))/((M : ℝ)+(D : ℝ)) := by
    field_simp
    ring
  unfold blockWindowMean
  rw [sum_range_add, Nat.cast_add, show M+D-M=D by omega]
  change |(a+b)/((M : ℝ)+(D : ℝ)) - a/(M : ℝ)| ≤ (D : ℝ)/((M : ℝ)+(D : ℝ))
  rw [hdiff, abs_div, abs_of_pos hN']
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hb, hcD],
    by linarith only [hbD, hc]⟩) hN'.le

/-- For a dyadic quotient `J` there are at most a `1/J` fraction of
unmatched source slots. -/
theorem blockWindowMean_dyadic_quotient_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (m N : ℕ) (hJ : 0 < N/2^m) :
    |blockWindowMean f N - blockWindowMean f (2^m*(N/2^m))| ≤ 1/((N/2^m : ℕ) : ℝ) := by
  let J := N/2^m
  let Q := 2^m*J
  have hQ : 0 < Q := Nat.mul_pos (by positivity) hJ
  have hdiv := Nat.mod_add_div N (2^m)
  change N%(2^m)+Q=N at hdiv
  have hQN : Q ≤ N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hQ.trans_le hQN
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hr : N-Q < 2^m := by
    have heq : N-Q=N%(2^m) := by omega
    rw [heq]
    exact Nat.mod_lt _ (by positivity)
  apply (blockWindowMean_truncate_le f hf hQ hQN).trans
  apply (div_le_div_iff₀ hN hJ').2
  simp only [one_mul]
  exact_mod_cast (Nat.mul_le_mul_right J hr.le).trans hQN

#print axioms blockWindowMean_eq_progression_average
#print axioms shortcut_odd_fullBlock_renewal_bound
#print axioms blockWindowMean_truncate_le
#print axioms blockWindowMean_dyadic_quotient_le

end CollatzConjecture
