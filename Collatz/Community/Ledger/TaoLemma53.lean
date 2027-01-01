import Mathlib
import Collatz.Community.Ledger.TaoValuationLogLaw

/-! # Tao, Lemma 5.3, with an explicit constant (step L9 of @mali's plan, note n-93d5570df3)

`T` is a finite set of odd `M` that pass below `x` at exactly the step `k = j + 1`:
`Syr^(j+1) M ≤ x < Syr^j M`. If `3^(q+j+1) ≤ √x`, then in every residue class mod `3^q`,
`3^q · Σ 1/M ≤ 5`. This is Tao's `c_n(X) ≪ 1`, with `q = n - m0`, `j + 1 = m0` (`n ≤ n0` gives
`3^n ≤ x^0.16`).

Tao splits according to the size of `2^{a_{[1,m0]}}`; here the two lower bounds for `M` are combined
through their geometric mean, which needs no case distinction. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical

lemma vl_succ (j : ℕ) : ∀ (N : ℕ), Odd N →
    ∃ a : ℕ+, vl (j + 1) N = vl j N ++ [a] ∧
      2 ^ (a : ℕ) * (syracuse^[j + 1]) N = 3 * (syracuse^[j]) N + 1 := by
  induction j with
  | zero =>
    intro N hN
    refine ⟨⟨syracuseExponent N, syracuseExponent_pos_of_odd hN⟩, ?_, ?_⟩
    · simp only [vl, dif_pos hN]; rfl
    · exact two_pow_syracuseExponent_mul_syracuse N
  | succ j ih =>
    intro N hN
    obtain ⟨a, h1, h2⟩ := ih (syracuse N) (syracuse_odd N)
    refine ⟨a, ?_, h2⟩
    simp only [vl, dif_pos hN, dif_pos (syracuse_odd N)] at h1 ⊢
    exact congrArg (List.cons _) h1

/-- `3^j N ≤ 2^w Syr^j N ≤ 3^j N + 2^w 3^j`. -/
lemma iterate_bounds (j N : ℕ) (hN : Odd N) :
    (3 : ℝ) ^ j * N ≤ 2 ^ taoTupleWeight (vl j N) * ((syracuse^[j]) N : ℝ) ∧
    2 ^ taoTupleWeight (vl j N) * ((syracuse^[j]) N : ℝ) ≤
      3 ^ j * N + 2 ^ taoTupleWeight (vl j N) * 3 ^ j := by
  rw [vl, dif_pos hN]
  set l := syracuseValuationPNatList j N hN
  have hlen : l.length = j := vl_length j N hN
  have h := syracuse_iterate_eq_taoAffList j N hN
  rw [taoAffList_closed, hlen] at h
  change (((syracuse^[j]) N : ℕ) : ℚ) = 3 ^ j / 2 ^ taoTupleWeight l * N + taoOffsetList l at h
  have ho := taoOffsetList_le_three_pow_length l
  rw [hlen] at ho
  have ho0 : ∀ as : List ℕ+, 0 ≤ taoOffsetList as := by
    intro as
    induction as with
    | nil => simp [taoOffsetList]
    | cons a as ih => rw [taoOffsetList]; positivity
  have hp : (0 : ℚ) < 2 ^ taoTupleWeight l := by positivity
  have e : (2 : ℚ) ^ taoTupleWeight l * ((syracuse^[j]) N : ℕ) =
      3 ^ j * N + 2 ^ taoTupleWeight l * taoOffsetList l := by
    rw [h]; field_simp
  have c1 : (3 : ℚ) ^ j * N ≤ 2 ^ taoTupleWeight l * ((syracuse^[j]) N : ℕ) := by
    rw [e]; have := mul_nonneg hp.le (ho0 l); linarith
  have c2 : (2 : ℚ) ^ taoTupleWeight l * ((syracuse^[j]) N : ℕ) ≤
      3 ^ j * N + 2 ^ taoTupleWeight l * 3 ^ j := by
    rw [e]; have := mul_le_mul_of_nonneg_left ho hp.le; linarith
  exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩

/-- The three size constraints on `M`, given its valuations `l ++ [a]`. -/
lemma size_bounds {j M : ℕ} {x : ℝ} (hM : Odd M) (hx : 2 * (3 : ℝ) ^ j ≤ x)
    (h1 : ((syracuse^[j + 1]) M : ℝ) ≤ x) (h2 : x < ((syracuse^[j]) M : ℝ))
    {a : ℕ+} (ha : vl (j + 1) M = vl j M ++ [a])
    (he : 2 ^ (a : ℕ) * (syracuse^[j + 1]) M = 3 * (syracuse^[j]) M + 1) :
    (3 : ℝ) ^ (j + 1) * M ≤ 2 ^ (taoTupleWeight (vl j M) + a) * x ∧
    2 ^ taoTupleWeight (vl j M) * x ≤ 2 * 3 ^ j * M ∧
    (2 : ℝ) ^ (taoTupleWeight (vl j M) + a) ≤ 8 * 3 ^ j * M := by
  obtain ⟨b1, b2⟩ := iterate_bounds j M hM
  set w := taoTupleWeight (vl j M)
  set P : ℝ := ((syracuse^[j]) M : ℝ)
  have he' : (2 : ℝ) ^ (a : ℕ) * ((syracuse^[j + 1]) M : ℝ) = 3 * P + 1 := by
    have := congrArg (Nat.cast (R := ℝ)) he
    push_cast at this; exact this
  have hw : (0 : ℝ) < 2 ^ w := by positivity
  have h3 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  have hP1 : 1 ≤ P := by linarith
  have hhalf : (2 : ℝ) ^ w * P ≤ 2 * 3 ^ j * M := by
    have := mul_le_mul_of_nonneg_left (show 2 * (3 : ℝ) ^ j ≤ P by linarith) hw.le
    linarith
  have hS1 : (1 : ℝ) ≤ ((syracuse^[j + 1]) M : ℝ) := by
    have : 0 < (syracuse^[j + 1]) M := by
      rw [Function.iterate_succ_apply']; exact syracuse_pos _
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · calc (3 : ℝ) ^ (j + 1) * M = 3 * (3 ^ j * M) := by ring
      _ ≤ 2 ^ w * (3 * P + 1) := by linarith
      _ = 2 ^ w * 2 ^ (a : ℕ) * ((syracuse^[j + 1]) M : ℝ) := by rw [← he']; ring
      _ ≤ 2 ^ w * 2 ^ (a : ℕ) * x := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [pow_add]
  · exact (mul_le_mul_of_nonneg_left h2.le hw.le).trans hhalf
  · have ha4 : (2 : ℝ) ^ (a : ℕ) ≤ 4 * P := by
      have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 ^ (a : ℕ)) hS1
      linarith
    calc (2 : ℝ) ^ (w + a) = 2 ^ w * 2 ^ (a : ℕ) := pow_add _ _ _
      _ ≤ 2 ^ w * (4 * P) := mul_le_mul_of_nonneg_left ha4 hw.le
      _ ≤ _ := by linarith

/-- Weight of the last valuation in the final sum. -/
noncomputable def hw (a : ℕ) : ℝ := 4 / 3 * (√2)⁻¹ ^ a + a * (1 / 2) ^ a / 2

lemma hw_nonneg (a : ℕ) : 0 ≤ hw a := by unfold hw; positivity

/-- One valuation list contributes at most `2^{-w} h(a)`. -/
lemma one_list {j q w a z : ℕ} {x : ℝ} (hx : (3 : ℝ) ^ (q + j + 1) ≤ √x) (ha : 1 ≤ a)
    (T : Finset ℕ) (hpos : ∀ M ∈ T, 0 < M)
    (hz : ∀ M ∈ T, M % (2 ^ (w + a + 1) * 3 ^ q) = z % (2 ^ (w + a + 1) * 3 ^ q))
    (hU : ∀ M ∈ T, (3 : ℝ) ^ (j + 1) * M ≤ 2 ^ (w + a) * x)
    (hL1 : ∀ M ∈ T, 2 ^ w * x ≤ 2 * 3 ^ j * M)
    (hL2 : ∀ M ∈ T, (2 : ℝ) ^ (w + a) ≤ 8 * 3 ^ j * M) :
    (3 : ℝ) ^ q * ∑ M ∈ T, (1 : ℝ) / M ≤ (1 / 2) ^ w * hw a := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨M', hM'⟩
  · rw [Finset.sum_empty, mul_zero]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (hw_nonneg a)
  have hsx : 0 < √x := lt_of_lt_of_le (pow_pos (by norm_num) _) hx
  have hx0 : 0 < x := Real.sqrt_pos.mp hsx
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0.le
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 0 < √2 := by positivity
  -- lower and upper cut-offs
  set L1 : ℝ := 2 ^ w * x / (2 * 3 ^ j)
  set L0 : ℝ := 2 ^ w * √2 ^ a * √x / (4 * 3 ^ j)
  set U : ℝ := 2 ^ (w + a) * x / 3 ^ (j + 1)
  have L1p : 0 < L1 := by positivity
  have L0p : 0 < L0 := div_pos (mul_pos (mul_pos (by positivity) (pow_pos s2p a)) hsx) (by positivity)
  have mL1 : ∀ M ∈ T, L1 ≤ M := fun M h => by
    rw [div_le_iff₀ (by positivity)]; linarith [hL1 M h]
  have mL0 : ∀ M ∈ T, L0 ≤ M := fun M h => by
    rw [div_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : (2 ^ w * √2 ^ a * √x) ^ 2 = (2 ^ w * x) * 2 ^ (w + a) := by
      have : (√2 ^ a) ^ 2 = 2 ^ a := by rw [← pow_mul, mul_comm, pow_mul, s2]
      rw [mul_pow, mul_pow, this, hsq, pow_add]; ring
    rw [e1]
    calc _ ≤ (2 * 3 ^ j * (M : ℝ)) * (8 * 3 ^ j * M) :=
          mul_le_mul (hL1 M h) (hL2 M h) (by positivity) (by positivity)
      _ = _ := by ring
  have mU : ∀ M ∈ T, (M : ℝ) ≤ U := fun M h => by
    rw [le_div_iff₀ (by positivity)]; linarith [hU M h]
  set M0 := ⌈max L1 L0⌉₊
  set M1 := ⌊U⌋₊
  have hM0 : 0 < M0 := Nat.ceil_pos.mpr (lt_max_of_lt_left L1p)
  have r0 : ∀ M ∈ T, M0 ≤ M := fun M h => Nat.ceil_le.mpr (max_le (mL1 M h) (mL0 M h))
  have r1 : ∀ M ∈ T, M ≤ M1 := fun M h => Nat.le_floor (mU M h)
  have h01 : M0 ≤ M1 := (r0 M' hM').trans (r1 M' hM')
  have M0p : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have M1p : (0 : ℝ) < M1 := by exact_mod_cast hM0.trans_le h01
  set Q := 2 ^ (w + a + 1) * 3 ^ q
  have hsum : ∑ M ∈ T, (1 : ℝ) / M ≤ 1 / M0 + 1 / (Q : ℝ) * Real.log ((M1 : ℝ) / M0) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun M h => ?_)
      (fun _ _ _ => by positivity)) (sum_inv_residue_le Q z M0 M1 (by positivity) hM0 h01)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨r0 M h, r1 M h⟩, hz M h⟩
  -- the boundary term
  have t1 : (3 : ℝ) ^ q * (1 / M0) ≤ (1 / 2) ^ w * (4 / 3 * (√2)⁻¹ ^ a) := by
    have hl : L0 ≤ M0 := (le_max_right _ _).trans (Nat.le_ceil _)
    calc (3 : ℝ) ^ q * (1 / M0) ≤ 3 ^ q * (1 / L0) := by gcongr
      _ = (4 / 3) * (3 ^ (q + j + 1) / √x) * ((1 / 2) ^ w * (√2)⁻¹ ^ a) := by
          simp only [L0]
          rw [show q + j + 1 = q + (j + 1) by ring, pow_add, pow_succ, one_div, one_div, inv_pow,
            inv_pow]
          field_simp
      _ ≤ (4 / 3) * 1 * ((1 / 2) ^ w * (√2)⁻¹ ^ a) := by
          gcongr; rw [div_le_one hsx]; exact hx
      _ = _ := by ring
  -- the logarithmic term
  have t2 : (3 : ℝ) ^ q * (1 / (Q : ℝ) * Real.log ((M1 : ℝ) / M0)) ≤
      (1 / 2) ^ w * (a * (1 / 2) ^ a / 2) := by
    have hr : (M1 : ℝ) / M0 ≤ 2 ^ a := by
      rw [div_le_iff₀ M0p]
      have hl : L1 ≤ M0 := (le_max_left _ _).trans (Nat.le_ceil _)
      calc (M1 : ℝ) ≤ U := Nat.floor_le (by positivity)
        _ = 2 ^ a * L1 * (2 / 3) := by
            simp only [U, L1]; rw [pow_add, pow_succ]; field_simp
        _ ≤ 2 ^ a * L1 := by
            have : (0 : ℝ) ≤ 2 ^ a * L1 := by positivity
            linarith
        _ ≤ _ := by gcongr
    have hlog : Real.log ((M1 : ℝ) / M0) ≤ a := by
      calc _ ≤ Real.log (2 ^ a) := Real.log_le_log (by positivity) hr
        _ = a * Real.log 2 := Real.log_pow _ _
        _ ≤ a * 1 := by
            have := Real.log_two_lt_d9
            gcongr; linarith
        _ = _ := mul_one _
    calc _ ≤ (3 : ℝ) ^ q * (1 / (Q : ℝ) * a) := by gcongr
      _ = _ := by
          simp only [Q]; push_cast
          rw [pow_succ, pow_add, one_div_pow, one_div_pow]; field_simp
  calc _ ≤ (3 : ℝ) ^ q * (1 / M0 + 1 / (Q : ℝ) * Real.log ((M1 : ℝ) / M0)) := by gcongr
    _ = 3 ^ q * (1 / M0) + 3 ^ q * (1 / (Q : ℝ) * Real.log ((M1 : ℝ) / M0)) := mul_add _ _ _
    _ ≤ _ := (add_le_add t1 t2).trans (le_of_eq (by unfold hw; ring))

/-! ### Summing over the lists -/

lemma hw_sum (b : ℕ) : ∑ i : Fin b, hw ((i : ℕ) + 1) ≤ 5 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => hw (i + 1))]
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have lo : 1.41 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hi : √2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv : (√2)⁻¹ = √2 / 2 := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]; linarith
  have key : ∀ b : ℕ, ∑ i ∈ Finset.range b, hw (i + 1) =
      4 / 3 * (√2 + 1) * (1 - (√2 / 2) ^ b) + (2 - (b + 2) * (1 / 2) ^ b) / 2 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ, ih]; unfold hw; rw [hinv, pow_succ (√2 / 2), pow_succ (1 / 2 : ℝ)]
      push_cast
      linear_combination (4 / 3 * (√2 / 2) ^ b * (1 / 2)) * s2
  rw [key]
  have p1 : 0 ≤ (√2 / 2) ^ b := by positivity
  have p2 : 0 ≤ ((b : ℝ) + 2) * (1 / 2) ^ b := by positivity
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ √2 + 1) p1]

/-- Every list of length `n` and weight `≤ b` is some `ls p`. -/
lemma exists_ls {n b : ℕ} (l : List ℕ+) (hl : l.length = n) (hb : taoTupleWeight l ≤ b) :
    ∃ p : Fin n → Fin b, ls p = l := by
  subst hl
  have hle : ∀ i : Fin l.length, ((l.get i : ℕ+) : ℕ) ≤ b := fun i => by
    rw [weight_eq] at hb
    exact (List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.get_mem l i))).trans hb
  refine ⟨fun i => ⟨(l.get i : ℕ) - 1, by have := hle i; have := (l.get i).pos; omega⟩, ?_⟩
  unfold ls
  conv_rhs => rw [← List.ofFn_get l]
  congr 1; funext i
  apply PNat.eq
  have := (l.get i).pos
  simp only [Nat.succPNat_coe]; omega

lemma sum_box (j b : ℕ) : ∑ p : Fin (j + 1) → Fin b,
    (∏ i : Fin j, (1 / 2 : ℝ) ^ ((p i.castSucc : ℕ) + 1)) * hw ((p (Fin.last j) : ℕ) + 1) ≤ 5 := by
  let f : Fin (j + 1) → Fin b → ℝ := fun i c =>
    if i = Fin.last j then hw ((c : ℕ) + 1) else (1 / 2 : ℝ) ^ ((c : ℕ) + 1)
  have e : ∀ p : Fin (j + 1) → Fin b,
      (∏ i : Fin j, (1 / 2 : ℝ) ^ ((p i.castSucc : ℕ) + 1)) * hw ((p (Fin.last j) : ℕ) + 1) =
      ∏ i, f i (p i) := fun p => by
    rw [Fin.prod_univ_castSucc]; simp [f, Fin.castSucc_ne_last]
  simp_rw [e]
  have h := Finset.prod_univ_sum (fun _ : Fin (j + 1) => (Finset.univ : Finset (Fin b))) f
  rw [Fintype.piFinset_univ] at h
  rw [← h, Fin.prod_univ_castSucc]
  have h1 : ∑ c, f (Fin.last j) c ≤ 5 := by simpa [f] using hw_sum b
  have h0 : 0 ≤ ∑ c, f (Fin.last j) c :=
    Finset.sum_nonneg fun c _ => by simp only [f, if_true]; exact hw_nonneg _
  have h2 : ∏ i : Fin j, ∑ c, f i.castSucc c ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun c _ => ?_) (fun i _ => ?_)
    · simp only [f, Fin.castSucc_ne_last, if_false]; positivity
    · simp only [f, Fin.castSucc_ne_last, if_false]; rw [half_sum]
      have : (0 : ℝ) ≤ (1 / 2) ^ b := by positivity
      linarith
  calc _ ≤ 1 * ∑ c, f (Fin.last j) c := mul_le_mul_of_nonneg_right h2 h0
    _ ≤ 5 := by linarith

/-- **Tao, Lemma 5.3, explicit.** -/
theorem tao_lemma53 (j q : ℕ) (x : ℝ) (hx : (3 : ℝ) ^ (q + j + 1) ≤ √x) (T : Finset ℕ)
    (hT : ∀ M ∈ T, Odd M ∧ ((syracuse^[j + 1]) M : ℝ) ≤ x ∧ x < ((syracuse^[j]) M : ℝ)) (X : ℕ) :
    (3 : ℝ) ^ q * ∑ M ∈ T.filter (fun M => M % 3 ^ q = X % 3 ^ q), (1 : ℝ) / M ≤ 5 := by
  have hx2 : 2 * (3 : ℝ) ^ j ≤ x := by
    have h1 : (1 : ℝ) ≤ 3 ^ q := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
    have h3 : 3 * (3 : ℝ) ^ j ≤ √x := by
      refine le_trans ?_ hx
      rw [show q + j + 1 = q + (j + 1) by ring, pow_add, pow_succ]
      nlinarith
    have hx0 : 0 < x := Real.sqrt_pos.mp (by linarith)
    nlinarith [Real.sq_sqrt hx0.le]
  set T' := T.filter (fun M => M % 3 ^ q = X % 3 ^ q)
  set b := T'.sup (fun M => taoTupleWeight (vl (j + 1) M))
  have hcover : ∀ M ∈ T', ∃ p : Fin (j + 1) → Fin b, ls p = vl (j + 1) M := fun M h => by
    refine exists_ls _ ?_ (Finset.le_sup (f := fun M => taoTupleWeight (vl (j + 1) M)) h)
    have hM := (hT M (Finset.mem_filter.mp h).1).1
    rw [vl, dif_pos hM]; exact vl_length _ _ _
  have h1 : ∑ M ∈ T', (1 : ℝ) / M ≤ ∑ p : Fin (j + 1) → Fin b,
      ∑ M ∈ T'.filter (fun M => ls p = vl (j + 1) M), (1 : ℝ) / M := by
    simp_rw [Finset.sum_filter _ _ ]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun M h => ?_
    obtain ⟨p, hp⟩ := hcover M h
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun p : Fin (j + 1) → Fin b => if ls p = vl (j + 1) M then (1 : ℝ) / M else 0)
      (fun p _ => by split_ifs <;> positivity) (Finset.mem_univ p))
    simp only [hp, if_true]; exact le_rfl
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun p _ => ?_).trans (sum_box j b)
  -- one list
  let l' : List ℕ+ := ls (fun i : Fin j => p i.castSucc)
  let a : ℕ+ := Nat.succPNat (p (Fin.last j))
  have hls : ls p = l' ++ [a] := by
    simp only [ls, l', a]; rw [List.ofFn_succ', List.concat_eq_append]
  have hwt : taoTupleWeight (ls p) = taoTupleWeight l' + a := by
    rw [hls, weight_eq, weight_eq, List.map_append, List.sum_append]; simp
  obtain ⟨r, -, hrlt, hr⟩ := valuationList_eq_iff_residue (ls p)
  have hlen : (ls p).length = j + 1 := by simp [ls]
  have hcop : Nat.Coprime (2 ^ (taoTupleWeight l' + a + 1)) (3 ^ q) :=
    Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder hcop r X
  rw [← pow_weight_ls (1 / 2 : ℝ) (fun i : Fin j => p i.castSucc)]
  have hdata : ∀ M ∈ T'.filter (fun M => ls p = vl (j + 1) M), Odd M ∧
      M % 3 ^ q = X % 3 ^ q ∧ ls p = vl (j + 1) M ∧
      ((syracuse^[j + 1]) M : ℝ) ≤ x ∧ x < ((syracuse^[j]) M : ℝ) := fun M h => by
    simp only [T', Finset.mem_filter] at h
    exact ⟨(hT M h.1.1).1, h.1.2, h.2, (hT M h.1.1).2⟩
  have hsize : ∀ M ∈ T'.filter (fun M => ls p = vl (j + 1) M),
      (3 : ℝ) ^ (j + 1) * M ≤ 2 ^ (taoTupleWeight l' + a) * x ∧
      2 ^ taoTupleWeight l' * x ≤ 2 * 3 ^ j * M ∧
      (2 : ℝ) ^ (taoTupleWeight l' + a) ≤ 8 * 3 ^ j * M := fun M h => by
    obtain ⟨hM, -, hl, s1, s2⟩ := hdata M h
    obtain ⟨a', ha', he⟩ := vl_succ j M hM
    have hh : l' ++ [a] = vl j M ++ [a'] := by rw [← hls, hl, ha']
    obtain ⟨q1, q2⟩ := List.append_inj' hh rfl
    have q3 : a = a' := by simpa using q2
    have := size_bounds hM hx2 s1 s2 ha' he
    rw [← q1, ← q3] at this
    exact this
  refine one_list (z := z) hx a.pos _ (fun M h => (hdata M h).1.pos) (fun M h => ?_)
    (fun M h => (hsize M h).1) (fun M h => (hsize M h).2.1) (fun M h => (hsize M h).2.2)
  obtain ⟨hM, hX, hl, -, -⟩ := hdata M h
  have c1 : M ≡ z [MOD 2 ^ (taoTupleWeight l' + a + 1)] := by
    have h5 : syracuseValuationPNatList (ls p).length M hM = ls p := by
      rw [hlen, hl, vl, dif_pos hM]
    have h6 := (hr M hM).mp h5
    rw [hwt] at h6 hrlt
    refine Nat.ModEq.trans ?_ hz1.symm
    unfold Nat.ModEq; rw [h6, Nat.mod_eq_of_lt hrlt]
  have c2 : M ≡ z [MOD 3 ^ q] := Nat.ModEq.trans hX hz2.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨c1, c2⟩

/-- Tao's `c_n` (5.23), as a function on `ZMod (3^q)`, `q = n - m0`. -/
noncomputable def cn (q : ℕ) (T : Finset ℕ) (X : ZMod (3 ^ q)) : ℝ :=
  (3 : ℝ) ^ q * ∑ M ∈ T.filter (fun M : ℕ => (M : ZMod (3 ^ q)) = X), (1 : ℝ) / M

/-- `|c_n| ≤ 5`: the hypothesis on the weight in `syrac_transfer_six`. -/
theorem abs_cn_le (j q : ℕ) (x : ℝ) (hx : (3 : ℝ) ^ (q + j + 1) ≤ √x) (T : Finset ℕ)
    (hT : ∀ M ∈ T, Odd M ∧ ((syracuse^[j + 1]) M : ℝ) ≤ x ∧ x < ((syracuse^[j]) M : ℝ))
    (X : ZMod (3 ^ q)) : |cn q T X| ≤ 5 := by
  have : NeZero (3 ^ q) := ⟨by positivity⟩
  unfold cn
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))]
  refine le_trans (le_of_eq ?_) (tao_lemma53 j q x hx T hT X.val)
  congr 1
  refine sum_filter_iff fun M => ?_
  conv_lhs => rw [← ZMod.natCast_zmod_val X]
  exact ZMod.natCast_eq_natCast_iff _ _ _

end CollatzConjecture.TaoTransfer
