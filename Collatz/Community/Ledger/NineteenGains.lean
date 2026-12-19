import Collatz.Community.Ledger.RivalReciprocal

/-!
Bound the reciprocal sum of every positive-gain prefix by geometric
packing in blocks of 19, using the neighbours 8/5 and 11/7.
There is no enumeration of parity words.
-/
namespace CollatzConjecture.NineteenGains
open Function Finset CommonContinuation ParityGainSum LongClockDescent
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section

theorem spaced {d : ℕ} (hd : 0<d) (hu : d<19) (k : ℕ) :
    20*2^d ≤ 19*3^k ∨ 20*3^k ≤ 19*2^d := by
  let u : ℤ := 8*(k:ℤ)-5*d
  let v : ℤ := 11*(k:ℤ)-7*d
  let A := 7*Real.log 3-11*Real.log 2
  let B := 8*Real.log 2-5*Real.log 3
  let e := Real.log 20 - Real.log 19
  have he : 0 < e := sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have ha : e ≤ A := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<20*2^11)
      (by norm_num : (20:ℝ)*2^11 ≤ 19*3^7)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow] at hh
    unfold e A
    push_cast at hh
    linarith only [hh]
  have hb : e ≤ B := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<20*3^5)
      (by norm_num : (20:ℝ)*3^5 ≤ 19*2^8)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow] at hh
    unfold e B
    push_cast at hh
    linarith only [hh]
  have hf : (k:ℝ)*Real.log 3 - (d:ℝ)*Real.log 2 = (u:ℝ)*A + (v:ℝ)*B := by
    unfold A B u v
    push_cast
    ring
  by_cases hi : 5*d < 8*k
  · left
    have hu' : (1:ℝ) ≤ u := by exact_mod_cast (show 1≤u by unfold u; omega)
    have hv' : (0:ℝ) ≤ v := by exact_mod_cast (show 0≤v by unfold v; omega)
    have hh : e ≤ (k:ℝ)*Real.log 3 - (d:ℝ)*Real.log 2 := by
      rw [hf]
      exact le_add_of_le_of_nonneg (ha.trans (le_mul_of_one_le_left (he.le.trans ha) hu'))
        (mul_nonneg hv' (he.le.trans hb))
    have hw : (20:ℝ)*2^d ≤ 19*3^k := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow]
      unfold e at hh
      linarith only [hh]
    exact_mod_cast hw
  · right
    have hu' : (u:ℝ) ≤ 0 := by exact_mod_cast (show u≤0 by unfold u; omega)
    have hv' : (v:ℝ) ≤ -1 := by exact_mod_cast (show v≤ -1 by unfold v; omega)
    have hh : (k:ℝ)*Real.log 3 - (d:ℝ)*Real.log 2 ≤ -e := by
      rw [hf]
      have h1 := mul_nonpos_of_nonpos_of_nonneg hu' (he.le.trans ha)
      have h2 := mul_le_mul_of_nonneg_right hv' (he.le.trans hb)
      linarith only [h1,h2,hb]
    have hw : (20:ℝ)*3^k ≤ 19*2^d := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_pow,Real.log_pow]
      unfold e at hh
      linarith only [hh]
    exact_mod_cast hw

theorem pack {r : ℝ} (hr : 0 ≤ r) (f : ℕ → ℝ) (S : Finset ℕ) {M : ℝ}
    (hb : ∀ i ∈ S, f i ≤ M)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≤ r*f j ∨ f j ≤ r*f i) :
    (∑ i ∈ S, f i) ≤ M * ∑ j ∈ range S.card, r^j := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hm⟩ := exists_max_image S f h
    have hh : ∀ j ∈ S.erase i, f j ≤ r*M := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      rcases hp j hj i hi hne with ht|ht
      · exact ht.trans (mul_le_mul_of_nonneg_left (hb i hi) hr)
      · exact (hm j hj).trans (ht.trans (mul_le_mul_of_nonneg_left (hb j hj) hr))
    have hs := ih (S.erase i) (erase_ssubset hi) hh
      (fun j hj k hk => hp j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    rw [← add_sum_erase _ _ hi, ← card_erase_add_one hi,sum_range_succ']
    simp_rw [pow_succ',pow_zero,← Finset.mul_sum]
    linarith only [hs,hb i hi]

theorem block (x s L a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hg : ∀ i<L, 1 ≤ gain (s+i) x)
    (hs : ∀ d, 0<d → d<L → ∀ k : ℕ,
      a*2^d ≤ b*3^k ∨ a*3^k ≤ b*2^d) :
    weight (s+L) x ≤ weight s x + ∑ i ∈ range L, ((b:ℝ)/a)^i := by
  let f := fun i => 1/gain (s+i) x
  have hap : (0:ℝ)<a := by exact_mod_cast ha
  have hr (i j : ℕ) (hj : j<L) (hi : i<j) :
      f i ≤ ((b:ℝ)/a)*f j ∨ f j ≤ ((b:ℝ)/a)*f i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    have hd := hs d (by omega) (by omega) (shortcutOddCount d (shortcutStep^[s+i] x))
    have he : gain (s+(i+d)) x = gain (s+i) x * gain d (shortcutStep^[s+i] x) := by
      rw [← add_assoc,gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
    unfold f
    rw [he,gain_formula d]
    have hpos := gain_pos (s+i) x
    rcases hd with h|h
    · right
      field_simp
      have hh : (a:ℝ)*2^d ≤ (b:ℝ)*3^shortcutOddCount d (shortcutStep^[s+i] x) :=
        by exact_mod_cast h
      linarith only [hh]
    · left
      field_simp
      have hh : (a:ℝ)*3^shortcutOddCount d (shortcutStep^[s+i] x) ≤ (b:ℝ)*2^d :=
        by exact_mod_cast h
      linarith only [hh]
  have hf : ∀ i ∈ range L, f i ≤ 1 := by
    intro i hi
    unfold f
    rw [div_le_iff₀ (gain_pos _ _),one_mul]
    exact hg _ (mem_range.mp hi)
  have ht := pack (show 0 ≤ (b:ℝ)/a by positivity) f (range L) hf (by
    intro i hi j hj he
    rcases lt_or_gt_of_ne he with h|h
    · exact hr _ _ (mem_range.mp hj) h
    · exact (hr _ _ (mem_range.mp hi) h).symm)
  rw [card_range,one_mul] at ht
  rw [weight,sum_range_add]
  exact add_le_add le_rfl ht

theorem whole {x : ℕ} (hg : ∀ i<101, 1 ≤ gain i x) : weight 101 x < 669/10 := by
  have hh (s : ℕ) (h : s+19 ≤ 101) : weight (s+19) x ≤ weight s x + 12453/1000 := by
    apply (block x s 19 20 19 (by norm_num) (by norm_num)
      (fun i hi => hg _ (by omega)) (fun _ hd hu => spaced hd hu)).trans
    apply add_le_add le_rfl
    norm_num [sum_range_succ]
  have first : weight 6 x ≤ 46/10 := by
    have hf := block x 0 6 100 89 (by norm_num) (by norm_num) (fun i hi => hg _ (by omega)) (by
      intro d hd hu k
      rcases EightVisitPacking.adjacent hd (by omega) k with h|h
      · left; omega
      · right; omega)
    rw [Nat.zero_add,show weight 0 x = 0 by simp [weight],zero_add] at hf
    apply hf.trans
    norm_num [sum_range_succ]
  have a := hh 6 (by norm_num)
  have b := hh 25 (by norm_num)
  have c := hh 44 (by norm_num)
  have d := hh 63 (by norm_num)
  have e := hh 82 (by norm_num)
  norm_num only [Nat.reduceAdd] at a b c d e
  linarith only [a,b,c,d,e,first]

/-- Even the fastest growing prefix pays this much in its first nine steps. -/
theorem unavoidable (m j : ℕ) (hj : 9≤j) : (29/10:ℝ) ≤ weight j m := by
  have hb : (∑ i ∈ range 9, (2:ℝ)^i/3^i) ≤ weight 9 m := by
    rw [odd_count_sum]
    apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (shortcutOddCount_le i m))
  have ht : weight 9 m ≤ weight j m :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj)
      (fun i _ _ => (one_div_pos.mpr (gain_pos _ _)).le)
  apply le_trans _ (hb.trans ht)
  norm_num [sum_range_succ]

#print axioms spaced
#print axioms block
#print axioms whole
#print axioms unavoidable
end
end CollatzConjecture.NineteenGains
