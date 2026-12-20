import Collatz.Community.Ledger.ExactArrival

/- An exact bulk restriction on the full parity sequence of a simple path.
   Each date contributes its own reciprocal gain. -/
namespace CollatzConjecture.ParityGainSum
open Function Finset CommonContinuation ExactArrival ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

def weight (h n : ℕ) : ℝ := ∑ i ∈ range h, 1 / gain i n

private theorem step (x : ℕ) :
    4*(shortcutStep x : ℝ)+1 = gain 1 x * (4*x+2) := by
  by_cases he : Even x
  · have heq : 2 * (shortcutStep x:ℝ) = x := by
      exact_mod_cast (show 2*shortcutStep x=x by
        rw [shortcutStep,ite_eq_left he]; rw [Nat.even_iff] at he; omega)
    have hg : gain 1 x = 1/2 := by simp [gain,shortcutSlope,he]
    rw [hg]
    linarith
  have heq : 2 * (shortcutStep x:ℝ) = 3*x+1 := by
    exact_mod_cast (show 2*shortcutStep x=3*x+1 by
      rw [shortcutStep,ite_eq_right he]; rw [Nat.even_iff] at he; omega)
  have hg : gain 1 x = 3/2 := by norm_num [gain,shortcutSlope,he]
  rw [hg]
  linarith

theorem exact_sum (h n : ℕ) :
    4*(shortcutStep^[h] n:ℝ)+1 = gain h n * (4*n+1+weight h n) := by
  induction h with
  | zero => simp [gain,weight,shortcutSlope]
  | succ h ih =>
    have hg : gain (h+1) n = gain h n * gain 1 (shortcutStep^[h] n) := by
      unfold gain
      rw [shortcutSlope_add,Nat.cast_mul,pow_add]
      ring
    have hw : weight (h+1) n = weight h n + 1/gain h n := sum_range_succ _ _
    rw [iterate_succ_apply',step,hg,hw]
    have hp := gain_pos h n
    rw [show 4*(shortcutStep^[h] n:ℝ)+2 = (4*(shortcutStep^[h] n:ℝ)+1)+1 by ring,ih]
    field_simp
    ring

theorem price_sum (h n : ℕ) :
    4*price h n + 1/gain h n = 4*n+1+weight h n := by
  rw [price,← mul_div_assoc,←add_div,exact_sum,mul_div_cancel_left₀ _ (gain_pos _ _).ne']

theorem odd_count_sum (h n : ℕ) :
    weight h n = ∑ i ∈ range h, (2:ℝ)^i/3^shortcutOddCount i n := by
  apply sum_congr rfl
  intro i _
  rw [gain_formula,one_div,inv_div]

/-- A prefix ending on a first visit with no earlier smaller merger
    must respect the full reciprocal gain budget. -/
theorem bounded {n h B d : ℕ} (hc : Scale B d) (hn : 3*2^B ≤ n) (hno : ¬ MeetsSmaller n)
    (hf : ∀ i < h, shortcutStep^[i] n ≠ shortcutStep^[h] n) :
    weight h n < ((2:ℝ)^d-1)*(4*n+1) := by
  have hp : 0<n := lt_of_lt_of_le (by positivity) hn
  have ht := first_price hc hn hno hf
  have hl : (n:ℝ) ≤ shortcutStep^[h] n := by
    exact_mod_cast ((self hp).future h).floor hno
  have hi : 1/gain h n < (2:ℝ)^d := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ n)
    apply lt_of_le_of_lt _ ht
    rw [price,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hl (gain_pos h n).le
  linarith only [price_sum h n,ht,hi]

theorem force_by_sum {n h B d : ℕ} (hc : Scale B d) (hn : 3*2^B ≤ n)
    (hf : ∀ i < h, shortcutStep^[i] n ≠ shortcutStep^[h] n)
    (hs : ((2:ℝ)^d-1)*(4*n+1) ≤ ∑ i ∈ range h, (2:ℝ)^i/3^shortcutOddCount i n) :
    MeetsSmaller n := by
  by_contra hno
  rw [←odd_count_sum] at hs
  exact not_lt_of_ge hs (bounded hc hn hno hf)

theorem wins_sum {y t U : ℕ} (hy : 0<y) (hw : Wins y t) (hu : price t y < (U:ℝ)) :
    weight t y < 4*((U:ℝ)-y) := by
  have hg : 1 ≤ gain t y := by
    have hm := (hw t le_rfl _ 0 (positive_iter hy t) rfl).1
    simpa [gain,shortcutSlope] using hm
  have hq : 1 / gain t y ≤ 1 := by rw [div_le_iff₀ (gain_pos _ _),one_mul]; exact hg
  linarith only [price_sum t y,hu,hq]

theorem odd_mono {i h : ℕ} (hi : i ≤ h) (n : ℕ) :
    shortcutOddCount i n ≤ shortcutOddCount h n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp
  rw [←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow,shortcutSlope_add]
  exact Nat.le_mul_of_pos_right _ (shortcutSlope_pos _ _)

/-- A pure integer comparison of the lengths and odd counts. -/
theorem force_integer {n h B d : ℕ} (hc : Scale B d) (hn : 3*2^B ≤ n)
    (hf : ∀ i < h, shortcutStep^[i] n ≠ shortcutStep^[h] n)
    (hs : (2^d-1)*(4*n+1)*3^shortcutOddCount h n ≤
      ∑ i ∈ range h, 2^i*3^(shortcutOddCount h n-shortcutOddCount i n)) :
    MeetsSmaller n := by
  apply force_by_sum hc hn hf
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<3^shortcutOddCount h n)
  rw [sum_mul]
  have ht : ((2:ℝ)^d-1)*(4*n+1)*3^shortcutOddCount h n ≤
      ∑ i ∈ range h, (2:ℝ)^i*3^(shortcutOddCount h n-shortcutOddCount i n) := by
    have hp : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast hs
  apply ht.trans_eq
  apply sum_congr rfl
  intro i hi
  have he := Nat.sub_add_cancel (odd_mono (mem_range.mp hi).le n)
  conv => rhs; rhs; rw [←he,pow_add]
  field_simp

/-- Every prefix fits in an interval determined by the sum for the final clock.
    A useful replacement for the scale estimate when the gains grow fast. -/
theorem local_bound {n i h : ℕ} (hi : i≤h) :
    price i n < (n:ℝ)+(1+weight h n)/4 := by
  apply (CommonContinuation.mono _ hi).trans_lt
  linarith only [price_sum h n,one_div_pos.mpr (gain_pos h n)]

/-- A high endpoint need not have a simple prefix. No visitor into the
    endpoint has gain greater than (3/2) to the power of its own time. -/
theorem clock_bound (t y : ℕ) : gain t y ≤ (3/2:ℝ)^t := by
  have ho : shortcutOddCount t y ≤ t := by
    induction t generalizing y with
    | zero => simp [shortcutOddCount]
    | succ t ih =>
      have hp := ih (shortcutStep y)
      rw [shortcutOddCount]
      split_ifs <;> omega
  rw [gain_formula,div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ho) (by positivity)

theorem window {n M H : ℕ} (hn : 0<n) (hno : ¬ MeetsSmaller n)
    (hs : 1+weight H n ≤ 4*(M:ℝ)) (i : ℕ) (hi : i ≤ H) :
    ∃ y ∈ Ico n (n+M), ∃ t, Linked n y ∧ shortcutStep^[t] y=shortcutStep^[i] n ∧
      Wins y t ∧ gain i n ≤ gain t y ∧ price t y < (n:ℝ)+M := by
  obtain ⟨y,t,hy,he,hw,hmin⟩ := exact_path (positive_iter hn i)
  have hl : Linked n y := ⟨hy,i,t,he.symm⟩
  have hprice : price t y < (n:ℝ)+M := by
    apply lt_of_le_of_lt (hmin n i hn rfl)
    linarith only [local_bound (n:=n) hi,hs]
  have hu : y<n+M := by exact_mod_cast (start_le t y).trans_lt hprice
  exact ⟨y,mem_Ico.mpr ⟨hl.floor hno,hu⟩,t,hl,he,hw,(hw t le_rfl n i hn he).1,hprice⟩

/-- When the gain is large, even a single visit forces a long exact winner,
    regardless of whether the orbit has already repeated. -/
theorem force_high {n M H : ℕ} (hn : 0<n)
    (hs : 1+weight H n ≤ 4*(M:ℝ))
    (cut : ∀ y ∈ Ico n (n+M), Linked n y →
      ∃ k, (3/2:ℝ)^k ≤ gain H n ∧ ¬Wins y k) :
    MeetsSmaller n := by
  by_contra hno
  obtain ⟨y,hy,t,hl,_,hw,hg,_⟩ := window hn hno hs H le_rfl
  obtain ⟨k,hk,hlose⟩ := cut y hy hl
  have hkt := hk.trans (hg.trans (clock_bound t y))
  exact hlose (hw.shorten ((pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<3/2)).mp hkt))

/-- The same small interval suffices when there are many distinct values.
    A source can be cut off by a losing prefix or by using too much weight. -/
theorem force_distinct {n M H : ℕ} (hn : 0<n)
    (hs : 1+weight H n ≤ 4*(M:ℝ)) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range (H+1)))
    (hk : (∑ y ∈ Ico n (n+M), L y) ≤ H)
    (cut : ∀ y ∈ Ico n (n+M), Linked n y →
      ¬Wins y (L y) ∨ 4*((n:ℝ)+M-y) ≤ weight (L y) y) :
    MeetsSmaller n := by
  by_contra hno
  let S := (range (H+1)).image (fun i => shortcutStep^[i] n)
  let F (y : ℕ) := (range (L y)).image (fun i => shortcutStep^[i] y)
  have hsub : S ⊆ (Ico n (n+M)).biUnion F := by
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,t,hl,he,hw,_,hp⟩ := window hn hno hs i (Nat.lt_succ_iff.mp (mem_range.mp hi'))
    have ht : t < L y := by
      by_contra! hge
      have hw' := hw.shorten hge
      rcases cut y hy hl with hbad|hex
      · exact hbad hw'
      have hpr : price (L y) y < ((n+M:ℕ):ℝ) := by
        push_cast
        exact (CommonContinuation.mono y hge).trans_lt hp
      have hlt := wins_sum hl.1 hw' hpr
      push_cast at hlt
      exact not_lt_of_ge hex hlt
    exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨t,mem_range.mpr ht,he⟩⟩
  have hb : S.card ≤ H := by
    apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    apply le_trans _ hk
    apply sum_le_sum
    intro y _
    exact card_image_le.trans (card_range (L y)).le
  rw [show S.card=H+1 from (card_image_of_injOn hi).trans (card_range (H+1))] at hb
  omega

#print axioms window
#print axioms force_high
#print axioms force_distinct
#print axioms force_integer
#print axioms local_bound
#print axioms exact_sum
#print axioms force_by_sum
#print axioms wins_sum
end
end CollatzConjecture.ParityGainSum
