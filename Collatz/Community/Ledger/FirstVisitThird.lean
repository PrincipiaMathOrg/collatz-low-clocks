import Collatz.Community.Ledger.TiltedVisitSeries
import Collatz.Community.Ledger.ArrivalCapacity

/-!
Sharper arbitrary-clock comparisons using the tilted visit series.
Uses C9's exact arrival minimization, reciprocal estimate, shell argument,
and permanent-winner theorem. All parameters range over natural numbers.
-/
namespace CollatzConjecture.FirstVisitThird
open Function Finset CommonContinuation ReciprocalGainTransfer ExactArrival
open ArrivalCapacity AllLengthMerger DyadicGainBudget TiltedVisitSeries
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

/-- Only the interior clock values must be distinct. The end can be a repeat. -/
def SimpleInside (n h : ℕ) : Prop :=
  Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range (h-1))

theorem at_first {n z : ℕ} (hv : Visits z n) : SimpleInside n (first z n) := by
  have hf : ∀ i < first z n, shortcutStep^[i] n ≠ shortcutStep^[first z n] n := by
    intro i hi he
    exact (not_le_of_gt hi) (first_le (he.trans (first_spec hv)))
  generalize first z n = h at *
  cases h with
  | zero => simp [SimpleInside]
  | succ h => exact injective_before hf

theorem price_of_series {n h B : ℕ} {U D : ℝ}
    (hn : 3*2^B ≤ n) (hno : ¬MeetsSmaller n) (hi : SimpleInside n h)
    (hs : ∀ R : ℕ, (∑ t ∈ range R, cost (B+t)) ≤ U)
    (hd : 1<D) (hl : (U+2/(3*2^B))/4 ≤ Real.log D) :
    price h n < D*n := by
  have hn' : (3:ℝ)*2^B ≤ n := by exact_mod_cast hn
  have h1 : 1<n := by
    have : 0<(2:ℕ)^B := by positivity
    omega
  have hp : 0<n := by omega
  cases h with
  | zero =>
    simpa [price,gain,shortcutSlope] using mul_lt_mul_of_pos_right hd
      (show 0<(n:ℝ) by positivity)
  | succ L =>
    have ho : ¬Even n := fun h => hno (meetsSmaller_of_even h1 h)
    have floor : ∀ i < L, 3*2^B ≤ shortcutStep^[i+1] n :=
      fun i _ => hn.trans (((self hp).future (i+1)).floor hno)
    have hc := series_transfer ho L B hi floor hs
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
      (by positivity : (0:ℝ)<3*2^B) hn'
    have hx : 0<(shortcutStep^[L+1] n:ℝ) := by exact_mod_cast positive_iter hp (L+1)
    have he : Real.exp ((mass n (L+1)+1/(n:ℝ)-1/(shortcutStep^[L+1] n:ℝ))/4) < D := by
      apply (Real.lt_log_iff_exp_lt (by linarith : 0<D)).mp
      rw [show 2/(n:ℝ)=1/n+1/n by ring] at hh
      linarith only [hl,hc,hh,show 0<1/(shortcutStep^[L+1] n:ℝ) by positivity]
    have hsl : 0 < (shortcutSlope (L+1) n : ℝ) := by
      exact_mod_cast shortcutSlope_pos _ _
    have hlt := (trajectory_price (L+1) hp).trans_lt
      (mul_lt_mul_of_pos_left he (show 0 < (shortcutSlope (L+1) n : ℝ)*n by positivity))
    rw [price,div_lt_iff₀ (gain_pos _ _),gain,←mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith only [hlt]

theorem top_price {n h : ℕ} (hn : 3*2^69 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (4/3:ℝ)*n := by
  apply price_of_series hn hno hi (top_series le_rfl) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num [r]
  linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]

theorem mid_price {n h : ℕ} (hn : 3*2^62 ≤ n) (hno : ¬MeetsSmaller n)
    (hi : SimpleInside n h) : price h n < (3/2:ℝ)*n := by
  apply price_of_series hn hno hi (mid_series le_rfl) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num [r]
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

/-- A uniform slope advantage forces a smaller meeting. There is no restriction
on the difference between the two clocks or on the inverse word. -/
theorem force {n h m j : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : 4 * 2^j * 3^shortcutOddCount h n ≤ (3:ℕ)*2^h*3^shortcutOddCount j m) :
    MeetsSmaller n := by
  by_contra hno
  have hp := top_price hn hno hi
  have hnm : n ≤ m := Linked.floor (show Linked n m from ⟨hm,h,j,he⟩) hno
  have hm' := (show (n:ℝ) ≤ m by exact_mod_cast hnm).trans (start_le j m)
  have hgr : (4/3:ℝ)*gain h n ≤ gain j m := by
    rw [gain_formula,gain_formula,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (4:ℝ)*2^j*3^shortcutOddCount h n ≤ 3*2^h*3^shortcutOddCount j m :=
      by exact_mod_cast hg
    linarith only [hh]
  have hl : price h n * gain h n < price j m * gain j m := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (gain_pos _ _))
    rw [mul_comm (4/3:ℝ),mul_assoc]
    have hg0 := gain_pos h n
    have hp0 := (show 0 ≤ (n:ℝ) by positivity).trans hm'
    exact mul_le_mul hm' hgr (by positivity) hp0
  rw [price_mul,price_mul,he] at hl
  exact (lt_irrefl _ hl)

/-- A divisibility alone constructs the competing path. -/
theorem ternary {n h a b : ℕ} (hn : 3*2^69 ≤ n) (hi : SimpleInside n h)
    (ha : 0<a) (hd : 3^a ∣ 2^b*shortcutStep^[h] n+1)
    (hg : 4*2^(a+b)*3^shortcutOddCount h n ≤ (3:ℕ)*2^h*3^a) :
    MeetsSmaller n := by
  obtain ⟨m,hm,he,hk⟩ := TernaryVisitForcing.visitor _ a b
    (positive_iter (show 0<n by omega) h) ha hd
  exact force hn hi hm he.symm (by rwa [hk])

/-- Once each first visit has a price bound, the cheapest arrival inherits it. -/
theorem small_catalog {n U : ℕ} (hp : 0<n) (hno : ¬MeetsSmaller n)
    (hb : ∀ h, SimpleInside n h → price h n < (U:ℝ)) : Catalog n U := by
  intro z hz
  have hz' : 0 < z := (first_spec hz) ▸ positive_iter hp (first z n)
  obtain ⟨y,t,hy,he,hw,hmin⟩ := exact_path hz'
  have hlt := (hmin n _ hp (first_spec hz)).trans_lt (hb _ (at_first hz))
  have hl := Linked.floor (show Linked n y from ⟨hy,_,t,(first_spec hz).trans he.symm⟩) hno
  have hu : y < U := by exact_mod_cast (start_le t y).trans_lt hlt
  exact ⟨y,mem_Ico.mpr ⟨hl,hu⟩,t,he,hw,hlt⟩

theorem top_catalog {n : ℕ} (hn : 3*2^69 ≤ n) (hno : ¬MeetsSmaller n) :
    Catalog n ((4*n+2)/3) := by
  apply small_catalog (by omega) hno
  intro h hi
  have h' : 4*(n:ℝ) ≤ 3*(((4*n+2)/3 : ℕ):ℝ) := by
    exact_mod_cast (show 4*n ≤ 3*((4*n+2)/3) by omega)
  linarith only [h',top_price hn hno hi]

theorem middle_catalog {n : ℕ} (hn : 3*2^62 ≤ n) (hno : ¬MeetsSmaller n) :
    Catalog n ((3*n+1)/2) := by
  apply small_catalog (by omega) hno
  intro h hi
  have h' : 3*(n:ℝ) ≤ 2*(((3*n+1)/2 : ℕ):ℝ) := by
    exact_mod_cast (show 3*n ≤ 2*((3*n+1)/2) by omega)
  linarith only [h',mid_price hn hno hi]

/-- This upper endpoint is the integer ceiling of 4/3 times the largest start. -/
def cap : ℕ := (4*(2^71-1)+2)/3

theorem catalog71 {n : ℕ} (hn : 1<n) (hu : n<2^71)
    (hno : ¬MeetsSmaller n) : Catalog n cap := by
  unfold cap
  by_cases h : 3*2^69 ≤ n
  · exact (top_catalog h hno).enlarge (by omega)
  by_cases h' : 3*2^62 ≤ n
  · exact (middle_catalog h' hno).enlarge (by omega)
  by_cases h2 : 3*2^46 ≤ n
  · exact (catalogue (d:=3) (B:=46) (.inr (.inl ⟨rfl,rfl⟩)) h2 hno).enlarge (by omega)
  by_cases h3 : 3*2^22 ≤ n
  · exact (catalogue (d:=7) (B:=22) (.inr (.inr (.inl ⟨rfl,rfl⟩))) h3 hno).enlarge (by omega)
  have h4 : 3≤n := by
    by_contra! hl
    exact hno (meetsSmaller_of_even hn (by rw [Nat.even_iff]; omega))
  exact (catalogue (d:=16) (B:=0) (.inr (.inr (.inr ⟨rfl,rfl⟩))) h4 hno).enlarge (by omega)

theorem permanent71_tight {n : ℕ} (hn : 1<n) (hu : n<2^71) (hno : ¬MeetsSmaller n)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] n)) :
    ∃ y ∈ Ico n cap, ∀ k, Live n cap y k :=
  permanent (by omega) (catalog71 hn hu hno) hi

theorem force71_tight {n K : ℕ} (hn : 1<n) (hu : n<2^71) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range K))
    (hk : (∑ y ∈ Ico n cap, L y) < K)
    (cut : ∀ y ∈ Ico n cap, ¬Live n cap y (L y)) : MeetsSmaller n := by
  by_contra hno
  obtain ⟨y,hy,hl⟩ := long_prefix (by omega : 0<n) (catalog71 hn hu hno) L hi hk
  exact cut y hy hl

#print axioms top_price
#print axioms mid_price
#print axioms force
#print axioms ternary
#print axioms catalog71
#print axioms permanent71_tight
#print axioms force71_tight
end
end CollatzConjecture.FirstVisitThird
