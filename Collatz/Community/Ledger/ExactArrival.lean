import Collatz.Community.Ledger.CommonContinuation
import Collatz.Community.Ledger.UniformGainForcing

/- Choose the best positive source ending at one *value*. Its own clock
   is free. Every prefix then wins at all competing clocks. -/
namespace CollatzConjecture.ExactArrival
open Function Finset CommonContinuation ReciprocalGainTransfer DyadicGainBudget AllLengthMerger
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

def Visits (z y : ℕ) : Prop := ∃ t : ℕ, shortcutStep^[t] y = z

open scoped Classical in
def first (z y : ℕ) : ℕ := if h : Visits z y then Nat.find h else 0

theorem first_spec {z y : ℕ} (h : Visits z y) : shortcutStep^[first z y] y = z := by
  classical
  unfold first
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem first_le {z y i : ℕ} (he : shortcutStep^[i] y = z) : first z y ≤ i := by
  classical
  have h : Visits z y := ⟨i,he⟩
  rw [first,dite_eq_left h]
  exact Nat.find_min' h he

def Wins (y t : ℕ) : Prop :=
  ∀ i ≤ t, ∀ m j : ℕ, 0 < m → shortcutStep^[i] y = shortcutStep^[j] m →
    gain j m ≤ gain i y ∧ (gain i y ≤ gain j m → y ≤ m)

theorem Wins.shorten {y t k : ℕ} (hw : Wins y t) (hk : k≤t) : Wins y k :=
  fun i hi => hw i (hi.trans hk)

theorem best {z : ℕ} (hz : 0<z) :
    ∃ y t : ℕ, 0<y ∧ shortcutStep^[t] y=z ∧
      ∀ m j : ℕ, 0 < m → shortcutStep^[j] m=z →
        price t y ≤ price j m ∧ (price j m ≤ price t y → y≤ m) := by
  classical
  let P (x : ℕ) := price (first z x) x
  let F := (Icc 1 z).filter (Visits z)
  have mem : z ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,le_rfl⟩,0,rfl⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image F P ⟨z,mem⟩
  have hb : ∀ m j : ℕ, 0 < m → shortcutStep^[j] m=z → P a ≤ price j m := by
    intro m j hm he
    by_cases h : m≤z
    · exact (hmin _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,h⟩,j,he⟩)).trans
        (CommonContinuation.mono _ (first_le he))
    have hc : P z ≤ (z:ℝ) := by
      apply (CommonContinuation.mono z (first_le (z:=z) (i:=0) rfl)).trans
      simp [price,gain,shortcutSlope]
    have hd : (z:ℝ)≤ m := by exact_mod_cast (le_of_not_ge h)
    exact (hmin _ mem).trans (hc.trans (hd.trans (start_le j m)))
  have ex : ∃ y, 0<y ∧ Visits z y ∧ P y ≤ P a :=
    ⟨a,(mem_Icc.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2,le_rfl⟩
  obtain ⟨hy,hv,hp⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,_,hy,first_spec hv,?_⟩
  intro m j hm he
  refine ⟨hp.trans (hb m j hm he),fun heq => Nat.find_min' ex ⟨hm,⟨j,he⟩,?_⟩⟩
  exact (CommonContinuation.mono m (first_le he)).trans (heq.trans hp)

theorem exact_path {z : ℕ} (hz : 0<z) :
    ∃ y t : ℕ, 0<y ∧ shortcutStep^[t] y=z ∧ Wins y t ∧
      ∀ m j : ℕ, 0 < m → shortcutStep^[j] m=z → price t y ≤ price j m := by
  obtain ⟨y,t,hy,he,hmin⟩ := best hz
  refine ⟨y,t,hy,he,?_,fun m j hm hj => (hmin m j hm hj).1⟩
  intro i hi m j hm hj
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hxy : shortcutStep^[j+r] m=z := by
    rw [add_comm,iterate_add_apply,←hj,←iterate_add_apply,add_comm,he]
  have p : 0 < price (i+r) y :=
    lt_of_lt_of_le (by exact_mod_cast hy : (0:ℝ)<y) (start_le _ _)
  have eq : price (j+r) m * gain j m = price (i+r) y * gain i y := by
    rw [price_add,price_add,hj]
  obtain ⟨h,hlex⟩ := hmin m (j+r) hm hxy
  constructor
  · apply le_of_mul_le_mul_left _ p
    exact (mul_le_mul_of_nonneg_right h (gain_pos j m).le).trans eq.le
  · intro hb
    apply hlex
    apply le_of_mul_le_mul_right _ (gain_pos j m)
    exact eq.le.trans (mul_le_mul_of_nonneg_left hb p.le)

/-- Summing the end corrections separately also handles the small scales. -/
theorem all_series (B R : ℕ) :
    (∑ t ∈ range R, cost (B+t)) ≤ 40*r^B + (2*(B:ℝ)+4)/(3*2^B) := by
  have hp := r_range.1
  induction R generalizing B with
  | zero => rw [sum_range_zero]; positivity
  | succ R ih =>
    rw [sum_range_succ',add_zero,
      show (∑ t ∈ range R, cost (B+(t+1))) = ∑ t ∈ range R, cost (B+1+t) from by
        apply sum_congr rfl
        intro t _
        rw [show B+(t+1)=B+1+t by omega]]
    have hb : cost B ≤ (4/3)*r^B + ((B:ℝ)+1)/(3*2^B) := by
      unfold cost
      push_cast
      rw [add_div]
      apply add_le_add_left
      rw [div_le_iff₀ (by positivity)]
      have hh := high_bound B
      rw [mul_pow] at hh
      linarith only [hh]
    apply le_trans (add_le_add (ih (B+1)) hb)
    have he : (2*((B:ℝ)+1)+4)/(3*2^(B+1))+((B:ℝ)+1)/(3*2^B) =
        (2*(B:ℝ)+4)/(3*2^B) := by rw [pow_succ]; field_simp; ring
    rw [Nat.cast_succ,pow_succ r]
    have hpos := pow_pos hp B
    unfold r at *
    linarith only [he,hpos]

def Scale (B d : ℕ) : Prop :=
  (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7) ∨ (B=0 ∧ d=16)

theorem first_price {n k B d : ℕ} (hc : Scale B d)
    (hn : 3*2^B ≤ n) (hno : ¬MeetsSmaller n)
    (hf : ∀ i<k, shortcutStep^[i] n ≠ shortcutStep^[k] n) :
    price k n < (2:ℝ)^d * n := by
  unfold Scale at hc
  have h1 : 1<n := by
    have : 0<(2:ℕ)^B := by positivity
    omega
  have hn' : (3:ℝ)*2^B ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := by positivity
  cases k with
  | zero =>
    have hd : 0<d := by omega
    have : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) hd.ne'
    simpa [price,gain,shortcutSlope] using mul_lt_mul_of_pos_right this hp
  | succ L =>
    have ho : ¬ Even n := fun h => hno (meetsSmaller_of_even h1 h)
    have floor : ∀ i < L, 3*2^B ≤ shortcutStep^[i+1] n :=
      fun i _ => hn.trans (((self (by omega : 0<n)).future (i+1)).floor hno)
    have hcost := series_transfer ho L B (injective_before hf) floor
      (fun R => all_series B R)
    have hc' : Real.exp ((mass n (L+1)+1/(n:ℝ))/4) ≤ (2:ℝ)^d := by
      have hD : Real.exp ((40*r^B + (2*(B:ℝ)+4)/(3*2^B) + 2/(3*2^B))/4) ≤ (2:ℝ)^d := by
        have he : Real.exp ((d:ℝ)*Real.log 2) = (2:ℝ)^d := by
          rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
        rw [←he]
        apply Real.exp_le_exp.mpr
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (by linarith [Real.log_two_gt_d9] : (0.693:ℝ) ≤ Real.log 2) (by positivity : (0:ℝ)≤d))
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [r]
      apply le_trans _ hD
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2)
        (by positivity : (0:ℝ)<3*2^B) hn'
      rw [show 2/(n:ℝ)=1/n+1/n by ring] at hdiv
      linarith only [hcost,hdiv]
    have ht := trajectory_price (L+1) (by omega : 0<n)
    have hy : (0:ℝ)<shortcutStep^[L+1] n := by
      exact_mod_cast positive_iter (by omega : 0<n) (L+1)
    have hs : (0:ℝ)<shortcutSlope (L+1) n := by exact_mod_cast shortcutSlope_pos _ _
    have hlt : (2:ℝ)^(L+1) * (shortcutStep^[L+1] n : ℝ) <
        (shortcutSlope (L+1) n:ℝ)*n*2^d := by
      apply lt_of_le_of_lt ht
      apply mul_lt_mul_of_pos_left _ (by positivity)
      apply lt_of_lt_of_le _ hc'
      apply Real.exp_lt_exp.mpr
      linarith [show 0 < 1/(shortcutStep^[L+1] n:ℝ) by positivity]
    rw [price,div_lt_iff₀ (gain_pos _ _),gain,←mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith only [hlt]

/-- At each visited value the preferred path comes from this bounded interval.
    Retain the strict bound on the price, including at intermediate dates. -/
def Catalog (n U : ℕ) : Prop :=
  ∀ z, Visits z n → ∃ y ∈ Ico n U, ∃ t, shortcutStep^[t] y=z ∧ Wins y t ∧ price t y < (U:ℝ)

theorem catalogue {n B d : ℕ} (hc : Scale B d)
    (hn : 3*2^B ≤ n) (hno : ¬MeetsSmaller n) : Catalog n (2^d*n) := by
  have hp : 0<n := lt_of_lt_of_le (by positivity) hn
  intro z hz
  have hf : ∀ i < first z n, shortcutStep^[i] n ≠ shortcutStep^[first z n] n := by
    intro i hi he
    exact (not_le_of_gt hi) (first_le (he.trans (first_spec hz)))
  have hbound := first_price hc hn hno hf
  have hz' : 0<z := (first_spec hz) ▸ positive_iter hp (first z n)
  obtain ⟨y,t,hy,he,hw,hmin⟩ := exact_path hz'
  have hlt := (hmin n _ hp (first_spec hz)).trans_lt hbound
  have hl := Linked.floor (show Linked n y from ⟨hy,_,t,(first_spec hz).trans he.symm⟩) hno
  have hu : y < 2^d*n := by exact_mod_cast (start_le t y).trans_lt hlt
  exact ⟨y,mem_Ico.mpr ⟨hl,hu⟩,t,he,hw,by push_cast; exact hlt⟩

theorem Catalog.enlarge {n U V : ℕ} (hc : Catalog n U) (h : U≤V) : Catalog n V := by
  intro z hz
  obtain ⟨y,hy,t,he,hw,hp⟩ := hc z hz
  obtain ⟨ha,hb⟩ := mem_Ico.mp hy
  exact ⟨y,mem_Ico.mpr ⟨ha,hb.trans_le h⟩,t,he,hw,hp.trans_le (by exact_mod_cast h)⟩

theorem below71 {n : ℕ} (hn : 1<n) (hu : n < 2^71)
    (hno : ¬MeetsSmaller n) : Catalog n (2^73) := by
  by_cases h : 3*2^58 ≤ n
  · exact (catalogue (d:=2) (.inl ⟨rfl,rfl⟩) h hno).enlarge (by omega)
  by_cases h' : 3*2^46 ≤ n
  · exact (catalogue (d:=3) (.inr (.inl ⟨rfl,rfl⟩)) h' hno).enlarge (by omega)
  by_cases h'' : 3*2^22 ≤ n
  · exact (catalogue (d:=7) (B:=22) (.inr (.inr (.inl ⟨rfl,rfl⟩))) h'' hno).enlarge (by omega)
  have h3 : 3≤n := by
    by_contra! hl
    exact hno (meetsSmaller_of_even hn (by rw [Nat.even_iff]; omega))
  exact (catalogue (d:=16) (B:=0) (.inr (.inr (.inr ⟨rfl,rfl⟩))) h3 hno).enlarge (by omega)

#print axioms catalogue
#print axioms below71
#print axioms exact_path
#print axioms first_price
end
end CollatzConjecture.ExactArrival
