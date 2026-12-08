import Collatz.Ledger.ShortcutOddCountMoment

/-!
# A uniform reciprocal budget for finite shortcut permutation cycles

The exact parity moment is imported from ShortcutOddCountMoment. The finite
closed-set argument below retains cyclic permutation of the actual states;
it makes no globally injective infinite-orbit assumption. Finite convergence
inputs are not used in this module. The actual cycle-word consumer is supplied
separately through PrimitiveShortcutCycle and AllPeriodCycleNormalization.
-/

namespace CollatzConjecture.CycleOccupation

open Finset Function
open scoped Polynomial

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

/-- Exact upper binomial tail; the fast implementation has a proved equality
with the usual binomial coefficients and is evaluated only in the kernel. -/
def binTail (h k : ℕ) : ℕ :=
  ∑ j ∈ range (h+1), if k<j then Nat.fast_choose h j else 0

private theorem oddCount_le (h n : ℕ) : shortcutOddCount h n ≤ h := by
  induction h generalizing n with
  | zero => simp [shortcutOddCount]
  | succ h ih =>
    simp only [shortcutOddCount]
    split <;> have hh := ih (shortcutStep n) <;> omega

/-- Coefficient extraction from the accepted polynomial-valued parity moment. -/
theorem oddCount_histogram (h blocks j : ℕ) :
    ((range (2^h*blocks)).filter (fun n=>shortcutOddCount h n=j)).card =
      blocks * h.choose j := by
  have hh := sum_shortcutOddCount_pow_dyadic (Polynomial.X : Polynomial ℕ) h blocks
  have hc := congrArg (fun p : Polynomial ℕ => p.coeff j) hh
  simpa [Polynomial.coeff_sum,Polynomial.coeff_X_pow,
    Polynomial.coeff_one_add_X_pow,eq_comm] using hc

/-- The exact exceptional count on every complete dyadic block. -/
theorem oddCount_tail_card (h blocks k : ℕ) :
    ((range (2^h*blocks)).filter (fun n=>k<shortcutOddCount h n)).card =
      blocks * binTail h k := by
  have hf (n : ℕ) :
      (if k<shortcutOddCount h n then 1 else 0 : ℕ) =
        ∑ j ∈ range (h+1), if k<j then (if shortcutOddCount h n=j then 1 else 0) else 0 := by
    rw [sum_eq_single (shortcutOddCount h n)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hm
      exact (hm (mem_range.mpr (Nat.lt_succ_of_le (oddCount_le h n)))).elim
  calc
    _ = ∑ n ∈ range (2^h*blocks), (if k<shortcutOddCount h n then 1 else 0 : ℕ) := by simp
    _ = ∑ n ∈ range (2^h*blocks), ∑ j ∈ range (h+1),
        if k<j then (if shortcutOddCount h n=j then 1 else 0 : ℕ) else 0 :=
      sum_congr rfl (fun n _=>hf n)
    _ = ∑ j ∈ range (h+1), if k<j then blocks*h.choose j else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp [oddCount_histogram]
    _ = _ := by
      simp only [binTail, mul_sum, mul_ite, mul_zero]
      rw [Nat.choose_eq_fast_choose]

private def initialThreshold : List ℕ :=
  [43,44,44,45,46,46,47,47,48,49,49,50,51,51,52,52,53,54,54,55,56,
   56,57,58,58,59,59,60,61,61,62,63,63,64,64,65,66,66,67,68,68,69]

private def initialCap : List ℕ :=
  [2069572,1596359,2218547,1720796,1325842,1847746,1431333,1976977,
   1539325,1190990,1649631,1282718,991346,1376709,1069160,1472819,
   1149130,891378,1231142,959331,743338,1029211,801014,620031,860480,
   668936,921668,719482,558728,771619,601649,466753,646023,503167,
   691810,540896,420850,579911,452900,352038,486110,379241]

private def blockCap : List ℕ :=
  [294509,222752,168710,127937,97127,73812,56146,42744,32567,24831,18946]

private def cap (L : ℕ) : ℚ :=
  if L<112 then (initialCap[L-70]?.getD 0:ℚ)/100000000
  else if L<200 then (blockCap[L/8-14]?.getD 0:ℚ)/100000000
  else (777/1000:ℚ)^(L/8)

private theorem cap_nonneg (L : ℕ) : 0 ≤ cap L := by
  unfold cap
  split_ifs <;> positivity

private theorem initial_table : ∀ i : Fin 42,
    (3:ℕ)^(initialThreshold[i.val]?.getD 0)*2^(70+i.val)+3^(70+i.val)  ≤ 
      2^((70+i.val)+(69+i.val)) ∧
    binTail (70+i.val) (initialThreshold[i.val]?.getD 0)*100000000  ≤ 
      2^(70+i.val)*(initialCap[i.val]?.getD 0) := by
  set_option maxHeartbeats 200000000 in
  decide +kernel

private theorem block_table : ∀ i : Fin 11,
    binTail (8*(14+i.val)) (5*(14+i.val))*100000000  ≤ 
      2^(8*(14+i.val))*(blockCap[i.val]?.getD 0) := by
  set_option maxHeartbeats 200000000 in
  decide +kernel

private theorem cap_certificate :
    (∑ j ∈ range 130,cap (j+70))+
      8*(777/1000:ℚ)^25/(1-777/1000)<3/5 := by
  decide +kernel

/-- The affine remainder bound is the accepted bound used in
QuantitativeOrbitSparsity, here kept independent of infinite-orbit imports. -/
private theorem low_count_bound (h k n : ℕ) (hc : shortcutOddCount h n ≤ k) :
    (shortcutStep^[h] n:ℝ)+1 ≤ (3:ℝ)^k/2^h*n+(3/2:ℝ)^h := by
  have hb := (shortcutIterate_add_one_bounds h n).2
  have hs : shortcutSlope h n ≤ 3^k := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_le_pow_right (by decide) hc
  have hh : (2:ℝ)^h*((shortcutStep^[h] n:ℝ)+1) ≤ (3:ℝ)^k*n+3^h := by
    have hr : (2:ℝ)^h*((shortcutStep^[h] n:ℝ)+1) ≤ 
        (shortcutSlope h n:ℝ)*n+3^h := by exact_mod_cast hb
    exact hr.trans (by gcongr;exact_mod_cast hs)
  calc
    _ ≤ ((3:ℝ)^k*n+3^h)/2^h := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2^h)).mpr
      simpa only [mul_comm] using hh
    _=_ := by rw [add_div,div_pow];ring

private theorem iter_mem {S : Finset ℕ} (hc : ∀ n∈S,shortcutStep n∈S)
    {n : ℕ} (hn : n∈S) (h : ℕ) : shortcutStep^[h] n∈S := by
  induction h with
  | zero => exact hn
  | succ h ih => simpa only [iterate_succ_apply'] using hc _ ih

private theorem iter_injOn {S : Finset ℕ}
    (hc : ∀ n∈S,shortcutStep n∈S) (hi : Set.InjOn shortcutStep S) (h : ℕ) :
    Set.InjOn (shortcutStep^[h]) S := by
  induction h with
  | zero => exact fun _ _ _ _ he=>he
  | succ h ih =>
    intro n hn m hm he
    apply ih hn hm
    exact hi (iter_mem hc hn h) (iter_mem hc hm h)
      (by simpa only [iterate_succ_apply'] using he)

/-- Count actual states below a dyadic height. -/
def countBelow (S : Finset ℕ) (L : ℕ) : ℕ := (S.filter (fun n=>n<2^L)).card

/-- Uniform compression for a finite closed shortcut permutation. No period
or global infinite-orbit injectivity is assumed. -/
theorem count_compression {S : Finset ℕ}
    (hc : ∀ n∈S,shortcutStep n∈S) (hi : Set.InjOn shortcutStep S)
    (L h k : ℕ) {P : ℝ}
    (ht : (((range (2^L)).filter (fun n=>k<shortcutOddCount h n)).card:ℝ) ≤ (2:ℝ)^L*P)
    (hcontract : ∀ n<2^L,shortcutOddCount h n ≤ k→shortcutStep^[h] n<2^(L-1)) :
    (countBelow S L:ℝ) ≤ countBelow S (L-1)+(2:ℝ)^L*P := by
  classical
  let A := S.filter (fun n=>n<2^L)
  let B := A.filter (fun n=>k<shortcutOddCount h n)
  let G := A.filter (fun n=>¬k<shortcutOddCount h n)
  have hb : (B.card:ℝ) ≤ (2:ℝ)^L*P := by
    apply (Nat.cast_le.mpr (card_le_card (t:=(range (2^L)).filter
      (fun n=>k<shortcutOddCount h n)) ?_)).trans ht
    intro n hn
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp ha).2,hb⟩
  have hg : G.card ≤ countBelow S (L-1) := by
    apply card_le_card_of_injOn (shortcutStep^[h])
    · intro n hn
      obtain ⟨ha,hg⟩ := mem_filter.mp hn
      obtain ⟨hs,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨iter_mem hc hs h,hcontract n hl (Nat.le_of_not_gt hg)⟩
    · exact (iter_injOn hc hi h).mono (by intro n hn;exact (mem_filter.mp (mem_filter.mp hn).1).1)
  have hp : (B.card:ℝ)+G.card=countBelow S L := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=A) (fun n=>k<shortcutOddCount h n))
  have hgr : (G.card:ℝ) ≤ countBelow S (L-1) := by exact_mod_cast hg
  linarith

private theorem tail_moment_bound (h k : ℕ) (a P : ℝ) (ha : 1 ≤ a)
    (hm : (1+a)^h ≤ (2:ℝ)^h*P*a^k) : (binTail h k:ℝ) ≤ (2:ℝ)^h*P := by
  have hp : 0<a^k := pow_pos (by linarith) _
  rw [← show ((range (2^h)).filter (fun n=>k<shortcutOddCount h n)).card=binTail h k by
    simpa using oddCount_tail_card h 1 k]
  apply le_of_mul_le_mul_right _ hp
  calc
    _=∑ _n∈(range (2^h)).filter (fun n=>k<shortcutOddCount h n),a^k := by simp
    _ ≤ ∑ n∈(range (2^h)).filter (fun n=>k<shortcutOddCount h n),a^shortcutOddCount h n :=
      sum_le_sum (fun n hn=>pow_le_pow_right₀ ha (mem_filter.mp hn).2.le)
    _ ≤ ∑ n∈range (2^h),a^shortcutOddCount h n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)
    _=(1+a)^h := by simpa using sum_shortcutOddCount_pow_dyadic a h 1
    _ ≤ _ := hm

private theorem eight_tail (m : ℕ) :
    (binTail (8*m) (5*m):ℝ) ≤ (2:ℝ)^(8*m)*(777/1000:ℝ)^m := by
  apply tail_moment_bound (8*m) (5*m) (5/3) ((777/1000)^m) (by norm_num)
  have ht : (1+(5/3:ℝ))^8 ≤ (2:ℝ)^8*(777/1000)*(5/3)^5 := by norm_num
  calc
    _=((1+(5/3:ℝ))^8)^m := by rw [pow_mul]
    _ ≤ ((2:ℝ)^8*(777/1000)*(5/3)^5)^m := pow_le_pow_left₀ (by positivity) ht m
    _=_ := by simp only [mul_pow,←pow_mul]

private theorem tail_card_bound {L h k : ℕ} {P : ℝ} (hh : h ≤ L)
    (hb : (binTail h k:ℝ) ≤ (2:ℝ)^h*P) :
    (((range (2^L)).filter (fun n=>k<shortcutOddCount h n)).card:ℝ) ≤ (2:ℝ)^L*P := by
  have he : (2:ℕ)^L=2^h*2^(L-h) := by rw [←pow_add,Nat.add_sub_of_le hh]
  rw [he,oddCount_tail_card]
  push_cast
  calc
    _ ≤ (2:ℝ)^(L-h)*((2:ℝ)^h*P) := mul_le_mul_of_nonneg_left hb (by positivity)
    _=_ := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hh]

private theorem initial_contract {L : ℕ} (hL : 70 ≤ L) (hU : L<112)
    {n : ℕ} (hn : n<2^L)
    (hc : shortcutOddCount L n ≤ initialThreshold[L-70]?.getD 0) :
    shortcutStep^[L] n<2^(L-1) := by
  have ht := (initial_table ⟨L-70,by omega⟩).1
  have he : 70+(L-70)=L := by omega
  have he' : 69+(L-70)=L-1 := by omega
  simp only [he,he'] at ht
  have hb := (shortcutIterate_add_one_bounds L n).2
  have hs : shortcutSlope L n ≤ 3^(initialThreshold[L-70]?.getD 0) := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_le_pow_right (by decide) hc
  have hall : 2^L*(shortcutStep^[L] n+1) ≤ 2^L*2^(L-1) := by
    calc
      _ ≤ shortcutSlope L n*n+3^L := hb
      _ ≤ 3^(initialThreshold[L-70]?.getD 0)*2^L+3^L :=
        Nat.add_le_add_right (Nat.mul_le_mul hs hn.le) _
      _ ≤ _ := by simpa only [pow_add] using ht
  have hh := Nat.le_of_mul_le_mul_left hall (by positivity : 0<(2:ℕ)^L)
  omega

private theorem eight_contract {L m : ℕ} (hm : 14 ≤ m) (hL : 8*m ≤ L)
    {n : ℕ} (hn : n<2^L) (hc : shortcutOddCount (8*m) n ≤ 5*m) :
    shortcutStep^[8*m] n<2^(L-1) := by
  have hb := low_count_bound (8*m) (5*m) n hc
  have he : (3:ℝ)^(5*m)/2^(8*m)=(243/256:ℝ)^m := by
    rw [pow_mul,pow_mul,←div_pow];norm_num
  rw [he] at hb
  have ha : (243/256:ℝ)^m ≤ 49/100 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (by norm_num)
  have hr : (3/4:ℝ)^(8*m) ≤ 1/100 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left 8 hm)).trans (by norm_num)
  have hnR : (n:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hn.le
  have hpow : (2:ℝ)^(8*m) ≤ 2^L := pow_le_pow_right₀ (by norm_num) hL
  have hrem : (3/2:ℝ)^(8*m) ≤ (1/100:ℝ)*2^L := by
    calc
      _=((3/4:ℝ)*2)^(8*m) := by norm_num
      _=(3/4:ℝ)^(8*m)*2^(8*m) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul hr hpow (by positivity) (by norm_num)
  have hlead := mul_le_mul ha hnR (Nat.cast_nonneg n) (by norm_num : (0:ℝ) ≤ 49/100)
  have hLe : L-1+1=L := by omega
  have hsplit : (2:ℝ)^L=2*2^(L-1) := by
    calc
      _=(2:ℝ)^(L-1+1) := congrArg (fun t=>(2:ℝ)^t) hLe.symm
      _=_ := by rw [pow_succ];ring
  have hall : (shortcutStep^[8*m] n:ℝ)+1 ≤ (2:ℝ)^(L-1) := by
    rw [hsplit] at hrem hlead
    linarith only [hb,hlead,hrem]
  have hallNat : shortcutStep^[8*m] n+1 ≤ 2^(L-1) := by exact_mod_cast hall
  omega

/-- One uniform recurrence applies above the physical floor at every scale. -/
theorem count_recurrence {S : Finset ℕ}
    (hc : ∀ n∈S,shortcutStep n∈S) (hi : Set.InjOn shortcutStep S)
    {L : ℕ} (hL : 70 ≤ L) :
    (countBelow S L:ℝ) ≤ countBelow S (L-1)+(2:ℝ)^L*(cap L:ℝ) := by
  by_cases hu : L<112
  · apply count_compression hc hi L L (initialThreshold[L-70]?.getD 0)
    · apply tail_card_bound le_rfl
      have ht := (initial_table ⟨L-70,by omega⟩).2
      have he : 70+(L-70)=L := by omega
      simp only [he] at ht
      have hr : (binTail L (initialThreshold[L-70]?.getD 0):ℝ)*100000000 ≤ 
          (2:ℝ)^L*(initialCap[L-70]?.getD 0) := by exact_mod_cast ht
      simp only [cap,ite_eq_left hu,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
      simpa only [mul_div_assoc] using
        (le_div_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr hr
    · exact fun n hn hh=>initial_contract hL hu hn hh
  · let m:=L/8
    have hm : 14 ≤ m := by dsimp [m];omega
    have hh : 8*m ≤ L := by dsimp [m];omega
    apply count_compression hc hi L (8*m) (5*m)
    · apply tail_card_bound hh
      by_cases hv : L<200
      · have ht := block_table ⟨m-14,by dsimp [m];omega⟩
        have he : 14+(m-14)=m := by omega
        simp only [he] at ht
        have hr : (binTail (8*m) (5*m):ℝ)*100000000 ≤ 
            (2:ℝ)^(8*m)*(blockCap[m-14]?.getD 0) := by exact_mod_cast ht
        simp only [cap,ite_eq_right hu,ite_eq_left hv,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
        simpa only [mul_div_assoc] using
          (le_div_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr hr
      · simpa only [cap,ite_eq_right hu,ite_eq_right hv,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,m] using eight_tail m
    · exact fun n hn hh'=>eight_contract hm hh hn hh'

private theorem grouped_geometric (q : ℝ) (n : ℕ) :
    (∑ j∈range (8*n),q^(j/8))=8*∑ j∈range n,q^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have he : (∑ j∈range 8,q^((8*n+j)/8))=8*q^n := by
      have hh : ∀ j∈range 8,(8*n+j)/8=n := by intro j hj;have:=mem_range.mp hj;omega
      simp only [sum_congr rfl (fun j hj=>congrArg (fun t=>q^t) (hh j hj)),sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    rw [he,sum_range_succ]
    ring

private theorem geometric_div_eight_sum_le (n : ℕ) :
    (∑ j∈range n,(777/1000:ℝ)^(j/8)) ≤ 8/(1-777/1000) := by
  have hs : Summable (fun j : ℕ=>(777/1000:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb := hs.sum_le_tsum (range n) (by intro j hj;positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 777/1000) (by norm_num : (777/1000:ℝ)<1)] at hb
  calc
    _ ≤ ∑ j∈range (8*n),(777/1000:ℝ)^(j/8) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros;positivity)
    _=8*∑ j∈range n,(777/1000:ℝ)^j := grouped_geometric _ _
    _ ≤ _ := by nlinarith only [hb]

private theorem cap_tail_sum_le (n : ℕ) :
    (∑ j∈range n,(cap (200+j):ℝ)) ≤ 8*(777/1000:ℝ)^25/(1-777/1000) := by
  have he (j : ℕ) : (cap (200+j):ℝ)=(777/1000:ℝ)^25*(777/1000:ℝ)^(j/8) := by
    have ha : ¬200+j<112 := by omega
    have hb : ¬200+j<200 := by omega
    have hc : (200+j)/8=25+j/8 := by omega
    simp only [cap,ite_eq_right ha,ite_eq_right hb,hc,pow_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
  simp only [he,←mul_sum]
  have hh := mul_le_mul_of_nonneg_left (geometric_div_eight_sum_le n)
    (show (0:ℝ) ≤ (777/1000)^25 by positivity)
  simpa only [mul_div_assoc,mul_comm (8:ℝ)] using hh

private theorem cap_partial_sum_lt (n : ℕ) :
    (∑ j∈range n,(cap (j+70):ℝ))<3/5 := by
  have hc : (∑ j∈range 130,(cap (j+70):ℝ))+
      8*(777/1000:ℝ)^25/(1-777/1000)<3/5 := by
    have hh := (Rat.cast_lt (K:=ℝ)).mpr cap_certificate
    push_cast at hh
    exact hh
  by_cases hn : n ≤ 130
  · have hh : (∑ j∈range n,(cap (j+70):ℝ)) ≤ ∑ j∈range 130,(cap (j+70):ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (by
        intro j _ _;exact_mod_cast cap_nonneg (j+70))
    have ht : (0:ℝ) ≤ 8*(777/1000)^25/(1-777/1000) := by positivity
    linarith
  · obtain ⟨m,hm⟩ : ∃ m,n=130+m := ⟨n-130,by omega⟩
    rw [hm,sum_range_add]
    have he : ∀ j : ℕ,130+j+70=200+j := by intro j;omega
    simp only [he]
    linarith only [hc,cap_tail_sum_le m]

private theorem normalized_count_sum_lt {S : Finset ℕ}
    (hc : ∀ n∈S,shortcutStep n∈S) (hi : Set.InjOn shortcutStep S)
    (hlow : ∀ n∈S,2^69 ≤ n) (K : ℕ) :
    (∑ j∈range K,(countBelow S (j+70):ℝ)/(2:ℝ)^(j+70))<6/5 := by
  let d : ℕ→ℝ := fun j=>(countBelow S (j+69):ℝ)/(2:ℝ)^(j+69)
  have hd0 : d 0=0 := by
    have he : S.filter (fun n=>n<2^69)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hs,hn⟩ := mem_filter.mp hn
      exact (not_lt_of_ge (hlow n hs)) hn
    change ((S.filter (fun n=>n<2^69)).card:ℝ)/(2:ℝ)^(0+69)=0
    rw [he]
    simp
  have hrec (j : ℕ) : d (j+1) ≤ d j/2+(cap (j+70):ℝ) := by
    have hh := count_recurrence hc hi (L:=j+70) (by omega)
    have he : j+70-1=j+69 := by omega
    rw [he] at hh
    have hr := div_le_div_of_nonneg_right hh (show (0:ℝ) ≤ 2^(j+70) by positivity)
    have hp : (2:ℝ)^(j+70)=2^(j+69)*2 := by rw [show j+70=(j+69)+1 by omega,pow_succ]
    simpa [d,show j+1+69=j+70 by omega,hp,add_div,div_div] using hr
  have hs := sum_le_sum (s:=range K) (fun j _=>hrec j)
  simp only [sum_add_distrib,←sum_div] at hs
  have heq : (∑ j∈range K,d j)+d K=d 0+∑ j∈range K,d (j+1) := by
    rw [←sum_range_succ,sum_range_succ',add_comm]
  have hdn : 0 ≤ d K := by dsimp [d];positivity
  rw [hd0] at heq
  have hp := cap_partial_sum_lt K
  have hbound : (∑ j∈range K,d (j+1))<6/5 := by linarith
  simpa only [d,show ∀ j : ℕ,j+1+69=j+70 by intro j;omega] using hbound

/-- The full reciprocal budget is independent of the period and cardinality
of a finite positive shortcut permutation cycle above the physical floor. -/
theorem reciprocal_sum_lt_twelve_fifths {S : Finset ℕ}
    (hpos : ∀ n∈S,0<n) (hc : ∀ n∈S,shortcutStep n∈S)
    (hi : Set.InjOn shortcutStep S) (hlow : ∀ n∈S,2^69 ≤ n) :
    (∑ n∈S,1/(n:ℝ))<12/5 := by
  classical
  let b : ℕ→ℕ := fun n=>n.log2-69
  let K:=S.sup Nat.log2+1
  have hmap (n : ℕ) (hn : n∈S) : b n∈range K := by
    apply mem_range.mpr
    have hh : n.log2 ≤ S.sup Nat.log2 := le_sup (f:=Nat.log2) hn
    dsimp [b,K]
    omega
  have hpart := sum_fiberwise_of_maps_to hmap (fun n=>1/(n:ℝ))
  have hbound : (∑ n∈S,1/(n:ℝ)) ≤
      2*∑ j∈range K,(countBelow S (j+70):ℝ)/(2:ℝ)^(j+70) := by
    rw [←hpart,mul_sum]
    apply sum_le_sum
    intro j hj
    let I:=S.filter (fun n=>b n=j)
    have hlog (n : ℕ) (hn : n∈I) : n.log2=j+69 := by
      obtain ⟨hs,hj⟩ := mem_filter.mp hn
      have hh : 69 ≤ n.log2 := (Nat.le_log2 (hpos n hs).ne').mpr (hlow n hs)
      change n.log2-69=j at hj
      omega
    have hsub : I⊆S.filter (fun n=>n<2^(j+70)) := by
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
        (Nat.log2_lt (hpos n (mem_filter.mp hn).1).ne').mp (by rw [hlog n hn];omega)⟩
    have hcard : (I.card:ℝ) ≤ countBelow S (j+70) := by exact_mod_cast card_le_card hsub
    change (∑ n∈I,1/(n:ℝ)) ≤ _
    calc
      _ ≤ ∑ _n∈I,1/(2:ℝ)^(j+69) := by
        apply sum_le_sum
        intro n hn
        have hh : 2^(j+69) ≤ n :=
          (Nat.le_log2 (hpos n (mem_filter.mp hn).1).ne').mp (by rw [hlog n hn])
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hh)
      _=(I.card:ℝ)/(2:ℝ)^(j+69) := by simp [div_eq_mul_inv]
      _ ≤ (countBelow S (j+70):ℝ)/(2:ℝ)^(j+69) :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _=2*((countBelow S (j+70):ℝ)/(2:ℝ)^(j+70)) := by
        have hp : (2:ℝ)^(j+70)=2^(j+69)*2 := by
          calc
            _=(2:ℝ)^(j+69+1) := congrArg (fun t=>(2:ℝ)^t) (by omega)
            _=_ := pow_succ _ _
        rw [hp]
        field_simp
  have hh := normalized_count_sum_lt hc hi hlow K
  linarith

private theorem normalized_count_sum_lt_with_base {S : Finset ℕ}
    (hc : ∀ n∈S,shortcutStep n∈S) (hi : Set.InjOn shortcutStep S) (K : ℕ) :
    (∑ j∈range K,(countBelow S (j+70):ℝ)/(2:ℝ)^(j+70))<
      (countBelow S 69:ℝ)/(2:ℝ)^69+6/5 := by
  let d : ℕ→ℝ := fun j=>(countBelow S (j+69):ℝ)/(2:ℝ)^(j+69)
  have hrec (j : ℕ) : d (j+1) ≤ d j/2+(cap (j+70):ℝ) := by
    have hh := count_recurrence hc hi (L:=j+70) (by omega)
    have he : j+70-1=j+69 := by omega
    rw [he] at hh
    have hr := div_le_div_of_nonneg_right hh (show (0:ℝ) ≤ 2^(j+70) by positivity)
    have hp : (2:ℝ)^(j+70)=2^(j+69)*2 := by rw [show j+70=(j+69)+1 by omega,pow_succ]
    simpa [d,show j+1+69=j+70 by omega,hp,add_div,div_div] using hr
  have hs := sum_le_sum (s:=range K) (fun j _=>hrec j)
  simp only [sum_add_distrib,←sum_div] at hs
  have heq : (∑ j∈range K,d j)+d K=d 0+∑ j∈range K,d (j+1) := by
    rw [←sum_range_succ,sum_range_succ',add_comm]
  have hdn : 0 ≤ d K := by dsimp [d];positivity
  have hp := cap_partial_sum_lt K
  have hbound : (∑ j∈range K,d (j+1))<d 0+6/5 := by linarith
  simpa only [d,show ∀ j : ℕ,j+1+69=j+70 by intro j;omega,zero_add] using hbound

/-- Retaining the initial count gives a uniform high-state tail without
assuming that the whole cycle stays above the cutoff. -/
theorem high_reciprocal_sum_lt_twenty_two_fifths {S : Finset ℕ}
    (hpos : ∀ n∈S,0<n) (hc : ∀ n∈S,shortcutStep n∈S)
    (hi : Set.InjOn shortcutStep S) :
    (∑ n∈S.filter (fun n=>2^69 ≤ n),1/(n:ℝ))<22/5 := by
  classical
  let J:=S.filter (fun n=>2^69 ≤ n)
  let b : ℕ→ℕ := fun n=>n.log2-69
  let K:=J.sup Nat.log2+1
  have hJS : J⊆S := filter_subset _ _
  have hmap (n : ℕ) (hn : n∈J) : b n∈range K := by
    apply mem_range.mpr
    have hh : n.log2 ≤ J.sup Nat.log2 := le_sup (f:=Nat.log2) hn
    dsimp [b,K];omega
  have hpart := sum_fiberwise_of_maps_to hmap (fun n=>1/(n:ℝ))
  have hbound : (∑ n∈J,1/(n:ℝ)) ≤
      2*∑ j∈range K,(countBelow S (j+70):ℝ)/(2:ℝ)^(j+70) := by
    rw [←hpart,mul_sum]
    apply sum_le_sum
    intro j hj
    let I:=J.filter (fun n=>b n=j)
    have hlog (n : ℕ) (hn : n∈I) : n.log2=j+69 := by
      obtain ⟨hs,hj⟩ := mem_filter.mp hn
      have hh : 69 ≤ n.log2 := (Nat.le_log2 (hpos n (hJS hs)).ne').mpr (mem_filter.mp hs).2
      change n.log2-69=j at hj;omega
    have hsub : I⊆S.filter (fun n=>n<2^(j+70)) := by
      intro n hn
      exact mem_filter.mpr ⟨hJS (mem_filter.mp hn).1,
        (Nat.log2_lt (hpos n (hJS (mem_filter.mp hn).1)).ne').mp (by rw [hlog n hn];omega)⟩
    have hcard : (I.card:ℝ) ≤ countBelow S (j+70) := by exact_mod_cast card_le_card hsub
    change (∑ n∈I,1/(n:ℝ)) ≤ _
    calc
      _ ≤ ∑ _n∈I,1/(2:ℝ)^(j+69) := by
        apply sum_le_sum
        intro n hn
        have hh : 2^(j+69) ≤ n :=
          (Nat.le_log2 (hpos n (hJS (mem_filter.mp hn).1)).ne').mp (by rw [hlog n hn])
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hh)
      _=(I.card:ℝ)/(2:ℝ)^(j+69) := by simp [div_eq_mul_inv]
      _ ≤ (countBelow S (j+70):ℝ)/(2:ℝ)^(j+69) := div_le_div_of_nonneg_right hcard (by positivity)
      _=2*((countBelow S (j+70):ℝ)/(2:ℝ)^(j+70)) := by
        have hp : (2:ℝ)^(j+70)=2^(j+69)*2 := by
          calc
            _=(2:ℝ)^(j+69+1) := congrArg (fun t=>(2:ℝ)^t) (by omega)
            _=_ := pow_succ _ _
        rw [hp];field_simp
  have hb : (countBelow S 69:ℝ)/(2:ℝ)^69 ≤ 1 := by
    have hn : countBelow S 69 ≤ 2^69 := by
      apply (card_le_card (t:=range (2^69)) ?_).trans_eq (card_range _)
      intro n hn
      exact mem_range.mpr (mem_filter.mp hn).2
    exact (div_le_one (by positivity : (0:ℝ)<2^69)).mpr (by exact_mod_cast hn)
  have hh := normalized_count_sum_lt_with_base hc hi K
  change (∑ n∈J,1/(n:ℝ))<22/5
  linarith

/-- Every positive finite shortcut permutation cycle has a bounded total
reciprocal weight, with no finite-convergence or minimum-height input. -/
theorem reciprocal_sum_lt_fifty_four {S : Finset ℕ}
    (hpos : ∀ n∈S,0<n) (hc : ∀ n∈S,shortcutStep n∈S)
    (hi : Set.InjOn shortcutStep S) : (∑ n∈S,1/(n:ℝ))<54 := by
  classical
  have hharm : (∑ n∈S.filter (fun n=>n<2^69),1/(n:ℝ))<49 := by
    have hs : S.filter (fun n=>n<2^69)⊆Icc 1 (2^69) := by
      intro n hn
      obtain ⟨hs,hn⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨hpos n hs,hn.le⟩
    have hsum : (∑ n∈S.filter (fun n=>n<2^69),1/(n:ℝ)) ≤
        ∑ n∈Icc (1:ℕ) (2^69),1/(n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)
    have hhar := harmonic_le_one_add_log (2^69)
    rw [harmonic_eq_sum_Icc] at hhar
    simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hhar
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hhar
    have hlog : Real.log 2<0.694 := by linarith [Real.log_two_lt_d9]
    simp only [one_div] at hsum
    norm_num only [Nat.cast_ofNat] at hhar
    have htotal := hsum.trans hhar
    simp only [one_div]
    linarith
  have hhigh := high_reciprocal_sum_lt_twenty_two_fifths hpos hc hi
  have hpart := sum_filter_add_sum_filter_not (s:=S) (p:=fun n=>n<2^69) (f:=fun n=>1/(n:ℝ))
  simp only [not_lt] at hpart
  linarith

end CollatzConjecture.CycleOccupation
