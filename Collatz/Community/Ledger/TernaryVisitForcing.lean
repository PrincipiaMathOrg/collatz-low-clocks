import Collatz.Community.Ledger.UniformGainForcing
import Collatz.Community.Ledger.BalancedAlternatingDonors

/- For a first visit x after any positive number of steps, a high
   ternary valuation of 2^b*x+1 can force a smaller source. The test
   needs only the original odd count, a congruence and an integer inequality.
   No assumed existence of any other trajectory. -/
namespace CollatzConjecture.TernaryVisitForcing
open Function BalancedAlternatingDonors DyadicGainBudget
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem halving (b y : ℕ) : shortcutStep^[b] (2^b*y) = y := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [iterate_succ_apply,pow_succ,mul_right_comm,shortcutStep,
      ite_eq_left (show Even (2^b*y*2) by rw [Nat.even_iff]; omega)]
    rw [Nat.mul_div_cancel _ (by norm_num : 0<2)]
    exact ih

/-- A legal path with a odd departures followed by b halvings. -/
theorem visitor (x a b : ℕ) (_hx : 0<x) (ha : 0<a)
    (hd : 3^a ∣ 2^b*x+1) :
    ∃ m : ℕ, 0 < m ∧ shortcutStep^[a+b] m=x ∧ shortcutOddCount (a+b) m=a := by
  obtain ⟨v,hv⟩ := hd
  have hvp : 0<v := by
    by_contra! hh
    rw [show v=0 by omega,mul_zero] at hv
    omega
  let m := 2^a*v-1
  have hm : 0 < m := by
    have h2 : 2 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1≤a from ha)
    dsimp [m]
    have hbig := Nat.mul_le_mul h2 (show 1≤v from hvp)
    omega
  have ht : shortcutStep^[a] m=2^b*x := by
    dsimp [m]
    rw [all_odd_prefix a v hvp,← hv]
    omega
  have hr : shortcutSlope a m=3^a := by
    have hp : 0 < 2^a*v := by positivity
    have he : m+2^a*1=2^a*(v+1)-1 := by
      dsimp [m]
      rw [mul_add]
      omega
    have hh := shortcutIterate_add_pow a m 1
    rw [he,all_odd_prefix a (v+1) (by omega),ht,mul_one,mul_add,mul_one,←hv,add_right_comm (2^b*x) 1, Nat.add_sub_cancel] at hh
    exact (Nat.add_left_cancel hh).symm
  have hs : shortcutSlope b (2^b*x)=1 := by
    have hh := shortcutIterate_add_pow b (2^b*x) 1
    rw [←mul_add,halving,halving,mul_one] at hh
    omega
  refine ⟨m,hm,?_,?_⟩
  · rw [add_comm,iterate_add_apply,ht,halving]
  · apply Nat.pow_right_injective (by norm_num : 2 ≤ (3:ℕ))
    change 3^shortcutOddCount (a+b) m=3^a
    rw [←shortcutSlope_eq_three_pow,shortcutSlope_add,ht,hr,hs,mul_one]

/-- No fixed source or visitor clock. -/
theorem force_by_divisibility {n L B d a b : ℕ}
    (hc : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7))
    (hn : 3*2^B ≤ n)
    (hf : ∀ i < L+1, shortcutStep^[i] n ≠ shortcutStep^[L+1] n)
    (ha : 0<a) (hd : 3^a ∣ 2^b*shortcutStep^[L+1] n + 1)
    (hg : 2^(d+(a+b))*3^shortcutOddCount (L+1) n ≤ 2^(L+1)*3^a) :
    MeetsSmaller n := by
  have hp : 0<n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨m,hm,he,ho⟩ := visitor _ a b (ReciprocalGainTransfer.positive_iter hp (L+1)) ha hd
  exact force_by_counts hc hn hf hm he.symm (by rw [ho]; exact hg)

/-- If the endpoint has a shorter representation with the same odd count
    then the inequality reduces to counting even steps. -/
theorem force_by_even_steps {n L B d b : ℕ}
    (hc : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7))
    (hn : 3*2^B ≤ n)
    (hf : ∀ i < L+1, shortcutStep^[i] n ≠ shortcutStep^[L+1] n)
    (ha : 0 < shortcutOddCount (L+1) n)
    (hd : 3^shortcutOddCount (L+1) n ∣ 2^b*shortcutStep^[L+1] n + 1)
    (hg : shortcutOddCount (L+1) n + b + d ≤ L+1) :
    MeetsSmaller n := by
  apply force_by_divisibility hc hn hf ha hd
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

#print axioms visitor
#print axioms force_by_divisibility
#print axioms force_by_even_steps
end CollatzConjecture.TernaryVisitForcing
namespace CollatzConjecture.SlowVisitForcing
open Function Finset DyadicGainBudget AllLengthMerger VisitShellCompression ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

private theorem room (s : ℕ) : (s:ℝ)+1 ≤ (3/2)*(2*r)^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [Nat.cast_succ,pow_succ]
    have ht := one_le_pow₀ (show 1 ≤ 2*r by norm_num [r]) (n:=s)
    unfold r at *
    linarith

/-- A count of small values on any simple segment, at every scale. -/
theorem below (n L s : ℕ) (ho : ¬Even n)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L)) :
    ((visits n L s).card:ℝ) ≤ 6*(2*r)^s := by
  induction s with
  | zero =>
    have hh : (visits n L 0).card ≤ (range 3).card := by
      apply card_le_card_of_injOn (fun i => shortcutStep^[i+1] n)
      · intro i h
        apply mem_range.mpr
        simpa using (mem_filter.mp h).2
      · intro i h j k e
        exact hi (mem_filter.mp h).1 (mem_filter.mp k).1 e
    rw [card_range] at hh
    rw [pow_zero,mul_one]
    exact_mod_cast (show (visits n L 0).card ≤ 6 by omega)
  | succ s ih =>
    have hs := card_filter_add_card_filter_not (s:=visits n L (s+1))
      (fun i => shortcutStep^[i+1] n < 3*2^s)
    have ha : (visits n L (s+1)).filter (fun i => shortcutStep^[i+1] n < 3*2^s) =
        visits n L s := by
      ext i
      simp only [visits,mem_filter,mem_range,pow_succ]
      omega
    have hb : (visits n L (s+1)).filter (fun i => ¬shortcutStep^[i+1] n < 3*2^s) =
        (range L).filter (fun i => 3*2^(s+1) ≤ 2*shortcutStep^[i+1] n ∧
          shortcutStep^[i+1] n < 3*2^(s+1)) := by
      ext i
      simp only [visits,mem_filter,mem_range,pow_succ]
      omega
    rw [ha,hb] at hs
    have ht := shortcut_shell ho L (s+1) hi
    have hn : ((visits n L (s+1)).card:ℝ) ≤ (visits n L s).card +
        (2*(high (s+1)).card + ((s:ℝ)+1)) := by
      exact_mod_cast (show (visits n L (s+1)).card ≤ (visits n L s).card +
        (2*(high (s+1)).card+(s+1)) by omega)
    have hx := high_bound s
    have hr := room s
    have hp := pow_pos (show 0<2*r by norm_num [r]) s
    rw [pow_succ]
    unfold r at *
    linarith only [hr,hx,hp,ih,hn]

def slow (n L s d : ℕ) : Finset ℕ :=
  (range L).filter (fun i =>
    2^d * n * shortcutSlope (i+1) n ≤ 3*2^s*2^(i+1))

/-- If the orbit has many low-gain dates it must merge, unless it repeats.
    No rival trajectory, ternary condition or individual drop is assumed. -/
theorem many_slow {n L B d s : ℕ}
    (hc : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7))
    (hn : 3*2^B ≤ n)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L))
    (hm : 6*(2*r)^s < ((slow n L s d).card:ℝ)) :
    MeetsSmaller n := by
  have hn0 : 0 < (2:ℕ)^B := by positivity
  have hn1 : 1 < n := by omega
  have hn2 : 0 < n := by omega
  have hb : 10 ≤ B := by omega
  by_contra hno
  have ho : ¬Even n := fun h => hno (meetsSmaller_of_even hn1 h)
  have floor : ∀ i, 3*2^B ≤ shortcutStep^[i+1] n := by
    intro i
    by_contra! hh
    obtain ⟨a,ha⟩ := exists_collatzIterate_eq_shortcutIterate (i+1) n
    exact hno ⟨_,a,0,positive_iter hn2 (i+1),lt_of_lt_of_le hh hn,ha⟩
  have sub : slow n L s d ⊆ visits n L s := by
    intro i h
    obtain ⟨hl,hg⟩ := mem_filter.mp h
    have il := mem_range.mp hl
    have hii : Set.InjOn (fun j => shortcutStep^[j+1] n) ↑(range i) := by
      intro j hj k hk eq
      exact hi (mem_range.mpr ((mem_range.mp hj).trans il))
        (mem_range.mpr ((mem_range.mp hk).trans il)) eq
    have hsum := series_transfer ho i B hii (fun j _ => floor j) (fun R => series_bound B R hb)
    have hm' : Real.exp ((mass n (i+1)+1/(n:ℝ)-1/(shortcutStep^[i+1] n:ℝ))/4) < (2:ℝ)^d := by
      apply lt_of_lt_of_le _ (sufficient_saving B d hc)
      apply Real.exp_lt_exp.mpr
      have hy : (0:ℝ) < shortcutStep^[i+1] n := by exact_mod_cast positive_iter hn2 (i+1)
      have hn' : (3:ℝ)*2^B ≤ n := by exact_mod_cast hn
      have hdiv := one_div_le_one_div_of_le (by positivity : (0:ℝ)<3*2^B) hn'
      rw [show (2:ℝ)/(3*2^B)=1/(3*2^B)+1/(3*2^B) by ring]
      linarith only [hsum,hdiv,show 0 < 1/(shortcutStep^[i+1] n:ℝ) by positivity]
    have hp : (0:ℝ)<shortcutSlope (i+1) n * (n:ℝ) := by
      exact_mod_cast Nat.mul_pos (shortcutSlope_pos (i+1) n) hn2
    have hprice := (trajectory_price (i+1) hn2).trans_lt (mul_lt_mul_of_pos_left hm' hp)
    have hg' : (2:ℝ)^d*n*shortcutSlope (i+1) n ≤ 3*2^s*2^(i+1) := by exact_mod_cast hg
    apply mem_filter.mpr
    refine ⟨hl,?_⟩
    have hl' : (shortcutStep^[i+1] n:ℝ) < 3*2^s := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(i+1))
      linarith only [hg',hprice]
    exact_mod_cast hl'
  have hle : ((slow n L s d).card:ℝ) ≤ (visits n L s).card := by exact_mod_cast card_le_card sub
  exact (not_lt_of_ge (hle.trans (below n L s ho hi))) hm

/-- Among distinct visits, enough dates with gain at most
    3*2^(21*q)/(n*2^d) force merger. The dates need not be consecutive. -/
theorem power_window {n L B d q : ℕ}
    (hc : (B=58 ∧ d=2) ∨ (B=46 ∧ d=3) ∨ (B=22 ∧ d=7))
    (hn : 3*2^B ≤ n)
    (hi : Set.InjOn (fun i => shortcutStep^[i+1] n) ↑(range L))
    (hq : 0 < q)
    (hm : 6*2^(20*q) ≤ (slow n L (21*q) d).card) :
    MeetsSmaller n := by
  apply many_slow hc hn hi (s:=21*q)
  have hb : (2*r)^21 < (2:ℝ)^20 := by norm_num [r]
  have hlt := pow_lt_pow_left₀ hb (by norm_num [r]) (Nat.ne_of_gt hq)
  have hc' : (6:ℝ)*2^(20*q) ≤ (slow n L (21*q) d).card := by exact_mod_cast hm
  apply lt_of_lt_of_le _ hc'
  rw [pow_mul,pow_mul]
  exact mul_lt_mul_of_pos_left hlt (by norm_num)

/-- For any odd start on a nonrepeating trajectory, the proportion of
    indices i up to 2^(20*q) with x_i^20 ≤ K*i^21 eventually falls below
    1/M for every M>0. K is arbitrary and there is no lower cutoff on n. -/
theorem sparse_moderate {n : ℕ} (ho : ¬Even n)
    (hi : Function.Injective (fun i => shortcutStep^[i+1] n)) (K M : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q,
      M * ((range (2^(20*q))).filter
        (fun i => (shortcutStep^[i+1] n)^20 ≤ K*(i+1)^21)).card < 2^(20*q) := by
  have hp : 0 < 2*r := by norm_num [r]
  have hh : 1 < (2:ℝ)^20/(2*r)^21 := by norm_num [r]
  obtain ⟨Q,hQ⟩ := pow_unbounded_of_one_lt ((M:ℝ)*(6*(2*r)^K)) hh
  refine ⟨Q,?_⟩
  intro q hq
  let L := 2^(20*q)
  let W := (range L).filter (fun i => (shortcutStep^[i+1] n)^20 ≤ K*(i+1)^21)
  have sub : W ⊆ visits n L (K+21*q) := by
    intro i h
    obtain ⟨hl,hg⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨hl,?_⟩
    have hx : (shortcutStep^[i+1] n)^20 ≤ (2^(K+21*q))^20 := by
      calc
        _ ≤ K*(i+1)^21 := hg
        _ ≤ (2^K)^20*(2^(20*q))^21 := by
          apply Nat.mul_le_mul
          · exact (Nat.lt_two_pow_self (n:=K)).le.trans
              (by simpa using Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^K) (show 1≤20 by norm_num))
          · exact Nat.pow_le_pow_left (show i+1≤L from mem_range.mp hl) _
        _ = _ := by rw [pow_add,mul_pow,←pow_mul 2 (20*q) 21,←pow_mul 2 (21*q) 20,show 20*q*21=21*q*20 by ring]
    have hxx : shortcutStep^[i+1] n ≤ 2^(K+21*q) := by
      by_contra! h'
      exact (Nat.not_lt_of_ge hx) (Nat.pow_lt_pow_left h' (by norm_num))
    have hpp : 0 < (2:ℕ)^(K+21*q) := by positivity
    omega
  have hs : (W.card:ℝ) ≤ (visits n L (K+21*q)).card := by exact_mod_cast card_le_card sub
  have hcount := hs.trans (below n L (K+21*q) ho hi.injOn)
  have hqq := hQ.trans_le (pow_le_pow_right₀ hh.le hq)
  rw [div_pow,lt_div_iff₀ (by positivity)] at hqq
  have ht : (M:ℝ)*W.card < 2^(20*q) := by
    rw [pow_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcount (by positivity : (0:ℝ) ≤ M))
    rw [pow_add,pow_mul]
    linarith only [hqq]
  exact_mod_cast ht

#print axioms sparse_moderate
#print axioms power_window
#print axioms below
#print axioms many_slow
end
end CollatzConjecture.SlowVisitForcing
