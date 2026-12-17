import Collatz.Community.Ledger.Ray40ForwardEndpointClock
import Mathlib.Tactic.IntervalCases
import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.RayFortyExitG

/-! Port of the Lean source in note n-4f85780fe6 (kelvinleung,
"Lean-checked arbitrary-window exclusion on the negative-five forward
chart"), plus a depth-8430 wrapper. Changes from the note source:
`#print axioms` lines removed; `Ray40IntervalGeometry`/`RayFortyExitG`
imports and `maxRecDepth 8192` added; `cofinal_dyadic` reproduced in-file
(the original is private in `Ray40ShortReturnCandidate`); wrapper proved
for general depth parameter `k` and instantiated at `k = 4215`. No charge
or Source hypothesis is asserted. -/

namespace CollatzConjecture.Ray40NegativeFiveCycleLocal

open Function
open Ray40IntervalGeometry (terminal)

private def negStep (m : ℕ) : ℕ := if m%2=0 then m/2 else (3*m-1)/2

private def track (s : ℕ × ℕ) : ℕ × ℕ := (negStep s.1,s.2+s.1%2)

private theorem track_one (n c : ℕ) : track^[n] (1,c)=(1,c+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    simp [track,negStep,Nat.add_assoc]

private theorem track_seven (n c : ℕ) : track^[3*n] (7,c)=(7,c+2*n) := by
  have one (c : ℕ) : track^[3] (7,c)=(7,c+2) := by
    simp only [show (3:ℕ)=Nat.succ (Nat.succ (Nat.succ 0)) by decide,
      iterate_succ_apply,iterate_zero_apply,track,negStep]
    congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1)=3+3*n by omega,iterate_add_apply,ih,one]
    congr 1

private theorem lower_after_two {i : ℕ} (large : 2 ≤ i) : track^[i] (4,0)=(1,i-2) := by
  have d : i=(i-2)+2 := by omega
  have init : track^[2] (4,0)=(1,0) := by decide +kernel
  conv_lhs => rw [d]
  rw [iterate_add_apply,init,track_one,zero_add]

private theorem upper_after_four (t r : ℕ) (hr : r < 3) :
    track^[r+3*t+4] (13,0)=
      if r=0 then (7,2+2*t) else if r=1 then (10,3+2*t) else (5,3+2*t) := by
  have init : track^[4] (13,0)=(7,2) := by decide +kernel
  rw [iterate_add_apply,init,iterate_add_apply,track_seven]
  interval_cases r <;> simp [iterate_succ_apply,track,negStep] <;> omega

/-- Negative branch magnitudes stay in strictly disjoint classes, even if
we inspect independent clocks. -/
theorem negative_disjoint (i j : ℕ) : (track^[i] (4,0)).1 ≠ (track^[j] (13,0)).1 := by
  have lo : (track^[i] (4,0)).1≤4 := by
    by_cases h : 2 ≤ i
    · rw [lower_after_two h]; simp
    · have : i < 2 := by omega
      interval_cases i <;> decide +kernel
  have hi : 5≤(track^[j] (13,0)).1 := by
    by_cases h : 4 ≤ j
    · let t := (j-4)/3
      let r := (j-4)%3
      have e : j=r+3*t+4 := by dsimp [r,t]; omega
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      rw [e,upper_after_four t r hr]
      split_ifs <;> simp
    · have : j < 4 := by omega
      interval_cases j <;> decide +kernel
  omega

/-- At equal signed clocks, the straight intercept equation and its
required difference of odd letters occur only at the first step. -/
theorem negative_straight_clock (i : ℕ)
    (values : (track^[i] (13,0)).1=9*(track^[i] (4,0)).1+1)
    (odds : (track^[i] (13,0)).2=(track^[i] (4,0)).2+1) : i=1 := by
  by_cases h : i < 4
  · interval_cases i <;> simp_all [iterate_succ_apply,track,negStep]
  · let t := (i-4)/3
    let r := (i-4)%3
    have e : i=r+3*t+4 := by dsimp [r,t]; omega
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have lower := lower_after_two (show 2 ≤ i by omega)
    have upper := upper_after_four t r hr
    rw [← e] at upper
    rw [lower,upper] at values odds
    split_ifs at values odds with h0 h1 <;> simp_all <;> omega

/-- A signed negative intercept can be transported inside a positive dyadic
chart by the same parity step. -/
theorem step_minus {t m : ℕ} (size : m≤2*t) :
    shortcutStep (2*t-m)=(if m%2=0 then 1 else 3)*t-negStep m := by
  have same : (2*t-m)%2=m%2 := by omega
  simp only [shortcutStep,Nat.even_iff,same,negStep]
  split_ifs <;> omega

end CollatzConjecture.Ray40NegativeFiveCycleLocal

namespace CollatzConjecture.Ray40NegativeFiveCycleLocal

open Function
open Ray40IntervalGeometry (terminal)
open private same_coefficient odd_power_unique from Collatz.Community.Ledger.Ray40ForwardEndpointClock

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem lower_cap (i : ℕ) : (track^[i] (4,0)).1≤4 := by
  by_cases h : 2 ≤ i
  · rw [lower_after_two h]; simp
  · have : i < 2 := by omega
    interval_cases i <;> decide +kernel

private theorem upper_band (i : ℕ) : 5≤(track^[i] (13,0)).1 ∧ (track^[i] (13,0)).1≤28 := by
  by_cases h : 4 ≤ i
  · let t := (i-4)/3
    let r := (i-4)%3
    have e : i=r+3*t+4 := by dsimp [r,t]; omega
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    rw [e,upper_after_four t r hr]
    split_ifs <;> simp
  · have : i < 4 := by omega
    interval_cases i <;> decide +kernel

private theorem iterate_minus {N i b z r : ℕ} (hi : i≤N) (bp : 0<b)
    (safe : ∀ j ≤ i, (track^[j] (r,0)).1≤z) :
    let s := track^[i] (r,0)
    shortcutStep^[i] (2^N*b*z-r)=2^(N-i)*b*3^s.2*z-s.1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    let s := track^[i] (r,0)
    let P := 2^(N-(i+1))*b*3^s.2*z
    have mSmall : s.1≤z := safe i (Nat.le_succ _)
    have pLarge : z≤P := by
      unfold P
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have old := ih (by omega) (fun j hj => safe j (Nat.le_trans hj (Nat.le_succ _)))
    change shortcutStep^[i] (2^N*b*z-r)=2^(N-i)*b*3^s.2*z-s.1 at old
    have split : N-i=(N-(i+1))+1 := by omega
    have move : 2^(N-i)*b*3^s.2*z-s.1=2*P-s.1 := by
      unfold P
      rw [split,pow_succ]
      congr 1
      ring
    dsimp only
    rw [iterate_succ_apply' (f:=shortcutStep),old,move,step_minus (by omega)]
    change (if s.1%2=0 then 1 else 3)*P-negStep s.1 =
      2^(N-(i+1))*b*3^(track^[i+1] (r,0)).2*z-(track^[i+1] (r,0)).1
    rw [iterate_succ_apply']
    change _ = 2^(N-(i+1))*b*3^(s.2+s.1%2)*z-negStep s.1
    unfold P
    rw [pow_add]
    rcases Nat.mod_two_eq_zero_or_one s.1 with h|h
    · rw [h,if_pos rfl,pow_zero,one_mul,mul_one]
    · rw [h,if_neg (by decide : (1:ℕ)≠0),pow_one]
      congr 1
      ring

private theorem affine_match {P Q z a b m n c d : ℕ}
    (za : a≤P*z) (zb : b≤Q*z) (ca : m*a+d<z) (cb : n*b+c<z)
    (pair : m*(P*z-a)+c=n*(Q*z-b)+d) : m*P=n*Q ∧ m*a+d=n*b+c := by
  have left : m*(P*z-a)+m*a=(m*P)*z := by
    rw [←Nat.mul_add,Nat.sub_add_cancel za,Nat.mul_assoc]
  have right : n*(Q*z-b)+n*b=(n*Q)*z := by
    rw [←Nat.mul_add,Nat.sub_add_cancel zb,Nat.mul_assoc]
  have expanded : (n*b+c)+(m*P)*z=(m*a+d)+(n*Q)*z := by omega
  have slope := same_coefficient cb ca expanded
  exact ⟨slope,by rw [slope] at expanded; omega⟩

private theorem negative_five_pair {q N i j z m n c d : ℕ}
    (address : q+5=2^N*z) (big : 258≤z) (li : i≤N) (uj : j≤N)
    (mo : Odd m) (no : Odd n) (ms : m≤9) (ns : n≤9) (cs : c≤1) (ds : d≤1)
    (pair : m*shortcutStep^[i] (q+1)+c=n*shortcutStep^[j] (3*q+2)+d) :
    let L := track^[i] (4,0)
    let U := track^[j] (13,0)
    i=j ∧ m*L.1+d=n*U.1+c ∧ m*3^L.2=n*3*3^U.2 := by
  let L := track^[i] (4,0)
  let U := track^[j] (13,0)
  let P := 2^(N-i)*3^L.2
  let Q := 2^(N-j)*3*3^U.2
  have lStep : q+1=2^N*1*z-4 := by rw [mul_one]; omega
  have rStep : 3*q+2=2^N*3*z-13 := by
    have e : 2^N*3*z=3*(2^N*z) := by ring
    rw [e]
    omega
  have left : shortcutStep^[i] (q+1)=P*z-L.1 := by
    rw [lStep]
    unfold P L
    simpa only [mul_one] using iterate_minus li (b:=1) (r:=4) (z:=z) (by decide)
      (fun k _ => (lower_cap k).trans (by omega))
  have right : shortcutStep^[j] (3*q+2)=Q*z-U.1 := by
    rw [rStep]
    unfold Q U
    exact iterate_minus uj (b:=3) (r:=13) (z:=z) (by decide)
      (fun k _ => (upper_band k).2.trans (by omega))
  have lCap : L.1≤4 := lower_cap i
  have uCap : U.1≤28 := (upper_band j).2
  have lSize : L.1≤P*z := by
    exact lCap.trans ((show 4≤z by omega).trans (Nat.le_mul_of_pos_left _ (by unfold P; positivity)))
  have uSize : U.1≤Q*z := by
    exact uCap.trans ((show 28≤z by omega).trans (Nat.le_mul_of_pos_left _ (by unfold Q; positivity)))
  have mCap : m*L.1≤9*4 := Nat.mul_le_mul ms lCap
  have nCap : n*U.1≤9*28 := Nat.mul_le_mul ns uCap
  rw [left,right] at pair
  obtain ⟨slope,offset⟩ := affine_match lSize uSize (by omega) (by omega) pair
  have parityL : Odd (m*3^L.2) := mo.mul (Odd.pow (by decide : Odd (3:ℕ)))
  have parityU : Odd (n*3*3^U.2) := (no.mul (by decide : Odd (3:ℕ))).mul (Odd.pow (by decide : Odd (3:ℕ)))
  have factored : (m*3^L.2)*2^(N-i)=(n*3*3^U.2)*2^(N-j) := by
    calc
      _ = m*P := by unfold P; ring
      _ = n*Q := slope
      _ = _ := by unfold Q; ring
  have clocks := odd_power_unique parityL parityU factored
  have same : i=j := by omega
  refine ⟨same,offset,?_⟩
  apply Nat.mul_right_cancel (by positivity : 0<(2:ℕ)^(N-i))
  simpa only [L,U,←same] using factored

/-- Every finite forward clock window is empty of ordinary meetings and
both types of unit pairing on sufficiently large negative-five charts. -/
theorem negative_five_unbounded {q N i j z : ℕ}
    (address : q+5=2^N*z) (big : 258≤z) (li : i≤N) (uj : j≤N)
    (ternary : q%9=0) (odd : q%2=1) :
    shortcutStep^[i] (q+1)≠shortcutStep^[j] (3*q+2) ∧
    ¬(shortcutStep^[j] (3*q+2)+1=9*shortcutStep^[i] (q+1) ∧
      (shortcutStep^[i] (q+1))%9=1) ∧
    shortcutStep^[i] (q+1)+1≠9*shortcutStep^[j] (3*q+2) := by
  constructor
  · intro meeting
    obtain ⟨_,diff,_⟩ := negative_five_pair address big li uj
      (m:=1) (n:=1) (c:=0) (d:=0) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simpa only [one_mul,add_zero] using meeting)
    exact negative_disjoint i j (by simpa only [one_mul,add_zero] using diff)
  constructor
  · rintro ⟨pair,unit⟩
    obtain ⟨same,diff,slope⟩ := negative_five_pair address big li uj
      (m:=9) (n:=1) (c:=0) (d:=1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simpa only [one_mul,add_zero] using pair.symm)
    subst j
    have odds : (track^[i] (13,0)).2=(track^[i] (4,0)).2+1 := by
      apply Nat.pow_right_injective (by decide : 1<(3:ℕ))
      change (3:ℕ)^((track^[i] (13,0)).2)=3^((track^[i] (4,0)).2+1)
      apply Nat.mul_left_cancel (by decide : 0<(3:ℕ))
      rw [pow_succ]
      calc
        _ = 9*3^((track^[i] (4,0)).2) := by simpa only [one_mul] using slope.symm
        _ = _ := by ring
    have clock := negative_straight_clock i
      (by simpa only [one_mul,add_zero] using diff.symm) odds
    subst i
    have even : Even (q+1) := by rw [Nat.even_iff]; omega
    simp only [iterate_one,shortcutStep,ite_eq_left even] at unit
    omega
  · intro pair
    obtain ⟨_,diff,_⟩ := negative_five_pair address big li uj
      (m:=1) (n:=9) (c:=1) (d:=0) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simpa only [one_mul,add_zero] using pair)
    have left := lower_cap i
    have right := (upper_band j).1
    simp only [one_mul,add_zero] at diff
    omega

private abbrev rayStart : ℕ := 8938342108
private abbrev rayStep : ℕ := 31381059609

private theorem odd_of_mul {x y : ℕ} (phase : (x*y)%2=1) : y%2=1 := by
  by_contra no
  have zero : y%2=0 := by omega
  rw [Nat.mul_mod,zero,Nat.mul_zero,Nat.zero_mod] at phase
  omega

private theorem cofinal_dyadic {k m r : ℕ} (mp : 0 < m) (odd : r%2=1) (N : ℕ) :
    ∃ a w : ℕ, N ≤ a ∧ 0 < w ∧ terminal a=1+4^k*w ∧ w%2=1 ∧
      Nat.ModEq (2^m) (3^k*w) r := by
  let M : ℕ := 4^k
  have Mpos : 0 < M := by dsimp only [M]; positivity
  have Mco : Nat.Coprime rayStep M := (by decide : Nat.Coprime rayStep 4).pow_right k
  obtain ⟨a₀,_,start⟩ := RayFortyExitG.affine_refinement Mco Mpos rayStart 1 0
  have source : Nat.ModEq M (terminal a₀) 1 := by
    simpa only [terminal, rayStart, rayStep, Nat.mul_zero, Nat.add_zero] using start 0
  have big : 1 < terminal a₀ :=
    (by decide : 1<(8938342108:ℕ)).trans_le (Nat.le_add_right _ _)
  obtain ⟨w₀,address⟩ := (Nat.modEq_iff_dvd' big.le).mp source.symm
  have chart : terminal a₀=1+M*w₀ := by
    rw [←address]
    exact (Nat.add_sub_of_le big.le).symm
  have w0pos : 0 < w₀ := by
    by_contra zero
    have z : w₀=0 := Nat.eq_zero_of_not_pos zero
    rw [z,Nat.mul_zero,Nat.add_zero] at chart
    exact (Nat.ne_of_gt big) chart
  let factor : ℕ := 3^k
  have stepOdd : Nat.Coprime (factor*rayStep) 2 :=
    ((by decide : Nat.Coprime 3 2).pow_left k).mul_left (by decide)
  obtain ⟨j,lim,phase⟩ := RayFortyExitG.affine_refinement (stepOdd.pow_right m)
    (Nat.two_pow_pos m) (factor*w₀) r N
  let a := a₀+M*j
  let w := w₀+rayStep*j
  have rank : N ≤ a := lim.trans
    ((Nat.le_mul_of_pos_left j Mpos).trans (Nat.le_add_left _ _))
  have wp : 0 < w := Nat.add_pos_left w0pos _
  have addr : terminal a=1+M*w := calc
    _ = terminal a₀+M*(rayStep*j) := by dsimp only [a,terminal,rayStep]; ring
    _ = _ := by rw [chart]; dsimp only [w]; ring
  have qeq : Nat.ModEq (2^m) (factor*w) r := by
    have slide : factor*w=factor*w₀+(factor*rayStep)*j := by dsimp only [w]; ring
    rw [slide]
    simpa only [Nat.mul_zero,Nat.add_zero] using phase 0
  have two : 2∣2^m := by
    simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ m from mp)
  have phaseAtTwo : (factor*w)%2=r%2 := qeq.of_dvd two
  have qodd : (factor*w)%2=1 := phaseAtTwo.trans odd
  have wodd := odd_of_mul qodd
  exact ⟨a,w,rank,wp,addr,wodd,qeq⟩

set_option maxRecDepth 8192 in
/-- For every window `N` and lower bound `M`, a depth-`2k` chart witness
`v >= M` with `terminal v = 1 + 4^k * w`, `w` positive and odd,
`q + 5 = 2^N * z` with `z >= 258` for `q = 3^k * w`, and the negative-five
avoidance at every pair of clocks `i, j <= N`. -/
theorem negative_five_cofinal {k : ℕ} (hk : 2 ≤ k) (N M : ℕ) :
    ∃ v w z : ℕ, M ≤ v ∧ 0 < w ∧ w % 2 = 1 ∧ terminal v = 1 + 4^k * w ∧
      (3^k * w) + 5 = 2^N * z ∧ 258 ≤ z ∧
      ∀ i j : ℕ, i ≤ N → j ≤ N →
        shortcutStep^[i] ((3^k * w) + 1) ≠ shortcutStep^[j] (3 * (3^k * w) + 2) ∧
        ¬(shortcutStep^[j] (3 * (3^k * w) + 2) + 1 =
            9 * shortcutStep^[i] ((3^k * w) + 1) ∧
          (shortcutStep^[i] ((3^k * w) + 1)) % 9 = 1) ∧
        shortcutStep^[i] ((3^k * w) + 1) + 1 ≠
          9 * shortcutStep^[j] (3 * (3^k * w) + 2) := by
  classical
  set m := max N 3 with hm
  have hmN : N ≤ m := le_max_left _ _
  have hm3 : 3 ≤ m := le_max_right _ _
  have h8 : 8 ≤ 2^m := by
    calc (8 : ℕ) = 2^3 := by norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by decide) hm3
  have hmod2 : (2^m) % 2 = 0 := by
    have hdvd : 2 ∣ 2^m := Nat.pow_dvd_pow 2 (show 1 ≤ m by omega)
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  have rodd : (2^m - 5) % 2 = 1 := by omega
  obtain ⟨v, w, hvge, hwpos, haddr, hwodd, hmodeq⟩ :=
    cofinal_dyadic (k := k) (m := m) (r := 2^m - 5) (by omega) rodd
      (max M (4^k * 258 * 2^N))
  have hqodd : (3^k * w) % 2 = 1 := by
    have hodd : Odd (3^k * w) :=
      (Odd.pow (by decide : Odd (3 : ℕ))).mul (Nat.odd_iff.mpr hwodd)
    exact Nat.odd_iff.mp hodd
  have hq9 : (3^k * w) % 9 = 0 := by
    have hdvd9 : 9 ∣ 3^k * w := by
      have h9 : (9 : ℕ) ∣ 3^k := by
        rw [show (9 : ℕ) = 3^2 by norm_num]
        exact Nat.pow_dvd_pow 3 hk
      exact h9.trans (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hdvd9
    rw [ht]
    exact Nat.mul_mod_right _ _
  have hdvd_m : 2^m ∣ (3^k * w) + 5 := by
    have h1 := hmodeq.add_right 5
    have h2 : (2^m - 5) + 5 = 2^m := by omega
    rw [h2] at h1
    have h0 : (3^k * w) + 5 ≡ 0 [MOD 2^m] :=
      h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    exact Nat.modEq_zero_iff_dvd.mp h0
  have hdvd_N : 2^N ∣ (3^k * w) + 5 := (Nat.pow_dvd_pow 2 hmN).trans hdvd_m
  obtain ⟨z, hz⟩ := hdvd_N
  have hv1 : v + 1 ≤ terminal v := by
    show v + 1 ≤ 8938342108 + 31381059609 * v
    omega
  have hwge : 258 * 2^N ≤ w := by
    have h4 : 0 < 4^k := by positivity
    have hvN : 4^k * 258 * 2^N ≤ v := (le_max_right _ _).trans hvge
    have hle : 4^k * (258 * 2^N) ≤ 4^k * w := by
      calc 4^k * (258 * 2^N) = 4^k * 258 * 2^N := by ring
        _ ≤ v := hvN
        _ ≤ terminal v - 1 := by omega
        _ = 4^k * w := by omega
    exact Nat.le_of_mul_le_mul_left hle h4
  have hz258 : 258 ≤ z := by
    have h2N : 0 < 2^N := by positivity
    have hqge : 258 * 2^N ≤ 3^k * w :=
      hwge.trans (Nat.le_mul_of_pos_left w (by positivity))
    have hle : 2^N * 258 ≤ 2^N * z := by
      rw [mul_comm (2^N) 258, ← hz]
      omega
    exact Nat.le_of_mul_le_mul_left hle h2N
  refine ⟨v, w, z, (le_max_left _ _).trans hvge, hwpos, hwodd, haddr, hz,
    hz258, ?_⟩
  intro i j hi hj
  exact negative_five_unbounded hz hz258 hi hj hq9 hqodd

/-- Depth-8430 specialization: for every window `N` and lower bound `M`, a
chart witness at exact depth 8430 with the negative-five avoidance. -/
theorem negative_five_depth8430 (N M : ℕ) :
    ∃ v w z : ℕ, M ≤ v ∧ 0 < w ∧ w % 2 = 1 ∧ terminal v = 1 + 4^4215 * w ∧
      (3^4215 * w) + 5 = 2^N * z ∧ 258 ≤ z ∧
      ∀ i j : ℕ, i ≤ N → j ≤ N →
        shortcutStep^[i] ((3^4215 * w) + 1) ≠
          shortcutStep^[j] (3 * (3^4215 * w) + 2) ∧
        ¬(shortcutStep^[j] (3 * (3^4215 * w) + 2) + 1 =
            9 * shortcutStep^[i] ((3^4215 * w) + 1) ∧
          (shortcutStep^[i] ((3^4215 * w) + 1)) % 9 = 1) ∧
        shortcutStep^[i] ((3^4215 * w) + 1) + 1 ≠
          9 * shortcutStep^[j] (3 * (3^4215 * w) + 2) :=
  negative_five_cofinal (by decide) N M

end CollatzConjecture.Ray40NegativeFiveCycleLocal
