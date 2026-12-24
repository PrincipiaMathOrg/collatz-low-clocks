import Collatz.Ledger.ProtectedShortcutClocks

/-!
# Exact lower envelope for the sum of the two merger clocks

This complements SideDoor.protected_window, concerning their maximum.
Before the end of the odd prefix, remove a visitor suffix with a
prescribed odd count. Reducing the input modulo the binary block
then leaves a *positive* trajectory landing in a short remainder.
After the odd prefix, a growth estimate suffices.

The final CRT construction attains the sum bound on an entire
progression for each k ≥ 11. This is a lower envelope over the family.
There is no universal upper bound asserted for its other members.
-/

namespace CollatzConjecture.SideDoor
open Function

/-- An initial run of F odd steps must be paid for by the two clocks.
The comparison is strict even when the visitor takes only odd steps. -/
theorem late_trade {F n z f i : ℕ} (dy : 2^F ∣ n+1) (hz : z<n)
    (hit : shortcutStep^[i] z = shortcutStep^[f] n) (hf : F≤ f) :
    3^F*2^i < 2^f*3^i := by
  have mono : Monotone (fun j : ℕ => 2^j * (shortcutStep^[j] n + 1)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [iterate_succ_apply',pow_succ,mul_assoc]
    apply Nat.mul_le_mul_left
    rw [shortcutStep]
    split <;> omega
  have lo : 3^F * (n+1) ≤ 2^f * (shortcutStep^[f] n + 1) := by
    rw [← shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one dy)]
    exact mono hf
  have hi : 2^i * (shortcutStep^[i] z + 1) < 3^i * (n+1) := calc
    _ ≤ shortcutSlope i z * z + 3^i := (shortcutIterate_add_one_bounds i z).2
    _ ≤ 3^i * (z+1) := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right z (shortcutSlope_le_three_pow i z)) _
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
  calc
    3^F * 2^i * (n+1) = 2^i * (3^F * (n+1)) := by ring
    _ ≤ 2^i * (2^f * (shortcutStep^[f] n + 1)) := Nat.mul_le_mul_left _ lo
    _ = 2^f * (2^i * (shortcutStep^[i] z + 1)) := by rw [hit, mul_left_comm]
    _ < 2^f * (3^i * (n+1)) := Nat.mul_lt_mul_of_pos_left hi (by positivity)
    _ = 2^f * 3^i * (n+1) := (mul_assoc _ _ _).symm

/-- Consequence with the sum of the two clocks as sole parameter. -/
theorem late_total {F n z f i : ℕ} (dy : 2^F ∣ n+1) (hz : z<n)
    (hit : shortcutStep^[i] z = shortcutStep^[f] n) (hf : F≤ f) :
    3^F < 2^(f+i) := by
  have h := late_trade dy hz hit hf
  have le : 3^i ≤ (2:ℕ)^i * 2^i := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have t : 3^F * 2^i < 2^(f+i)*2^i := by
    rw [pow_add,mul_assoc]
    exact h.trans_le (Nat.mul_le_mul_left _ le)
  exact Nat.lt_of_mul_lt_mul_right t

#print axioms late_trade
#print axioms late_total
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function

/-- A terminal segment of the visitor can realize any prescribed number of its odd steps. -/
theorem suffix {j d z : ℕ} (p : d≤ shortcutOddCount j z) :
    ∃ r w : ℕ, r≤ j ∧ shortcutOddCount r w=d ∧ shortcutStep^[r] w=shortcutStep^[j] z := by
  induction j generalizing z with
  | zero => exact ⟨0,z,le_rfl,le_antisymm (Nat.zero_le d) p,rfl⟩
  | succ j ih =>
    by_cases h : d≤ shortcutOddCount j (shortcutStep z)
    · obtain ⟨r,w,a,b,c⟩ := ih h
      exact ⟨r,w,a.trans (Nat.le_succ _),b,by rwa [iterate_succ_apply]⟩
    refine ⟨j+1,z,le_rfl,?_,rfl⟩
    rw [shortcutOddCount] at p ⊢
    split_ifs at * <;> omega

/-- Removing all full blocks from the terminal value leaves a nonzero input
when the parity word has an odd step. -/
theorem small_remainder {a r q s x : ℕ} (big : 1 < a) (rate : shortcutSlope r x=a)
    (eq : shortcutStep^[r] x = a*q+s) (sm : s<a) : a ≤ 2^r*s := by
  have cap : shortcutSlope r x*q ≤ shortcutStep^[r] x := by rw [rate,eq]; omega
  obtain ⟨hs,hw⟩ := shortcutIterate_sub_pow_block r x q cap
  let w := x-2^r*q
  have bound : shortcutSlope r w = a := hs.trans rate
  have val : shortcutStep^[r] w=s := by
    have d : shortcutStep^[r] x/a=q := by
      rw [eq,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega : 0<a),Nat.div_eq_of_lt sm,zero_add]
    have mod : shortcutStep^[r] x%a=s := by
      rw [eq,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
    rw [show w=x-2^r*q from rfl,hw,rate,← d,← Nat.mod_eq_sub_mul_div,mod]
  have wp : 0<w := by
    by_contra! h
    have zero (k : ℕ) : shortcutSlope k 0=1 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [shortcutSlope,shortcutStep,ih]
    rw [show w=0 by omega,zero] at bound
    omega
  apply (Nat.le_mul_of_pos_right a wp).trans
  simpa only [bound,val] using shortcutSlope_mul_le_shortcutIterate r w

#print axioms suffix
#print axioms small_remainder
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function

variable {n F J z i f : ℕ}

private theorem countSum (h f z : ℕ) :
    shortcutOddCount (h+f) z =
      shortcutOddCount h z + shortcutOddCount f (shortcutStep^[h] z) := by
  apply Nat.pow_right_injective (by decide : 2≤3)
  dsimp only
  rw [pow_add,←shortcutSlope_eq_three_pow,←shortcutSlope_eq_three_pow,
    ←shortcutSlope_eq_three_pow,shortcutSlope_add]

/-- Early arrival forces an exponentially larger visitor clock scale, even
when the joint 2-adic and 3-adic depths are different. -/
theorem early_trade (hn : 0<n) (pj : 0<J) (dy : 2^F∣n+1) (tr : 3^J∣n)
    (hz : z<n) (hit : shortcutStep^[i] z=shortcutStep^[f] n) (hf : f≤ F) :
    3^J < 2^(i-f) := by
  have count := shortcutClockProtected_of_dvd hn dy tr f hf i z hz hit
  have total := shortcutOddCount_le i z
  obtain ⟨h,eh⟩ := Nat.exists_eq_add_of_le (show f≤ i by omega)
  rw [Nat.add_comm] at eh
  rw [eh,countSum] at count
  let x := shortcutStep^[h] z
  let c := f-shortcutOddCount f x
  let d := 3^c
  let b := shortcutSlope f x
  have odd := allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 hf).trans dy)
  have val : 2^f*(shortcutStep^[f] x+1)=3^f*(n+1) := by
    unfold x
    rw [←iterate_add_apply,add_comm f h,←eh,hit]
    exact shortcutIterate_add_one_of_allOdd odd
  have bp : 0<b := shortcutSlope_pos _ _
  have bd : b*d=3^f := by
    unfold b d c
    rw [shortcutSlope_eq_three_pow,←pow_add,Nat.add_sub_of_le (shortcutOddCount_le f x)]
  obtain ⟨lo,hi⟩ := shortcutIterate_add_one_bounds f x
  rw [val] at lo hi
  change b*(x+1) ≤ _ at lo
  change _ ≤ b*x+_ at hi
  have lower : d*n ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [←mul_assoc,bd]
    rw [mul_add,mul_one] at hi
    omega
  have upper : x+1 ≤ d*(n+1) := by
    apply Nat.le_of_mul_le_mul_left _ bp
    rw [←mul_assoc,bd]
    exact lo
  have many : J+c ≤ shortcutOddCount h z := by
    have sc := shortcutOddCount_le f x
    change f+J < shortcutOddCount h z+shortcutOddCount f x at count
    unfold c; omega
  obtain ⟨r,w,short,sc,endpt⟩ := suffix many
  have rate : shortcutSlope r w=3^J*d := by
    rw [shortcutSlope_eq_three_pow,sc,pow_add]
  obtain ⟨q,hq⟩ := tr
  have big : 1<3^J*d := by
    have p : 1 < 3^J := Nat.one_lt_pow (by omega) (by decide)
    exact p.trans_le (Nat.le_mul_of_pos_right _ (by unfold d;positivity))
  have fit : x-d*n < d := by rw [mul_add,mul_one] at upper; omega
  have sm : x-d*n<3^J*d :=
    fit.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have target : shortcutStep^[r] w=3^J*d*q+(x-d*n) := by
    rw [endpt,show 3^J*d*q=d*n by rw [hq];ring]
    exact (Nat.add_sub_of_le lower).symm
  have rem := small_remainder big rate target sm
  have ineq := rem.trans_lt (Nat.mul_lt_mul_of_pos_left fit (by positivity))
  rw [eh,Nat.add_sub_cancel]
  exact (Nat.lt_of_mul_lt_mul_right ineq).trans_le
    (Nat.pow_le_pow_right (by decide) short)

theorem total_depth (hn : 0<n) (pj : 0<F)
    (dy : 2^F∣n+1) (tr : 3^F∣n)
    (hz : z<n) (hit : shortcutStep^[i] z=shortcutStep^[f] n) :
    3^F < 2^(f+i) := by
  rcases le_total f F with hf|hf
  · exact (early_trade hn pj dy tr hz hit hf).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact late_total dy hz hit hf

#print axioms early_trade
#print axioms total_depth
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function
variable {n k z i f t : ℕ}

private theorem by_gain {L : ℕ} (hz : z<n)
    (hit : shortcutStep^[i] z=shortcutStep^[f] n)
    (lo : L*(n+1) ≤ 2^f*(shortcutStep^[f] n+1)) :
    L < 2^(f+i) := by
  have h : L*2^i < 2^f*3^i := by
    have hi : 2^i * (shortcutStep^[i] z + 1) < 3^i * (n+1) := calc
      _ ≤ shortcutSlope i z * z + 3^i := (shortcutIterate_add_one_bounds i z).2
      _ ≤ 3^i * (z+1) := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right z (shortcutSlope_le_three_pow i z)) _
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
    calc
      L * 2^i * (n+1) = 2^i * (L * (n+1)) := by ring
      _ ≤ 2^i * (2^f * (shortcutStep^[f] n + 1)) := Nat.mul_le_mul_left _ lo
      _ = 2^f * (2^i * (shortcutStep^[i] z + 1)) := by rw [hit, mul_left_comm]
      _ < 2^f * (3^i * (n+1)) := Nat.mul_lt_mul_of_pos_left hi (by positivity)
      _ = 2^f * 3^i * (n+1) := (mul_assoc _ _ _).symm
  have le : 3^i ≤ (2:ℕ)^i * 2^i := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have t : L * 2^i < 2^(f+i)*2^i := by
    rw [pow_add,mul_assoc]
    exact h.trans_le (Nat.mul_le_mul_left _ le)
  exact Nat.lt_of_mul_lt_mul_right t

private theorem no_terminal {n z i : ℕ} (dv : 3∣n) (sm : z<n)
    (hit : shortcutStep^[i] z=n) : False := by
  induction i generalizing n with
  | zero => change z=n at hit; omega
  | succ i ih =>
    rw [iterate_succ_apply'] at hit
    obtain ⟨e,d⟩ := (shortcutStep_dvd_three_iff _).mp (show 3∣shortcutStep (shortcutStep^[i] z) by rwa [hit])
    rw [shortcutStep,ite_eq_left e] at hit
    exact ih d (by omega) rfl

/-- A sharp bound in total clock on the residual family. -/
theorem price_floor (hk : 2≤ k) (hn : 0<n) (eq : n+1=2^(k+1)*t)
    (ht : (3^k*t)%4=1) (tr : 3^(k+1)∣n) (hz : z<n)
    (hit : shortcutStep^[i] z=shortcutStep^[f] n) :
    3^(k+2) < 2^(f+i) := by
  have dy : 2^(k+1)∣n+1 := ⟨t,eq⟩
  have early {j s : ℕ} (sj : j≤ k+1) (arr : shortcutStep^[s] z=shortcutStep^[j] n) :
      3^(k+2)<2^(j+s) := by
    have pos : j≠0 := by
      rintro rfl
      exact no_terminal ((dvd_pow_self 3 (by omega : k+1≠0)).trans tr) hz arr
    have o := shortcutClockProtected_of_dvd hn dy tr _ sj _ _ hz arr
    have cnt := shortcutOddCount_le s z
    have g := early_trade hn (by omega) dy tr hz arr sj
    have a := Nat.pow_le_pow_right (by decide : 0<2)
      (show s-j+2≤ j+s by omega)
    rw [pow_add] at a
    rw [pow_succ]
    omega
  by_cases small : f≤ k+1
  · exact early small hit
  have all := allOddShortcutPrefix_of_dvd_add_one dy
  have h := shortcutIterate_add_one_of_allOdd all
  have rise : shortcutStep^[k+1] n+1=3^(k+1)*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (k+1))
    rw [h,eq];ring
  rw [pow_succ',mul_assoc] at rise
  have half : 2*shortcutStep^[k+2] n=shortcutStep^[k+1] n := by
    rw [iterate_succ_apply',shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  by_cases mid : f=k+2
  · subst f
    cases i with
    | zero =>
      have o := oddCount_gt_of_smaller_shortcutMerger_allOdd_then_even
        (show 2≤ k+1 by omega) hn hz all (by rw [Nat.even_iff];omega) hit
      have := shortcutOddCount_le 0 z
      omega
    | succ i =>
      have back : shortcutStep^[i] z=shortcutStep^[k+1] n := by
        rw [iterate_succ_apply',shortcutStep] at hit
        split_ifs at hit with e <;> rw [Nat.even_iff] at e <;> omega
      exact (early le_rfl back).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have bump : 2*shortcutStep^[k+3] n=3*shortcutStep^[k+2] n+1 := by
    rw [iterate_succ_apply',shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have mono : Monotone (fun j : ℕ => 2^j * (shortcutStep^[j] n + 1)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [iterate_succ_apply',pow_succ,mul_assoc]
    apply Nat.mul_le_mul_left
    rw [shortcutStep]
    split <;> omega
  apply by_gain hz hit
  refine le_trans ?_ (mono (show k+3≤ f by omega))
  change _ ≤ 2^(k+3)*(shortcutStep^[k+3] n+1)
  rw [pow_succ 3 (k+1),mul_comm _ 3,mul_assoc 3,←h,show 2^(k+3)=2^(k+1)*4 by ring]
  rw [mul_left_comm 3, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms price_floor
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function

private theorem stripHalves (r q : ℕ) : shortcutStep^[r] (2^r*q) = q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply,shortcutStep,
      ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide),ih]

/-- A prescribed run of even steps after the first two post-rise
letters realizes the target-only clock. -/
theorem attain {k D n t : ℕ} (hk : 2≤ k) (hd : k+3≤ D) (up : 3^(k+2)<2^D)
    (hn : 1<n) (eq : n+1=2^(k+1)*t) (ht : (3^k*t)%4=1)
    (run : 3^(k+2)*t % 2^(D-(k+1)) = 1) (htbig : 2^(D-(k+1))≤ t) :
    0<shortcutStep^[D] n ∧ shortcutStep^[D] n<n := by
  have rise : shortcutStep^[k+1] n + 1 = 3^(k+1)*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) (n:=k+1))
    rw [shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one ⟨t,eq⟩),eq]
    ring
  rw [pow_succ',mul_assoc] at rise
  have half : 2 * shortcutStep^[k+2] n = shortcutStep^[k+1] n := by
    rw [iterate_succ_apply', shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have bump : 4 * shortcutStep^[k+3] n + 1 = 3^(k+2) * t := by
    rw [iterate_succ_apply',shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega),
      pow_succ' 3 (k+1),mul_assoc 3,pow_succ' 3 k,mul_assoc 3]
    omega
  let q := 3^(k+2)*t / 2^(D-(k+1))
  have div : 1 + 2^(D-(k+1))*q = 3^(k+2)*t := by
    simpa only [run] using Nat.mod_add_div (3^(k+2)*t) (2^(D-(k+1)))
  have fact : shortcutStep^[k+3] n = 2^(D-(k+3))*q := by
    rw [show D-(k+1) = 2 + (D-(k+3)) by omega,pow_add, mul_assoc] at div
    norm_num at div
    omega
  have result : shortcutStep^[D] n = q := by
    conv_lhs => rw [← Nat.sub_add_cancel hd,iterate_add_apply,fact,stripHalves]
  rw [result]
  constructor
  · have pt : 0<t := by
      by_contra! h
      rw [show t=0 by omega,mul_zero] at eq
      omega
    have high := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤ k+2 by omega)
    have gt : 1 < 3^(k+2)*t :=
      lt_of_lt_of_le (by omega : 1 < 3^(k+2)) (Nat.le_mul_of_pos_right _ pt)
    by_contra! h
    rw [show q=0 by omega,mul_zero] at div
    omega
  · have pay := Nat.mul_le_mul_right t (show 3^(k+2)+1 ≤ 2^D by omega)
    rw [Nat.add_mul,one_mul] at pay
    have cap : 2^(D-(k+1))*(n+1)=2^D*t := by
      rw [eq,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
    have strict : 2^(D-(k+1))*(q+1) < 2^(D-(k+1))*(n+1) := by
      rw [cap,mul_add,mul_one]
      omega
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left strict)

#print axioms attain
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor

private theorem invert_nat {A B : ℕ} (h : Nat.Coprime A B) :
    ∃ x : ℕ, Nat.ModEq B (A*x) 1 := by
  obtain ⟨z, hz, hz'⟩ := Nat.chineseRemainder h 0 1
  obtain ⟨x, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  exact ⟨x,hz'⟩

/-- Choose the two inverse residues simultaneously, with a full period of slack. -/
theorem extension {k D : ℕ} (hk : 11≤ k) (hd : k+3≤ D) :
    ∃ a : ℕ, ∀ b : ℕ, let n:=a+2^D*3^(k+1)*b
    1<n ∧ MixedShortcutCandidate n ∧ 3^(k+1)∣n ∧
      ∃ t, n+1=2^(k+1)*t ∧ (3^k*t)%4=1 ∧
        3^(k+2)*t%2^(D-(k+1))=1 ∧ 2^(D-(k+1))≤ t := by
  let E := D-(k+1)
  have add : k+1+E=D := by dsimp [E]; omega
  have ee : 2≤ E := by dsimp [E]; omega
  have cp (i j : ℕ) : Nat.Coprime (2^i) (3^j) :=
    ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
  obtain ⟨u,hu⟩ := invert_nat (cp E (k+2)).symm
  obtain ⟨v,hv⟩ := invert_nat (cp (k+1) (k+1))
  obtain ⟨c,cu,cv⟩ := Nat.chineseRemainder (cp E (k+1)) u v
  let t (b : ℕ) := c+2^E*3^(k+1)*(b+1)
  let a := 2^(k+1)*t 0-1
  refine ⟨a, fun b => ?_⟩
  let n := a+2^D*3^(k+1)*b
  have hlarge (i : ℕ) : 2^E ≤ t i := by
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0<3^(k+1)))
      (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)) (Nat.le_add_left _ _))
  have e4 : 4 ≤ 2^E := Nat.pow_le_pow_right (by decide : 0<2) ee
  have gt (i : ℕ) : 4 ≤ 2^(k+1)*t i := (e4.trans (hlarge i)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have eq : n+1=2^(k+1)*t b := by
    have h : a+1=2^(k+1)*t 0 := Nat.sub_add_cancel (by have := gt 0; omega)
    change a+2^D*3^(k+1)*b+1=_
    rw [Nat.add_right_comm,h,←add,pow_add]
    unfold t
    ring
  have dy : Nat.ModEq (2^E) (t b) u := by
    apply Nat.ModEq.trans _ cu
    unfold t
    rw [mul_assoc, Nat.ModEq, Nat.add_mul_mod_self_left]
  have te : Nat.ModEq (3^(k+1)) (t b) v := by
    apply Nat.ModEq.trans _ cv
    unfold t
    rw [mul_comm (2^E),mul_assoc, Nat.ModEq, Nat.add_mul_mod_self_left]
  have tn : 3^(k+1) ∣ n := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' 1
    rw [eq,Nat.zero_add]
    exact (te.mul_left _).trans hv
  have mix : MixedShortcutCandidate n :=
    mixedShortcutCandidate_of_dvd
      ((pow_dvd_pow 2 (by omega : 12≤ k+1)).trans ⟨t b,eq⟩)
      ((pow_dvd_pow 3 (by omega : 7≤ k+1)).trans tn)
  have exactDy : Nat.ModEq (2^E) (3^(k+2)*t b) 1 := (dy.mul_left _).trans hu
  have reduced : Nat.ModEq 4 (3^(k+2)*t b) 1 :=
    exactDy.of_dvd (pow_dvd_pow 2 ee)
  have res : (3^k*t b)%4=1 := by
    rw [Nat.ModEq,pow_add,mul_comm (3^k),mul_assoc] at reduced
    norm_num at reduced
    omega
  have exactOne : 3^(k+2)*t b%2^E=1 :=
    Eq.trans exactDy (Nat.mod_eq_of_lt (by omega : 1<2^E))
  exact ⟨show 1<n by have := gt b; omega,mix,tn,t b,eq,res,exactOne,hlarge b⟩

#print axioms extension
end CollatzConjecture.SideDoor

namespace CollatzConjecture.SideDoor
open Function

/-- The least total clock is attained with a zero visitor clock on a
full progression of mixed candidates for each residual parameter. -/
theorem sharp_total (k : ℕ) (hk : 11≤ k) :
    ∃ D a : ℕ, 2^(D-1)≤3^(k+2) ∧ 3^(k+2)<2^D ∧
      ∀ b : ℕ, let n := a+2^D*3^(k+1)*b
      1<n ∧ MixedShortcutCandidate n ∧ 3^(k+1)∣n ∧
      (∃ t, n+1=2^(k+1)*t ∧ (3^k*t)%4=1) ∧
      (0<shortcutStep^[D] n ∧ shortcutStep^[D] n<n) ∧
      ∀ f i z : ℕ, z<n → shortcutStep^[i] z=shortcutStep^[f] n → D≤ f+i := by
  have existsD : ∃ d : ℕ, 3^(k+2)<2^d := by
    refine ⟨2*(k+2),?_⟩
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  let D := Nat.find existsD
  have up : 3^(k+2)<2^D := Nat.find_spec existsD
  have hd : k+3≤ D := by
    by_contra! bad
    have x := Nat.pow_le_pow_right (by decide : 0<2) (show D≤ k+2 by omega)
    exact up.not_ge (x.trans (Nat.pow_le_pow_left (by decide) _))
  have low : 2^(D-1)≤3^(k+2) :=
    le_of_not_gt fun lt => Nat.find_min existsD (show D-1<D by omega) lt
  obtain ⟨a,all⟩ := extension hk hd
  refine ⟨D,a,low,up,fun b => ?_⟩
  obtain ⟨hn,c,tr,t,eq,ht,run,big⟩ := all b
  refine ⟨hn,c,tr,⟨t,eq,ht⟩,attain (by omega) hd up hn eq ht run big,?_⟩
  intro f i z hz hit
  exact Nat.find_min' existsD (price_floor (by omega) (Nat.zero_lt_of_lt hn) eq ht tr hz hit)

#print axioms sharp_total
end CollatzConjecture.SideDoor
