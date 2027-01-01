import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.SparsePureTernary39
open Function

private theorem even_step {x y : ℕ} (hx : x = 2*y) : shortcutStep x = y := by
  have ev : Even x := by rw [Nat.even_iff]; omega
  delta shortcutStep
  rw [ite_eq_left ev]
  omega

private theorem odd_step {x y : ℕ} (hx : x % 2 = 1) (hy : 3*x+1 = 2*y) :
    shortcutStep x = y := by
  have ev : ¬ Even x := by rw [Nat.even_iff]; omega
  delta shortcutStep
  rw [ite_eq_right ev]
  omega

private theorem lower_tail (k : ℕ) :
    shortcutStep^[5] (104+1536*k) = 10+144*k := by
  have h0 : shortcutStep (104+1536*k) = 52+768*k := even_step (by omega)
  have h1 : shortcutStep (52+768*k) = 26+384*k := even_step (by omega)
  have h2 : shortcutStep (26+384*k) = 13+192*k := even_step (by omega)
  have h3 : shortcutStep (13+192*k) = 20+288*k := odd_step (by omega) (by omega)
  have h4 : shortcutStep (20+288*k) = 10+144*k := even_step (by omega)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))) = _
  rw [h0,h1,h2,h3,h4]

private theorem upper_tail (k : ℕ) :
    shortcutStep^[5] (314+4608*k) = 89+1296*k := by
  have h0 : shortcutStep (314+4608*k) = 157+2304*k := even_step (by omega)
  have h1 : shortcutStep (157+2304*k) = 236+3456*k := odd_step (by omega) (by omega)
  have h2 : shortcutStep (236+3456*k) = 118+1728*k := even_step (by omega)
  have h3 : shortcutStep (118+1728*k) = 59+864*k := even_step (by omega)
  have h4 : shortcutStep (59+864*k) = 89+1296*k := odd_step (by omega) (by omega)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))) = _
  rw [h0,h1,h2,h3,h4]

private theorem oddRun (r a : ℕ) (ha : 0 < a) :
    shortcutStep^[r] (2^r*a-1) = 3^r*a-1 := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    have positive : 0<2^r*a := by positivity
    have num : 2^(r+1)*a = 2*(2^r*a) := by rw [pow_succ]; ring
    have odd : ¬ Even (2*(2^r*a)-1) := by rw [Nat.even_iff]; omega
    have move : shortcutStep (2^(r+1)*a-1) = 2^r*(3*a)-1 := by
      rw [num,shortcutStep,ite_eq_right odd]
      have three : 2^r*(3*a)=3*(2^r*a) := by ring
      omega
    rw [Function.iterate_succ_apply,move,ih _ (by omega),pow_succ,Nat.mul_assoc]

private theorem positive_arg {B A a : ℕ} (room : 5<32*B) (pole : 32*B=A*a+5) : 0<a := by
  cases a with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add] at pole
    exact (not_lt_of_ge pole.le room).elim
  | succ a => exact Nat.zero_lt_succ _

private theorem donor_pos {D a : ℕ} (two : 2≤D) (ap : 0<a) : 0<D*a-1 := by
  have h : 2≤D*a := two.trans (Nat.le_mul_of_pos_right D ap)
  omega

private theorem donor_fits {B A D a : ℕ} (pole : 32*B=A*a+5) (rate : 32*(196609*D)≤A) :
    196609*(D*a-1)<B := by
  apply Nat.lt_of_mul_lt_mul_left (a:=32)
  calc
    32*(196609*(D*a-1)) ≤ 32*(196609*(D*a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = (32*(196609*D))*a := by ring
    _ ≤ A*a := Nat.mul_le_mul_right a rate
    _ < A*a+5 := by omega
    _ = 32*B := pole.symm

private theorem count_fits {B A a : ℕ} (pole : 32*B=A*a+5) (ap : 0<a) (bp : B≠0)
    (rate : 32*2^44≤A) : 44≤B.log2+1 := by
  have h : 32*2^44≤32*B := calc
    _ ≤ A := rate
    _ ≤ A*a := Nat.le_mul_of_pos_right A ap
    _ ≤ A*a+5 := Nat.le_add_right _ _
    _ = 32*B := pole.symm
  have fit : 2^44≤B := Nat.le_of_mul_le_mul_left h (by decide : 0<32)
  exact (Nat.le_log2 bp).mpr fit |>.trans (Nat.le_succ _)

private theorem low_linear (k x : ℕ) (h : 32*(10+144*k)=3*x+5) : x-1=104+1536*k := by omega
private theorem high_linear (k x : ℕ) (h : 32*(10+144*k)=x+5) : x-1=314+4608*k := by omega
private theorem upper_value (k : ℕ) : 89+1296*k=9*(10+144*k)-1 := by omega
private theorem room (k : ℕ) : 5<32*(10+144*k) := by omega
private theorem positive_b (k : ℕ) : 10+144*k≠0 := by omega
private theorem first_split (a : ℕ) : 3^39*a=3*(3^38*a) :=
  calc _ = (3*3^38)*a := congrArg (·*a) (by decide +kernel : (3:ℕ)^39=3*3^38)
       _ = _ := Nat.mul_assoc _ _ _

private theorem prepend_odd (r a : ℕ) (ap : 0<a) {x B : ℕ}
    (entry : 3^r*a-1=x) (exit : shortcutStep^[5] x=B) :
    shortcutStep^[5+r] (2^r*a-1)=B := by
  rw [Function.iterate_add_apply]
  exact (congrArg (shortcutStep^[5]) ((oddRun r a ap).trans entry)).trans exit

/-- Both concrete ancestors fit the same original budget and bit horizon. -/
theorem donors (k a : ℕ) (pole : 32*(10+144*k) = 3^39*a+5) :
    0 < 2^38*a-1 ∧ 196609*(2^38*a-1) < 10+144*k ∧
    shortcutStep^[43] (2^38*a-1) = 10+144*k ∧
    0 < 2^39*a-1 ∧ 196609*(2^39*a-1) < 10+144*k ∧
    shortcutStep^[44] (2^39*a-1) = 9*(10+144*k)-1 ∧
    44 ≤ (10+144*k).log2+1 := by
  have ap := positive_arg (room k) pole
  have h38 := low_linear k (3^38*a) (pole.trans (congrArg (·+5) (first_split a)))
  have h39 := high_linear k (3^39*a) pole
  exact ⟨donor_pos (by decide +kernel : 2≤2^38) ap,
    donor_fits pole (by decide +kernel : 32*(196609*2^38)≤3^39),
    prepend_odd 38 a ap h38 (lower_tail k),
    donor_pos (by decide +kernel : 2≤2^39) ap,
    donor_fits pole (by decide +kernel : 32*(196609*2^39)≤3^39),
    prepend_odd 39 a ap h39 ((upper_tail k).trans (upper_value k)),
    count_fits pole ap (positive_b k) (by decide +kernel)⟩

theorem full_pair (k : ℕ) (pole : 3^39 ∣ 32*(10+144*k)-5) :
    TriplingFullHorizonResidual.fullPair k = true := by
  obtain ⟨a,ha⟩ := pole
  have addr : 32*(10+144*k) = 3^39*a+5 :=
    (Nat.sub_add_cancel (room k).le).symm.trans (congrArg (·+5) ha)
  obtain ⟨dp,dc,dh,ep,ec,eh,clk⟩ := donors k a addr
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(TriplingShortAncestorResidual.search_iff ..).mpr
    ⟨2^38*a-1,43,dp,dc.le,(by decide : 43≤44).trans clk,dh⟩,
    (TriplingShortAncestorResidual.search_iff ..).mpr
    ⟨2^39*a-1,44,ep,ec.le,clk,eh⟩⟩

theorem outside (k : ℕ) (pole : 3^39 ∣ 32*(10+144*k)-5) :
    ¬TriplingFullHorizonResidual.Residual4 (10+144*k) := by
  have ix : (10+144*k)/144 = k := by omega
  have yes : TriplingFullHorizonResidual.test4 k = true := by
    delta TriplingFullHorizonResidual.test4
    rw [full_pair k pole,Bool.or_true]
  intro rejected
  change TriplingFullHorizonResidual.test4 ((10+144*k)/144) = false at rejected
  rw [ix,yes] at rejected
  exact Bool.noConfusion rejected

#print axioms donors
#print axioms full_pair
#print axioms outside

end CollatzConjecture.SparsePureTernary39
