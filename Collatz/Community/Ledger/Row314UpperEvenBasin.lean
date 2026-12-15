import Collatz.Community.Ledger.Row314OffRaySelectiveBridge


namespace CollatzConjecture.Row314UpperEvenBasin
open Row314OffRayTwoGate (step odds iterate_shift buyer upper)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

theorem prefix_affine (t i : ℕ) (clock : i ≤ 29) :
    (step^[i]) (buyer t) = (step^[i]) 82+3^(odds i 82)*(9*2^(29-i)*t) ∧
    (step^[i]) (upper (buyer t)) = (step^[i]) 737+3^(odds i 737)*(81*2^(29-i)*t) := by
  have power : (2:ℕ)^i*2^(29-i)=2^29 := by rw [← pow_add,Nat.add_sub_of_le clock]
  have low : buyer t=82+2^i*(9*2^(29-i)*t) := by
    unfold buyer
    rw [show (576:ℕ)*2^23=2^29*9 by decide, ←power]
    ring
  have high : upper (buyer t)=737+2^i*(81*2^(29-i)*t) := by
    unfold upper
    rw [low,Nat.mul_add,show 9*(2^i*(9*2^(29-i)*t))=2^i*(81*2^(29-i)*t) by ring]
    omega
  rw [high,low,iterate_shift,iterate_shift]
  exact ⟨rfl,rfl⟩

theorem checkpoint (t : ℕ) :
    (step^[29]) (buyer t)=566+9*3^20*t ∧
      (step^[29]) (upper (buyer t))=182+81*3^17*t := by
  obtain ⟨lo,hi⟩ := prefix_affine t 29 le_rfl
  have base : (step^[29]) 82=566 ∧ (step^[29]) 737=182 ∧
    odds 29 82=20 ∧ odds 29 737=17 := by decide +kernel
  rw [base.1,base.2.2.1] at lo
  rw [base.2.1,base.2.2.2] at hi
  constructor
  · rw [lo,Nat.sub_self,pow_zero,Nat.mul_one]
    ring
  · rw [hi,Nat.sub_self,pow_zero,Nat.mul_one]
    ring

private theorem halve (j x : ℕ) : (step^[j]) (2^j*x)=x := by
  have zero (n : ℕ) : (step^[n]) 0=0 ∧ odds n 0=0 := by
    induction n with
    | zero => simp [odds]
    | succ n ih => simpa [odds, step,Function.iterate_succ_apply] using ih
  simpa only [Nat.zero_add,(zero j).1,(zero j).2,pow_zero,Nat.one_mul]
    using iterate_shift j 0 x

abbrev basinExponent : ℕ := 20576
private abbrev m : ℕ := 5*2057
private abbrev intervalCost : ℕ := 2^4096*196609

private theorem odds_add (i j n : ℕ) :
    odds (i+j) n=odds i n+odds j ((step^[i]) n) := by
  induction i generalizing n with
  | zero => simp [odds]
  | succ i ih =>
    have count : i+1+j=(i+j)+1 := by omega
    rw [count,Function.iterate_succ_apply]
    simp only [odds, ih]
    omega

private theorem cycle (k : ℕ) : (step^[2*k]) 1=1 ∧ odds (2*k) 1=k := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    have count : 2*(k+1)=2+2*k := by omega
    have base : (step^[2]) 1=1 ∧ odds 2 1=1 := by decide +kernel
    rw [count,odds_add,base.1,base.2,ih.2]
    rw [show 2+2*k=2*k+2 by omega,Function.iterate_add_apply,base.1,ih.1]
    exact ⟨rfl,by omega⟩

private theorem odds_twenty (k : ℕ) :
    (step^[6+2*k]) 20=1 ∧ odds (6+2*k) 20=k+1 := by
  have base : (step^[6]) 20=1 ∧ odds 6 20=1 := by decide +kernel
  rw [odds_add,base.1,base.2,(cycle k).2]
  rw [show 6+2*k=2*k+6 by omega,Function.iterate_add_apply,base.1,(cycle k).1]
  exact ⟨rfl,by omega⟩

private theorem power_cash : 30*intervalCost*3^m ≤ 2^basinExponent := by
  have rate : (4:ℕ)^2057*(3:ℕ)^m≤(4:ℕ)^m := by
    unfold m
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide : 4*3^5 ≤ 4^5) _
  have scale : 30*intervalCost ≤ (64:ℕ)*4^2057 := by
    calc
      30*intervalCost = (30*196609)*2^4096 := by unfold intervalCost; ring
      _ ≤ 2^23*2^4096 := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(23+4096) := (pow_add ..).symm
      _ ≤ 2^(6+2*2057) := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
      _ = 64*4^2057 := by
        rw [show (64:ℕ)=2^6 by decide,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]
  calc
    30*intervalCost*3^m ≤ (64*4^2057)*3^m := Nat.mul_le_mul_right _ scale
    _ = 64*(4^2057*3^m) := Nat.mul_assoc ..
    _ ≤ 64*4^m := Nat.mul_le_mul_left _ rate
    _ = 2^basinExponent := by
      rw [show (64:ℕ)=2^6 by decide,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,
        show 6+2*m=basinExponent by decide]

theorem upper_even_endpoints (t : ℕ) (even : (2:ℕ)^basinExponent ∣ 182+81*3^17*t) :
    ∃ q, 0 < q ∧
      (step^[basinExponent+29]) (buyer t)=1+3^(m+2)*q ∧
      (step^[basinExponent+29]) (upper (buyer t))=q ∧
      intervalCost*(1+3^(m+2)*q) ≤ buyer t := by
  obtain ⟨q,equation⟩ := even
  have qPos : 0 < q := by
    by_contra h
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at equation
    omega
  have low : (step^[29]) (buyer t)=20+2^basinExponent*(3*q) := by
    calc
      (step^[29]) (buyer t)=566+9*3^20*t := (checkpoint t).1
      _=20+3*(182+81*3^17*t) := by ring
      _=20+2^basinExponent*(3*q) := by rw [equation,Nat.mul_left_comm 3 _ q]
  have high : (step^[29]) (upper (buyer t))=2^basinExponent*q :=
    (checkpoint t).2.trans equation
  have base : (step^[basinExponent]) 20=1 ∧ odds basinExponent 20=m+1 :=
    odds_twenty m
  have low_end : (step^[basinExponent+29]) (buyer t)=1+3^(m+2)*q := by
    rw [Function.iterate_add_apply,low,iterate_shift,base.1,base.2]
    rw [show (3:ℕ)^(m+2)=3^(m+1)*3 by exact pow_succ ..,Nat.mul_assoc]
  have high_end : (step^[basinExponent+29]) (upper (buyer t))=q := by
    rw [Function.iterate_add_apply,high,halve]
  have size : 182+81*3^17*t ≤ 3*buyer t := by
    have coeff : (81:ℕ)*3^17 ≤ 3*(576*2^23) := by decide
    unfold buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ coeff)
  have one : 1 ≤ (3:ℕ)^m*q := Nat.mul_pos (Nat.pow_pos (by decide)) qPos
  have endpoint : 1+3^(m+2)*q ≤ 10*(3^m*q) := by
    rw [pow_add,show ((3:ℕ)^m*3^2)*q=9*(3^m*q) by ring]
    omega
  have scale : 3*(intervalCost*(1+3^(m+2)*q)) ≤ 3*buyer t := by
    calc
      3*(intervalCost*(1+3^(m+2)*q)) ≤ 3*(intervalCost*(10*(3^m*q))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ endpoint)
      _ = (30*intervalCost*3^m)*q := by ring
      _ ≤ 2^basinExponent*q := Nat.mul_le_mul_right _ power_cash
      _ = 182+81*3^17*t := equation.symm
      _ ≤ 3*buyer t := size
  exact ⟨q,qPos,low_end,high_end,Nat.le_of_mul_le_mul_left scale (by decide)⟩

#print axioms upper_even_endpoints

theorem no_source_upper_even {t : ℕ}
    (even : (2:ℕ)^basinExponent ∣ 182+81*3^17*t) :
    ¬Row314ResidualBuyerRank.Source (2^24*t) := by
  intro source
  have address : Row314CommonRank.parent (2^24*t)=buyer t := by
    unfold Row314CommonRank.parent buyer
    omega
  have stepEq : step = shortcutStep := by
    funext n
    exact TriplingProfile214.stepN_eq n
  have row : buyer t%288=82 := by unfold buyer; omega
  have oldFloor : buyer t≤Row314PrepaidFrontier.old (buyer t) :=
    Row314LargeReentry.physical _ row
  have previousFloor : buyer t≤Row314ExternalBudget.previous (buyer t) :=
    Row314PrepaidRank.physical oldFloor
  obtain ⟨q,qp,lower,upperContact,fit⟩ := upper_even_endpoints t even
  let endpoint := 1+3^(m+2)*q
  let B := Row314ExternalBudget.previous (buyer t)
  let I := Row314ExternalFrontier.intervalCost
  have cash : I*endpoint≤B := fit.trans previousFloor
  have posCost : 0<I := Nat.mul_pos (Nat.two_pow_pos _) (by decide : 0 < 196609)
  have room : endpoint≤B/I := (Nat.le_div_iff_mul_le posCost).mpr
    (by simpa only [Nat.mul_comm] using cash)
  have qRoom : q≤endpoint := by
    have one : q≤3^(m+2)*q := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact one.trans (Nat.le_add_left _ _)
  have endpointPos : 0 < endpoint :=
    (by decide : 0 < 1).trans_le (Nat.le_add_right _ _)
  have lo : Row314FundedBasin.Path Row314ExternalBudget.previous B (buyer t) endpoint :=
    Row314FundedBasin.of_meets ⟨basinExponent+29,0,
      by simpa only [←stepEq,Function.iterate_zero,id_eq] using lower⟩
  have hi : Row314FundedBasin.Path Row314ExternalBudget.previous B (upper (buyer t)) q :=
    Row314FundedBasin.of_meets ⟨basinExponent+29,0,
      by simpa only [←stepEq,Function.iterate_zero,id_eq] using upperContact⟩
  have gap : Row314ExternalFrontier.Gap (buyer t) := address ▸ source.gap
  rcases gap with avoidLow | avoidHigh
  · exact avoidLow endpoint endpointPos room lo
  · exact avoidHigh q qp (qRoom.trans room) hi

#print axioms no_source_upper_even
end CollatzConjecture.Row314UpperEvenBasin
