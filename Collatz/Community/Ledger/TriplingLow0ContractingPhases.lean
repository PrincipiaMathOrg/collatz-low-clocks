import Collatz.Community.Ledger.TriplingLow0ContractingTail

/-! Extend the admitted unbounded return to the other two binary valuation
remainders. All three branches use the same original caller and two earlier
edges. Each new clock and budget is proved for all depths; private CRT proofs
establish cofinal callers at every depth. Residual window tests remain open. -/
namespace CollatzConjecture.TriplingLow0ContractingPhases
open Function
open private oh_run from Collatz.Community.Ledger.TriplingLow0ContractingTail
open private ooh_run physical_paths from Collatz.Community.Ledger.TriplingLow0PredecessorBoundedDepth
open private oohh_exit from Collatz.Community.Ledger.TriplingLow0PredecessorRemainderOne

private theorem oohoh_exit (c : ℕ) (odd : Odd c) :
    shortcutStep^[5] (16*c-5) = (27*c-7)/2 := by
  obtain ⟨w,hw⟩ := odd
  have h := shortcutIterate_add_pow 5 11 w
  rw [show shortcutStep^[5] 11=10 by decide,
      show shortcutSlope 5 11=27 by decide] at h
  rw [show 16*c-5=11+2^5*w by omega,h]
  omega

private theorem phase_one_clock (r s v z : ℕ) (vp : 0 < v) (vo : Odd v)
    (tail : 9^(r+1)*v=7+2*4^s*z) :
    shortcutStep^[3*r+4+2*s] (8*8^r*v-5)=1+3^s*z := by
  have co : Odd (9^r*v) := (show Odd (9:ℕ) by decide).pow.mul vo
  rw [show 3*r+4+2*s=2*s+(4+3*r) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,
    show 8*8^r*v-5=4*8^r*(2*v)-5 by congr 1;ring,
    ooh_run r (2*v) (by omega),
    show 4*9^r*(2*v)-5=8*(9^r*v)-5 by congr 1;ring,
    oohh_exit _ co]
  have exit : (9*(9^r*v)-5)/2=1+4^s*z := by
    rw [pow_succ] at tail
    have eq : 9*(9^r*v)=7+2*4^s*z := by nlinarith only [tail]
    rw [eq, Nat.mul_assoc]
    omega
  rw [exit,oh_run]

private theorem phase_two_clock (r s v z : ℕ) (vp : 0 < v) (vo : Odd v)
    (tail : 3*9^(r+1)*v=9+2*4^s*z) :
    shortcutStep^[3*r+5+2*s] (16*8^r*v-5)=1+3^s*z := by
  have co : Odd (9^r*v) := (show Odd (9:ℕ) by decide).pow.mul vo
  rw [show 3*r+5+2*s=2*s+(5+3*r) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,
    show 16*8^r*v-5=4*8^r*(4*v)-5 by congr 1;ring,
    ooh_run r (4*v) (by omega),
    show 4*9^r*(4*v)-5=16*(9^r*v)-5 by congr 1;ring,
    oohoh_exit _ co]
  have exit : (27*(9^r*v)-7)/2=1+4^s*z := by
    rw [pow_succ] at tail
    have eq : 27*(9^r*v)=9+2*4^s*z := by nlinarith only [tail]
    rw [eq, Nat.mul_assoc]
    omega
  rw [exit,oh_run]

private theorem paired_one (a : ℕ) :
    3^a*9^(2+a)  ≤  13*4^a*8^(1+a) := by
  induction a with
  | zero => decide
  | succ a ih =>
      rw [show 2+(a+1)=(2+a)+1 by omega,
          show 1+(a+1)=(1+a)+1 by omega,pow_succ,pow_succ,pow_succ,pow_succ]
      calc
        _ = 27*(3^a*9^(2+a)) := by ring
        _  ≤  27*(13*4^a*8^(1+a)) := Nat.mul_le_mul_left 27 ih
        _  ≤  32*(13*4^a*8^(1+a)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

private theorem paired_two (a : ℕ) :
    3^(1+a)*3*9^(2+a)  ≤  26*4^(1+a)*8^(1+a) := by
  induction a with
  | zero => decide
  | succ a ih =>
      rw [show 2+(a+1)=(2+a)+1 by omega,
          show 1+(a+1)=(1+a)+1 by omega,pow_succ,pow_succ,pow_succ,pow_succ]
      calc
        _ = 27*(3^(1+a)*3*9^(2+a)) := by ring
        _  ≤  27*(26*4^(1+a)*8^(1+a)) := Nat.mul_le_mul_left 27 ih
        _  ≤  32*(26*4^(1+a)*8^(1+a)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

private theorem extra_power (A C k s : ℕ) (base : 3^k*A  ≤  4^k*C) (hk : k ≤ s) :
    3^s*A  ≤  4^s*C := by
  obtain ⟨d,hd⟩ : ∃ d,s=k+d := ⟨s-k,by omega⟩
  rw [hd,pow_add,pow_add]
  have extra : 3^d  ≤  4^d := Nat.pow_le_pow_left (by decide) d
  calc
    _ = (3^k*A)*3^d := by ring
    _  ≤  (4^k*C)*3^d := Nat.mul_le_mul_right _ base
    _  ≤  (4^k*C)*4^d := Nat.mul_le_mul_left _ extra
    _ = _ := by ring

private theorem phase_one_price (r s b v z : ℕ) (hr : 1 ≤ r) (hs : r ≤ s+1)
    (factor : b+1=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z) :
    4*(1+3^s*z) ≤ 13*b+17 := by
  obtain ⟨a,ha⟩ : ∃ a,r=1+a := ⟨r-1,by omega⟩
  have base : 3^a*9^(r+1)  ≤  4^a*(13*8^r) := by
    rw [ha,show 1+a+1=2+a by omega]
    nlinarith only [paired_one a]
  have pow := extra_power _ _ a s base (by omega)
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(7+2*4^s*z) ≤ 13*4^s*(b+1) := by
    calc
      _ = 2*((3^s*9^(r+1))*v) := by rw [←tail];ring
      _ ≤ 2*((4^s*(13*8^r))*v) := Nat.mul_le_mul_left 2 scaled
      _ = _ := by rw [factor];ring
  have bound : 4^s*(4*(1+3^s*z)) ≤ 4^s*(13*b+17) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0 < 4^s := by positivity
  nlinarith only [bound,pos]

private theorem phase_two_price (r s b v z : ℕ) (hr : 1 ≤ r) (hs : r ≤ s)
    (factor : b+1=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z) :
    4*(1+3^s*z) ≤ 13*b+17 := by
  obtain ⟨a,ha⟩ : ∃ a,r=1+a := ⟨r-1,by omega⟩
  have base : 3^r*(3*9^(r+1))  ≤  4^r*(26*8^r) := by
    rw [ha,show 1+a+1=2+a by omega]
    nlinarith only [paired_two a]
  have pow := extra_power _ _ r s base hs
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(9+2*4^s*z) ≤ 13*4^s*(b+1) := by
    calc
      _ = 2*((3^s*(3*9^(r+1)))*v) := by rw [←tail];ring
      _ ≤ 2*((4^s*(26*8^r))*v) := Nat.mul_le_mul_left 2 scaled
      _ = _ := by rw [factor];ring
  have bound : 4^s*(4*(1+3^s*z)) ≤ 4^s*(13*b+17) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0 < 4^s := by positivity
  nlinarith only [bound,pos]

private theorem callers (A C K r s L : ℕ)
    (ap : 0 < A) (hr : 1 ≤ r) (co : Odd C) (ko : Odd K)
    (small : K < 2*4^s)
    (ac : Nat.Coprime (A*8^(r-1)) 729)
    (cc : Nat.Coprime C (2*4^s)) :
    ∃ j v z : ℕ, L ≤ j ∧ 0 < v ∧ Odd v ∧
      3192+5832*j=A*8^r*v ∧ C*v=K+2*4^s*z := by
  let M := 2*4^s
  change K < M at small
  have mp : 1 < M := by
    dsimp [M]
    have : 0 < 4^s := by positivity
    omega
  obtain ⟨i,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime ac (by decide : 1 < 729)
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime cc mp
  let crt := Nat.chineseRemainder
    ((show Nat.Coprime 729 2 by decide).mul_right
      ((show Nat.Coprime 729 4 by decide).pow_right s)) (399*i) (K*k)
  let v := crt.val+729*M*(L+400)
  have va : Nat.ModEq 729 v (399*i) := by
    change v%729=(399*i)%729
    dsimp [v,M]
    simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using crt.property.1
  have vb : Nat.ModEq M v (K*k) := by
    change v%M=(K*k)%M
    dsimp [v]
    simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using crt.property.2
  have ia : Nat.ModEq 729 ((A*8^(r-1))*i) 1 := by simpa [Nat.ModEq] using hi
  have ib : Nat.ModEq M (C*k) 1 := by
    simpa [Nat.ModEq,Nat.mod_eq_of_lt mp] using hk
  have a : ((A*8^(r-1))*v)%729=399 := by
    have mul := va.mul_left (A*8^(r-1))
    have target : Nat.ModEq 729 ((A*8^(r-1))*(399*i)) 399 := by
      rw [show (A*8^(r-1))*(399*i)=399*((A*8^(r-1))*i) by ring]
      simpa using ia.mul_left 399
    exact mul.trans target
  have b : (C*v)%M=K := by
    have mul := vb.mul_left C
    have target : Nat.ModEq M (C*(K*k)) K := by
      rw [show C*(K*k)=K*(C*k) by ring]
      simpa using ib.mul_left K
    have h := mul.trans target
    change _=K%M at h
    simpa [Nat.mod_eq_of_lt small] using h
  have vlarge : 729*(L+400) ≤ v := by
    calc
      _ ≤ 729*M*(L+400) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 729 (by omega : 1 ≤ M))
      _ ≤ v := by dsimp [v];omega
  have vp : 0 < v := by omega
  have hlarge : v ≤ (A*8^(r-1))*v := by
    have p : 1 ≤ 8^(r-1) := Nat.one_le_pow _ _ (by decide)
    have coeff : 1 ≤ A*8^(r-1) := by nlinarith only [ap,p]
    simpa using Nat.mul_le_mul_right v coeff
  let j := ((A*8^(r-1))*v)/729
  let z := (C*v)/M
  have hshape : (A*8^(r-1))*v=399+729*j := by dsimp [j];omega
  have factor : 3192+5832*j=A*8^r*v := by
    have exponent : r=(r-1)+1 := by omega
    rw [exponent,pow_succ]
    calc
      _ = 8*(399+729*j) := by ring
      _ = 8*((A*8^(r-1))*v) := by rw [hshape]
      _ = _ := by ring
  have tail : C*v=K+2*4^s*z := by
    have division := Nat.mod_add_div (C*v) M
    rw [b] at division
    exact division.symm
  have two : 2 ∣ M := ⟨4^s,rfl⟩
  have modtwo := (show Nat.ModEq M (C*v) K by
    change _=K%M
    simpa [Nat.mod_eq_of_lt small] using b).of_dvd two
  have vo : Odd v := by
    apply Nat.odd_iff.mpr
    change (C*v)%2=K%2 at modtwo
    simpa [Nat.mul_mod,Nat.odd_iff.mp co,Nat.odd_iff.mp ko] using modtwo
  exact ⟨j,v,z,by omega,vp,vo,factor,tail⟩

private theorem phase_one_cofinal (r L : ℕ) (hr : 1 ≤ r) :
    ∃ j s v z : ℕ, L ≤ j ∧ s=r+3 ∧ 0 < v ∧ Odd v ∧
      3192+5832*j=2*8^r*v ∧ 9^(r+1)*v=7+2*4^s*z := by
  let s := r+3
  have big : 256 ≤ 4^s := by
    have := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (show 4 ≤ s by dsimp [s];omega)
    simpa using this
  have cop9 : Nat.Coprime 9 (2*4^s) :=
    (show Nat.Coprime 9 2 by decide).mul_right ((show Nat.Coprime 9 4 by decide).pow_right s)
  obtain ⟨j,v,z,hj,vp,vo,hf,ht⟩ := callers 2 (9^(r+1)) 7 r s L
    (by decide) hr ((show Odd (9:ℕ) by decide).pow) (by decide) (by omega)
    ((show Nat.Coprime 2 729 by decide).mul_left ((show Nat.Coprime 8 729 by decide).pow_left (r-1)))
    (cop9.pow_left (r+1))
  exact ⟨j,s,v,z,hj,rfl,vp,vo,hf,ht⟩

private theorem phase_two_cofinal (r L : ℕ) (hr : 1 ≤ r) :
    ∃ j s v z : ℕ, L ≤ j ∧ s=r+3 ∧ 0 < v ∧ Odd v ∧
      3192+5832*j=4*8^r*v ∧ 3*9^(r+1)*v=9+2*4^s*z := by
  let s := r+3
  have big : 256 ≤ 4^s := by
    have := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (show 4 ≤ s by dsimp [s];omega)
    simpa using this
  have cop9 : Nat.Coprime 9 (2*4^s) :=
    (show Nat.Coprime 9 2 by decide).mul_right ((show Nat.Coprime 9 4 by decide).pow_right s)
  have cop3 : Nat.Coprime 3 (2*4^s) :=
    (show Nat.Coprime 3 2 by decide).mul_right ((show Nat.Coprime 3 4 by decide).pow_right s)
  obtain ⟨j,v,z,hj,vp,vo,hf,ht⟩ := callers 4 (3*9^(r+1)) 9 r s L
    (by decide) hr ((show Odd (3:ℕ) by decide).mul ((show Odd (9:ℕ) by decide).pow))
    (by decide) (by omega)
    ((show Nat.Coprime 4 729 by decide).mul_left ((show Nat.Coprime 8 729 by decide).pow_left (r-1)))
    (cop3.mul_left (cop9.pow_left (r+1)))
  exact ⟨j,s,v,z,hj,rfl,vp,vo,hf,ht⟩

private theorem edge_of_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j N k : ℕ) (np : 0 < N)
    (clock : shortcutStep^[k] (4*(3191+5832*j)-1)=N)
    (bound : 4*N ≤ 13*(3191+5832*j)+17)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  let u := 10085+18432*j
  let t := 1891+3456*j
  let b := 3191+5832*j
  let M := max t N
  have bp : 0<b := by dsimp [b]; omega
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b bp (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by omega) (by dsimp [b,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e3
  simp only [← Nat.mul_assoc] at e3
  have middle := inv (8*b-1)
  rw [show shortcutStep (8*b-1)=12*b-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=24*b-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [b,t];omega] at upper
  have chain : P (4*b-1) ↔ P (81*t-5) :=
    eb.trans (middle.trans (e3.trans upper.symm))
  have margin : 8*(M+1)<9*u := by dsimp [M,t,u];omega
  have bank : PhysicalBinaryWindow.Window P 9 (8*(M+1)) :=
    fun q qp cost => earlier q qp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv M bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t];omega) (Nat.le_max_left _ _)).trans
      (paid N np (Nat.le_max_right _ _)).symm
  have final_label := TrivialCycleLadder.label_iterate inv k (4*b-1)
  change shortcutStep^[k] (4*b-1)=N at clock
  rw [clock] at final_label
  obtain ⟨lo,hi⟩ := physical_paths j
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (20170+36864*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(20170+36864*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u];omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=20170+36864*j by dsimp [u];omega]
  exact lower_label.trans (common.trans (final_label.symm.trans (chain.trans upper_label.symm)))


private theorem phase_one_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hr : 1 ≤ r) (hs : r ≤ s+1) (vp : 0 < v) (vo : Odd v)
    (factor : 3192+5832*j=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  have price := phase_one_price r s (3191+5832*j) v z hr hs (by omega) tail
  have path := phase_one_clock r s v z vp vo tail
  have norm : 4*(3191+5832*j)-1=8*8^r*v-5 := by
    rw [show 8*8^r*v=4*(2*8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+4+2*s) (by omega) path price earlier

private theorem phase_two_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hr : 1 ≤ r) (hs : r ≤ s) (vp : 0 < v) (vo : Odd v)
    (factor : 3192+5832*j=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  have price := phase_two_price r s (3191+5832*j) v z hr hs (by omega) tail
  have path := phase_two_clock r s v z vp vo tail
  have norm : 4*(3191+5832*j)-1=16*8^r*v-5 := by
    rw [show 16*8^r*v=4*(4*8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+5+2*s) (by omega) path price earlier

theorem window_of_contracting_phases
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨
        (∃ j : ℕ, u = 3173 + 4608 * j) ∨
        (∃ j : ℕ, u = 5477 + 9216 * j) ∨
        (∃ j : ℕ, u = 869 + 18432 * j) ∨
        (∃ j r : ℕ, u = 10085 + 18432 * j ∧ 1 ≤ r ∧
          ((r ≤ 4 ∧
            2 ^ (3 * r) ∣ 3192 + 5832 * j ∧
            ¬ 2 ^ (3 * r + 1) ∣ 3192 + 5832 * j) ∨
           (r ≤ 3 ∧
            2 ^ (3 * r + 1) ∣ 3192 + 5832 * j ∧
            ¬ 2 ^ (3 * r + 2) ∣ 3192 + 5832 * j))) ∨
        (∃ j r s v z : ℕ, u = 10085 + 18432 * j ∧
          1 ≤ r ∧ 0 < v ∧ Odd v ∧
          ((r + 3 ≤ s ∧
            3192 + 5832 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (r ≤ s + 1 ∧
            3192 + 5832 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (r ≤ s ∧
            3192 + 5832 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n;simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0ContractingTail.window_of_contracting_tail hp d cap
    (fun u => covered u ∨ ∃ j r s v z : ℕ, u=10085+18432*j ∧
      1 ≤ r ∧ 0 < v ∧ Odd v ∧
      ((r ≤ s+1 ∧ 3192+5832*j=2*8^r*v ∧ 9^(r+1)*v=7+2*4^s*z) ∨
       (r ≤ s ∧ 3192+5832*j=4*8^r*v ∧ 3*9^(r+1)*v=9+2*4^s*z)))
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,r,s,v,z,rfl,hr,vp,vo,branches⟩
    · exact recover u positive price old earlier
    · rcases branches with ⟨hs,factor,tail⟩ | ⟨hs,factor,tail⟩
      · exact phase_one_return inv j r s v z hr hs vp vo factor tail earlier
      · exact phase_two_return inv j r s v z hr hs vp vo factor tail earlier
  · intro a w odd unit crest price uncovered
    apply test a w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second | six | previous | dynamic
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (Or.inl second))
    · exact Or.inr (Or.inr (Or.inr (Or.inl six)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl previous))))
    · rcases dynamic with ⟨j,r,s,v,z,hu,hr,vp,vo,branches⟩
      rcases branches with ⟨hs,hf,ht⟩ | first | second
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,r,s,v,z,hu,hr,hs,vp,vo,hf,ht⟩))))
      · exact Or.inl (Or.inr ⟨j,r,s,v,z,hu,hr,vp,vo,Or.inl first⟩)
      · exact Or.inl (Or.inr ⟨j,r,s,v,z,hu,hr,vp,vo,Or.inr second⟩)

#print axioms window_of_contracting_phases
end CollatzConjecture.TriplingLow0ContractingPhases
