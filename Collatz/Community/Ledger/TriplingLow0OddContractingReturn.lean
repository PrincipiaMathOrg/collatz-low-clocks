import Collatz.Community.Ledger.TriplingLow0PredecessorSixteen
import Collatz.Community.Ledger.TriplingLow0ContractingPhases

/-! Guarded unbounded returns on the disjoint odd-predecessor ray.
All new prices and the interval bank use the original caller. Cofinal callers
exist in each valuation phase at every depth at least three. Remaining
short-tail tests are retained; the whole complementary ray is not asserted. -/
namespace CollatzConjecture.TriplingLow0OddContractingReturn
open private extra_power phase_one_clock phase_two_clock from Collatz.Community.Ledger.TriplingLow0ContractingPhases
open private tail_run from Collatz.Community.Ledger.TriplingLow0ContractingTail

private theorem paired (A B k r0 a : ℕ)
    (base : 3^k*(A*9^(r0+1)) ≤ 4^k*(B*8^r0)) :
    3^(k+a)*(A*9^(r0+a+1)) ≤ 4^(k+a)*(B*8^(r0+a)) := by
  induction a with
  | zero => simpa using base
  | succ a ih =>
      rw [show k+(a+1)=(k+a)+1 by omega,
        show r0+(a+1)+1=(r0+a+1)+1 by omega,
        show r0+(a+1)=(r0+a)+1 by omega,
        pow_succ,pow_succ,pow_succ,pow_succ]
      calc
        _ = 27*(3^(k+a)*(A*9^(r0+a+1))) := by ring
        _ ≤ 27*(4^(k+a)*(B*8^(r0+a))) := Nat.mul_le_mul_left 27 ih
        _ ≤ 32*(4^(k+a)*(B*8^(r0+a))) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

private theorem powers (A B k r0 r s : ℕ) (hr : r0 ≤ r)
    (hs : k+(r-r0) ≤ s)
    (base : 3^k*(A*9^(r0+1)) ≤ 4^k*(B*8^r0)) :
    3^s*(A*9^(r+1)) ≤ 4^s*(B*8^r) := by
  have h := paired A B k r0 (r-r0) base
  rw [show r0+(r-r0)=r by omega] at h
  exact extra_power _ _ _ _ h hs

private theorem price_zero (r s c v z : ℕ) (hr : 1 ≤ r) (hs : r+6 ≤ s)
    (factor : c+1=8^r*v) (tail : 9^(r+1)*v=11+4^s*z) :
    4*(1+3^s*z) ≤ 7*c+11 := by
  have pow := powers 4 7 7 1 r s hr (by omega) (by decide)
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 4*3^s*(11+4^s*z) ≤ 7*4^s*(c+1) := by
    calc
      _ = (3^s*(4*9^(r+1)))*v := by rw [←tail];ring
      _ ≤ (4^s*(7*8^r))*v := scaled
      _ = _ := by rw [factor];ring
  have folded : 4^s*(4*(1+3^s*z)) ≤ 4^s*(7*c+11) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0<4^s := by positivity
  nlinarith only [folded,pos]

private theorem price_one (r s c v z : ℕ) (hs : r+1 ≤ s)
    (factor : c+1=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z) :
    4*(1+3^s*z) ≤ 7*c+11 := by
  have pow := powers 1 7 1 0 r s (by omega) (by omega) (by decide)
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(7+2*4^s*z) ≤ 7*4^s*(c+1) := by
    calc
      _ = 2*((3^s*(1*9^(r+1)))*v) := by rw [←tail];ring
      _ ≤ 2*((4^s*(7*8^r))*v) := Nat.mul_le_mul_left 2 scaled
      _ = _ := by rw [factor];ring
  have folded : 4^s*(4*(1+3^s*z)) ≤ 4^s*(7*c+11) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0<4^s := by positivity
  nlinarith only [folded,pos]

private theorem price_two (r s c v z : ℕ) (hs : r+3 ≤ s)
    (factor : c+1=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z) :
    4*(1+3^s*z) ≤ 7*c+11 := by
  have pow := powers 3 14 3 0 r s (by omega) (by omega) (by decide)
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(9+2*4^s*z) ≤ 7*4^s*(c+1) := by
    calc
      _ = 2*((3^s*(3*9^(r+1)))*v) := by rw [←tail];ring
      _ ≤ 2*((4^s*(14*8^r))*v) := Nat.mul_le_mul_left 2 scaled
      _ = _ := by rw [factor];ring
  have folded : 4^s*(4*(1+3^s*z)) ≤ 4^s*(7*c+11) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0<4^s := by positivity
  nlinarith only [folded,pos]

private theorem original_budget (j N : ℕ) (hn : 4*N ≤ 7*(1279+1458*j)+11) :
    8*(max (379+432*j) N+1) < 9*(2021+2304*j) := by omega

private theorem callers (a C K s L : ℕ)
    (ap : 0 < a) (co : Odd C) (ko : Odd K)
    (small : K < 2*4^s)
    (ac : Nat.Coprime a 729)
    (cc : Nat.Coprime C (2*4^s)) :
    ∃ j v z : ℕ, L ≤ j ∧ 0 < v ∧ Odd v ∧
      1280+93312*j=128*a*v ∧ C*v=K+2*4^s*z := by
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
      ((show Nat.Coprime 729 4 by decide).pow_right s)) (10*i) (K*k)
  let v := crt.val+729*M*(L+11)
  have va : Nat.ModEq 729 v (10*i) := by
    change v%729=(10*i)%729
    dsimp [v,M]
    simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using crt.property.1
  have vb : Nat.ModEq M v (K*k) := by
    change v%M=(K*k)%M
    dsimp [v]
    simpa [Nat.ModEq,Nat.add_mod,Nat.mul_mod] using crt.property.2
  have ia : Nat.ModEq 729 (a*i) 1 := by simpa [Nat.ModEq] using hi
  have ib : Nat.ModEq M (C*k) 1 := by
    simpa [Nat.ModEq,Nat.mod_eq_of_lt mp] using hk
  have remainder_a : (a*v)%729=10 := by
    have mul := va.mul_left a
    have target : Nat.ModEq 729 (a*(10*i)) 10 := by
      rw [show a*(10*i)=10*(a*i) by ring]
      simpa using ia.mul_left 10
    exact mul.trans target
  have b : (C*v)%M=K := by
    have mul := vb.mul_left C
    have target : Nat.ModEq M (C*(K*k)) K := by
      rw [show C*(K*k)=K*(C*k) by ring]
      simpa using ib.mul_left K
    have h := mul.trans target
    change _=K%M at h
    simpa [Nat.mod_eq_of_lt small] using h
  have vlarge : 729*(L+11) ≤ v := by
    calc
      _ ≤ 729*M*(L+11) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 729 (by omega : 1 ≤ M))
      _ ≤ v := by dsimp [v];omega
  have vp : 0 < v := by omega
  have hlarge : v ≤ a*v := by
    have one : 1 ≤ a := by omega
    simpa using Nat.mul_le_mul_right v one
  let j := (a*v)/729
  let z := (C*v)/M
  have hshape : a*v=10+729*j := by dsimp [j];omega
  have factor : 1280+93312*j=128*a*v := by
    calc
      _ = 128*(10+729*j) := by ring
      _ = 128*(a*v) := by rw [hshape]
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


private theorem cofinal_self_callers (e p K r L : ℕ) (hr : 3 ≤ r) (ko : Odd K)
    (ksmall : K < 2*4^(r+6)) :
    ∃ j v z : ℕ, L ≤ j ∧ j%64=0 ∧ 0<v ∧ Odd v ∧
      1280+1458*j=2^e*8^r*v ∧
      (3^p*9^(r+1))*v=K+2*4^(r+6)*z := by
  let a := 4*2^e*8^(r-3)
  let C := 3^p*9^(r+1)
  have co : Odd C := (show Odd (3:ℕ) by decide).pow.mul ((show Odd (9:ℕ) by decide).pow)
  have ac : Nat.Coprime a 729 :=
    ((show Nat.Coprime 4 729 by decide).mul_left
      ((show Nat.Coprime 2 729 by decide).pow_left e)).mul_left
      ((show Nat.Coprime 8 729 by decide).pow_left (r-3))
  have three : Nat.Coprime 3 (2*4^(r+6)) :=
    (show Nat.Coprime 3 2 by decide).mul_right ((show Nat.Coprime 3 4 by decide).pow_right (r+6))
  have nine : Nat.Coprime 9 (2*4^(r+6)) :=
    (show Nat.Coprime 9 2 by decide).mul_right ((show Nat.Coprime 9 4 by decide).pow_right (r+6))
  have cc : Nat.Coprime C (2*4^(r+6)) := (three.pow_left p).mul_left (nine.pow_left (r+1))
  obtain ⟨h,v,z,hl,vp,vo,hf,ht⟩ := callers a C K (r+6) L (by dsimp [a];positivity) co ko ksmall ac cc
  refine ⟨64*h,v,z,by omega,by omega,vp,vo,?_,ht⟩
  have powers : 8^r=512*8^(r-3) := by
    rw [show r=3+(r-3) by omega,pow_add]
    norm_num
  rw [powers]
  dsimp [a] at hf
  nlinarith only [hf]

open private phase_one_clock phase_two_clock from Collatz.Community.Ledger.TriplingLow0ContractingPhases

private theorem physical_paths (j : ℕ) :
    shortcutStep^[5] (4042+4608*j)=379+432*j ∧
      shortcutStep^[5] (9*(4042+4608*j)-1)=81*(379+432*j)-5 := by
  have lo := shortcutIterate_add_pow 5 10 (126+144*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (1136+1296*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  constructor
  · rw [show 4042+4608*j=10+2^5*(126+144*j) by omega,lo]
    omega
  · rw [show 9*(4042+4608*j)-1=25+2^5*(1136+1296*j) by omega,hi]
    omega

private theorem edge_of_terminal {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j N k : ℕ) (np : 0 < N)
    (clock : shortcutStep^[k] (4*(1279+1458*j)-1)=N)
    (bound : 4*N ≤ 7*(1279+1458*j)+11)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  let u := 2021+2304*j
  let t := 379+432*j
  let c := 1279+1458*j
  let M := max t N
  have cp : 0<c := by dsimp [c]; omega
  change SparseBinaryDiagonal.Earlier P u at earlier
  have ec := earlier c cp (by dsimp [c,u]; omega)
  unfold PhysicalBinaryWindow.Edge at ec
  have middle := inv (8*c-1)
  rw [show shortcutStep (8*c-1)=12*c-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=12*c-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [c,t];omega] at upper
  have chain : P (4*c-1) ↔ P (81*t-5) :=
    ec.trans (middle.trans upper.symm)
  have margin : 8*(M+1)<9*u := original_budget j N bound
  have bank : PhysicalBinaryWindow.Window P 9 (8*(M+1)) :=
    fun q qp cost => earlier q qp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv M bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t];omega) (Nat.le_max_left _ _)).trans
      (paid N np (Nat.le_max_right _ _)).symm
  have final_label := TrivialCycleLadder.label_iterate inv k (4*c-1)
  change shortcutStep^[k] (4*c-1)=N at clock
  rw [clock] at final_label
  obtain ⟨lo,hi⟩ := physical_paths j
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (4042+4608*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(4042+4608*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u];omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=4042+4608*j by dsimp [u];omega]
  exact lower_label.trans (common.trans (final_label.symm.trans (chain.trans upper_label.symm)))

private theorem phase_zero_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hr : 1 ≤ r) (hs : r+6 ≤ s) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=8^r*v) (tail : 9^(r+1)*v=11+4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_zero r s (1279+1458*j) v z hr hs (by omega) tail
  have path := tail_run r s v z hr vp vo tail
  have norm : 4*(1279+1458*j)-1=4*8^r*v-5 := by
    rw [show 4*8^r*v=4*(8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+2+2*s) (by omega) path price earlier

private theorem phase_one_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hs : r+1 ≤ s) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_one r s (1279+1458*j) v z hs (by omega) tail
  have path := phase_one_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=8*8^r*v-5 := by
    rw [show 8*8^r*v=4*(2*8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+4+2*s) (by omega) path price earlier

private theorem phase_two_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hs : r+3 ≤ s) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_two r s (1279+1458*j) v z hs (by omega) tail
  have path := phase_two_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=16*8^r*v-5 := by
    rw [show 16*8^r*v=4*(4*8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+5+2*s) (by omega) path price earlier

theorem window_of_odd_contracting_returns
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ (∃ j : ℕ, u = 869 + 2304 * j) ∨
        (∃ j r s v z : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          ((1 ≤ r ∧ r + 6 ≤ s ∧
            1280 + 1458 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (r + 1 ≤ s ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (r + 3 ≤ s ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n;simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorSixteen.window_of_predecessor_sixteen hp d cap
    (fun u => covered u ∨ ∃ j r s v z : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
      ((1 ≤ r ∧ r + 6 ≤ s ∧ 1280 + 1458 * j = 8 ^ r * v ∧
          9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
       (r + 1 ≤ s ∧ 1280 + 1458 * j = 2 * 8 ^ r * v ∧
          9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
       (r + 3 ≤ s ∧ 1280 + 1458 * j = 4 * 8 ^ r * v ∧
          3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z)))
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,r,s,v,z,rfl,vp,vo,phase⟩
    · exact recover u positive price old earlier
    · rcases phase with zero | one | two
      · exact phase_zero_return inv j r s v z zero.1 zero.2.1 vp vo zero.2.2.1 zero.2.2.2 earlier
      · exact phase_one_return inv j r s v z one.1 vp vo one.2.1 one.2.2 earlier
      · exact phase_two_return inv j r s v z two.1 vp vo two.2.1 two.2.2 earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | sixteen | extra
    · exact Or.inl (Or.inl old)
    · exact Or.inr sixteen
    · exact Or.inl (Or.inr extra)

#print axioms window_of_odd_contracting_returns
end CollatzConjecture.TriplingLow0OddContractingReturn
