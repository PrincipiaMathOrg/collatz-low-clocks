import Collatz.Community.Ledger.WalletIndependentRectangle
namespace CollatzConjecture.WalletLinearPadding
open WalletClockPaddingCore (T)
open WalletClockPaddingTickets (Data)
open WalletScaledReceipts (Ticket)

theorem offset_bound (P C : ℕ) : 2^P*(3^P*C+4^P)<3^(C+2+2*P) :=by
  have six : 6^P≤9^P :=Nat.pow_le_pow_left (by decide) _
  have eight : 8^P≤9^P :=Nat.pow_le_pow_left (by decide) _
  have cc : C+1<3^(C+2) := (Nat.lt_two_pow_self (n:=C+1)).trans_le
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  calc 2^P*(3^P*C+4^P)=6^P*C+8^P :=by
         rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_pow]
       _ ≤ 9^P*(C+1) :=by rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add (Nat.mul_le_mul_right _ six) eight
       _ < 9^P*3^(C+2) :=Nat.mul_lt_mul_of_pos_left cc (by positivity)
       _ = _ :=by rw [pow_add (a:=3) (m:=C+2),pow_mul];ring

theorem geometric (b k : ℕ) (fit : 4*b≤k) : 2^b*3^k≤4^k :=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le fit
  have a : (2*3^4)^b≤(4^4)^b :=Nat.pow_le_pow_left (by decide) _
  rw [Nat.mul_pow] at a
  rw [pow_add,pow_add,pow_mul,pow_mul,←Nat.mul_assoc]
  exact Nat.mul_le_mul a (Nat.pow_le_pow_left (by decide) _)

theorem fast_head {b f n k i I K D : ℕ} (fp : 0<f) (shape : n=200+2*k)
    (ik : i≤I) (ikn : I≤n) (bound : K*2^I≤2^D) (fit : 4*(D+1)≤k) :
    K*3^k<T^[i] (b+f*2^n) :=by
  have strict : K*2^I<2^(D+1) :=by rw [pow_succ];have:=Nat.two_pow_pos D;omega
  have lt : K*2^I*3^k<4^k :=
    (Nat.mul_lt_mul_of_pos_right strict (by positivity)).trans_le (geometric (D+1) k fit)
  have power : 4^k≤2^n :=by
    rw [shape,show (4:ℕ)=2^2 by decide,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have cut : 2^I*(K*3^k)<2^I*2^(n-I) :=by
    rw [←pow_add,show I+(n-I)=n by omega]
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using lt.trans_le power
  have core : K*3^k<2^(n-I) :=Nat.lt_of_mul_lt_mul_left cut
  rw [WalletIndependentClocks.early _ _ _ _ (by omega)]
  have op : 0<shortcutSlope i b*f :=by rw [shortcutSlope_eq_three_pow];positivity
  exact core.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : n-I≤n-i)).trans
    ((Nat.le_mul_of_pos_right _ op).trans (Nat.le_add_left _ _)))

private theorem edge_factor (C P m : ℕ) :
    WalletIndependentBands.edge C P C m=2^P*WalletIndependentBands.edge C 0 C m :=by
  unfold WalletIndependentBands.edge;rw [pow_add];simp;ring

private theorem arithmetic (F C P k : ℕ) (hk : 4*(F+205+2*C)+C+200+20*P≤k) :
    let E:=C+2+2*P
    let I:=200+2*E
    I+C≤200+2*k ∧ I≤200+2*k ∧ C≤k ∧ 4*(P+F+I+1)≤k :=by dsimp;omega
theorem unique {r : Ticket} (pr : Data r) :
    ∃ C0,∀ P k,C0+20*P≤k → let n:=200+2*k
      ∀ i j,i ≤ n+P → j ≤ n+P →
      T^[i] (r.b0+9*2^n)=T^[j] ((9*r.b0-1)+81*2^n) → i=j :=by
  let d:=9*r.b0-1
  let C:=2^200*(r.b0+d+1)+2
  let F:=max (WalletIndependentBands.edge C 0 C pr.M) (WalletIndependentBands.edge C 0 C (pr.M+pr.δ))
  let C0:=4*(F+205+2*C)+C+200
  have low : T^[200] r.b0=1 ∨ T^[200] r.b0=2 :=pr.c200 ▸ pr.c0
  have high : T^[200] d=1 ∨ T^[200] d=2 :=pr.d200 ▸ pr.d0
  have cb : ∀ i,T^[i] r.b0 ≤ C :=WalletIndependentBands.bound_all low
    (by dsimp only [C];nlinarith [Nat.zero_le d]) (by dsimp only [C];omega)
  have cd : ∀ i,T^[i] d ≤ C :=WalletIndependentBands.bound_all high
    (by dsimp only [C];nlinarith [Nat.zero_le r.b0]) (by dsimp only [C];omega)
  refine ⟨C0,?_⟩
  intro P k hk n i j iu ju meet
  let E:=C+2+2*P
  let I:=200+2*E
  let K:=2^P*F
  let D:=P+F+I
  change T^[i] (r.b0+9*2^n)=T^[j] (d+81*2^n) at meet
  obtain ⟨kn,ineq,big,fit⟩:=arithmetic F C P k hk
  change I+C≤n at kn
  change I≤n at ineq
  change 4*(D+1)≤k at fit
  have coeff : K*2^I≤2^D :=by
    calc K*2^I ≤ (2^P*2^F)*2^I :=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
         _ = 2^D :=by rw [←pow_add,←pow_add]
  have early (ei : i+C ≤ n) (ej : j+C ≤ n) : i=j :=
    WalletIndependentBands.early_clock (by decide : Odd 9) (by decide : Odd 81)
      ((cb i).trans_lt Nat.lt_two_pow_self) ((cd j).trans_lt Nat.lt_two_pow_self) ei ej meet
  by_cases hi : I ≤ i
  · by_cases hj : I ≤ j
    · obtain ⟨lc⟩:=WalletIndependentClocks.code_of (by decide : Odd 9) cb low (offset_bound P C) ineq hi iu
      obtain ⟨rc⟩:=WalletIndependentClocks.code_of (by decide : Odd 81) cd high (offset_bound P C) ineq hj ju
      exact WalletIndependentClocks.recover iu ju lc rc meet
    by_cases ec : i+C ≤ n
    · exact early ec ((Nat.add_le_add_right (Nat.le_of_not_ge hj) C).trans kn)
    have tl : 200+2*(k-C) ≤ i :=by dsimp only [n] at ec;omega
    have mid:=WalletIndependentBands.tail cb pr.c0 pr.c200 pr.slope_c big tl iu
    have cap : T^[i] (r.b0+9*2^n) ≤ K*3^k :=
      mid.trans (Nat.mul_le_mul_right _ (by rw [edge_factor];exact Nat.mul_le_mul_left _ (Nat.le_max_left ..)))
    have win:=fast_head (b:=d) (by decide : 0<81) (show n=200+2*k from rfl)
      (Nat.le_of_not_ge hj) ineq coeff fit
    exact False.elim ((Nat.not_lt_of_ge (meet ▸ cap)) win)
  · by_cases ec : j+C ≤ n
    · exact early ((Nat.add_le_add_right (Nat.le_of_not_ge hi) C).trans kn) ec
    have tl : 200+2*(k-C) ≤ j :=by dsimp only [n] at ec;omega
    have mid:=WalletIndependentBands.tail cd pr.d0 pr.d200 pr.slope_d big tl ju
    have cap : T^[j] (d+81*2^n) ≤ K*3^k :=mid.trans (Nat.mul_le_mul_right _ (by rw [edge_factor];exact Nat.mul_le_mul_left _ (Nat.le_max_right ..)))
    have win:=fast_head (b:=r.b0) (by decide : 0<9) (show n=200+2*k from rfl)
      (Nat.le_of_not_ge hi) ineq coeff fit
    exact False.elim ((Nat.not_lt_of_ge (meet ▸ cap)) win)


#print axioms unique
end CollatzConjecture.WalletLinearPadding
