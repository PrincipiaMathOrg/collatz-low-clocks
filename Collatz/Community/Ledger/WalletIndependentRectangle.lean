import Collatz.Community.Ledger.WalletIndependentBands
namespace CollatzConjecture.WalletIndependentRectangle
set_option maxRecDepth 12000
set_option maxHeartbeats 700000
open WalletClockPaddingCore (T)
open WalletClockPaddingTickets (Data)
open WalletScaledReceipts (Ticket A B)
open private coarse from Collatz.Community.Ledger.WalletClockPaddingTickets

private theorem cuts (X I C k : ℕ) (hk : X+I+C+200≤k) :
    I+C≤200+2*k ∧ I≤200+2*k ∧ X≤k ∧ C≤k :=by omega
/-- On these unbounded lifts, any ordinary contact through the near-logarithmic square
has one clock on both limbs. This part requires no chosen ternary phase. -/
theorem unique {r : Ticket} (pr : Data r) (P : ℕ) :
    ∃ K0,∀ k≥K0,let n:=200+2*k
      ∀ i j,i ≤ n+P → j ≤ n+P →
      T^[i] (r.b0+9*2^n)=T^[j] ((9*r.b0-1)+81*2^n) → i=j :=by
  let d:=9*r.b0-1
  let C:=2^200*(r.b0+d+1)+2
  let I:=200+2*WalletIndependentClocks.Lim P C
  let K:=max (WalletIndependentBands.edge C P C pr.M) (WalletIndependentBands.edge C P C (pr.M+pr.δ))
  let K0:=3*(K*2^I)+I+C+200
  have low : T^[200] r.b0=1 ∨ T^[200] r.b0=2 :=pr.c200 ▸ pr.c0
  have high : T^[200] d=1 ∨ T^[200] d=2 :=pr.d200 ▸ pr.d0
  have cb : ∀ i,T^[i] r.b0 ≤ C :=WalletIndependentBands.bound_all low
    (by dsimp only [C];nlinarith [Nat.zero_le d]) (by dsimp only [C];omega)
  have cd : ∀ i,T^[i] d ≤ C :=WalletIndependentBands.bound_all high
    (by dsimp only [C];nlinarith [Nat.zero_le r.b0]) (by dsimp only [C];omega)
  refine ⟨K0,?_⟩
  intro k hk n i j iu ju meet
  change T^[i] (r.b0+9*2^n)=T^[j] (d+81*2^n) at meet
  obtain ⟨kn,ineq,enough,big⟩:=cuts (3*(K*2^I)) I C k hk
  have early (ei : i+C ≤ n) (ej : j+C ≤ n) : i=j :=
    WalletIndependentBands.early_clock (by decide : Odd 9) (by decide : Odd 81)
      ((cb i).trans_lt Nat.lt_two_pow_self) ((cd j).trans_lt Nat.lt_two_pow_self) ei ej meet
  by_cases hi : I ≤ i
  · by_cases hj : I ≤ j
    · obtain ⟨lc⟩:=WalletIndependentClocks.code (by decide : Odd 9) cb low ineq hi iu
      obtain ⟨rc⟩:=WalletIndependentClocks.code (by decide : Odd 81) cd high ineq hj ju
      exact WalletIndependentClocks.recover iu ju lc rc meet
    by_cases ec : i+C ≤ n
    · exact early ec ((Nat.add_le_add_right (Nat.le_of_not_ge hj) C).trans kn)
    have tl : 200+2*(k-C) ≤ i :=by dsimp only [n] at ec;omega
    have mid:=WalletIndependentBands.tail cb pr.c0 pr.c200 pr.slope_c big tl iu
    have cap : T^[i] (r.b0+9*2^n) ≤ K*3^k :=
      mid.trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
    have win:=WalletIndependentBands.head (b:=d) (by decide : 0<81) (show n=200+2*k from rfl)
      (Nat.le_of_not_ge hj) ineq enough
    exact False.elim ((Nat.not_lt_of_ge (meet ▸ cap)) win)
  · by_cases ec : j+C ≤ n
    · exact early ((Nat.add_le_add_right (Nat.le_of_not_ge hi) C).trans kn) ec
    have tl : 200+2*(k-C) ≤ j :=by dsimp only [n] at ec;omega
    have mid:=WalletIndependentBands.tail cd pr.d0 pr.d200 pr.slope_d big tl ju
    have cap : T^[j] (d+81*2^n) ≤ K*3^k :=mid.trans (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
    have win:=WalletIndependentBands.head (b:=r.b0) (by decide : 0<9) (show n=200+2*k from rfl)
      (Nat.le_of_not_ge hi) ineq enough
    exact False.elim ((Nat.not_lt_of_ge (meet ▸ cap)) win)

private theorem synchronous {r : Ticket} (pr : Data r) (P H : ℕ) :
    ∃ k,H ≤ k ∧ ∀ i ≤ 200+2*k+P,
      T^[i] (r.b0+9*2^(200+2*k))≠T^[i] ((9*r.b0-1)+81*2^(200+2*k)) :=by
  let D:=2*(P+1)+pr.H
  obtain ⟨k,hk,w,p⟩:=WalletClockPaddingCore.phase pr.M pr.phase D H
  let n:=200+2*k
  have lo:=WalletClockPaddingCore.anchor _ _ _ _ pr.c0 pr.c200 pr.slope_c k
  have hi:=WalletClockPaddingCore.anchor _ _ _ _ pr.d0 pr.d200 pr.slope_d k
  have base : T^[D] (pr.c+3^pr.phase)%2≠T^[D] (pr.d+3^(pr.phase+pr.δ))%2 :=by
    dsimp only [D]
    rw [Function.iterate_add_apply,Function.iterate_add_apply,pr.phase_c,pr.phase_d,
      WalletClockPaddingCore.cycle 1 (Or.inl rfl),WalletClockPaddingCore.cycle 2 (Or.inr rfl)]
    decide
  have sep : T^[D+n] (r.b0+9*2^n)≠T^[D+n] ((9*r.b0-1)+81*2^n) :=by
    dsimp only [n];simp only [Function.iterate_add_apply (m:=D) (n:=200+2*k),lo,hi]
    rw [show pr.M+pr.δ+k=pr.M+k+pr.δ by omega]
    exact WalletClockPaddingCore.separate _ _ _ _ _ _ _ p base
  exact ⟨k,hk,fun i ib=>WalletClockPaddingCore.persist sep i (by dsimp only [D,n];omega)⟩

theorem wall {r : Ticket} (mem : r∈WalletScaledReceipts.book) (L H : ℕ) :
    ∃ t,H ≤ t ∧
      (∀ i j,i ≤ (B r t).log2+L → j ≤ (B r t).log2+L →
        T^[i] (B r t)≠T^[j] (9*B r t-1)) ∧
      (∀ i j,i ≤ (A r t).log2+L → j ≤ (A r t).log2+L →
        T^[i] (A r t)≠T^[j] (9*A r t-1)) :=by
  obtain ⟨pr⟩:=WalletClockPaddingTickets.data mem
  let P:=L+210
  obtain ⟨K,rigid⟩:=unique pr P
  obtain ⟨k,hk,separate⟩:=synchronous pr P (max K H)
  let n:=200+2*k
  let t:=2^(n-pr.e)
  have kt : k ≤ t :=(show k ≤ n-pr.e by have:=pr.es;dsimp only [n];omega).trans Nat.lt_two_pow_self.le
  obtain ⟨sb,lb,la⟩:=coarse r pr k
  change B r t=r.b0+9*2^n at sb
  change (B r t).log2<n+4 at lb
  change (A r t).log2<n+10 at la
  have upper : 9*B r t-1=(9*r.b0-1)+81*2^n :=by rw [sb];have:=pr.small.1;omega
  have square : ∀ i j,i ≤ n+P → j ≤ n+P → T^[i] (B r t)≠T^[j] (9*B r t-1) :=by
    intro i j il jl e
    rw [upper,sb] at e
    have same:=rigid k ((Nat.le_max_left ..).trans hk) i j il jl e
    subst j
    exact separate i il e
  refine ⟨t,(Nat.le_max_right ..).trans (hk.trans kt),?_,?_⟩
  · intro i j ii jj;exact square i j (by dsimp only [P];omega) (by dsimp only [P];omega)
  · intro i j ii jj e
    have h:=congrArg (T^[pr.q+6]) e
    change T^[pr.q+6] (T^[i] (A r t))=T^[pr.q+6] (T^[j] (9*A r t-1)) at h
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      show pr.q+6+i=(i+pr.q)+6 by omega,show pr.q+6+j=j+(pr.q+6) by omega,
      Function.iterate_add_apply (m:=i+pr.q) (n:=6),Function.iterate_add_apply (m:=j) (n:=pr.q+6),
      show T^[6] (A r t)=B r t from WalletUniformScale.lower _,←pr.contact,
      ←Function.iterate_add_apply] at h
    exact square _ _ (by have:=pr.qs;dsimp only [P];omega) (by have:=pr.qs;dsimp only [P];omega) h
#print axioms unique
#print axioms wall
end CollatzConjecture.WalletIndependentRectangle
