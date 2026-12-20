import Collatz.Community.Ledger.WalletAllParentBook
namespace CollatzConjecture.WalletParentLiteral
open WalletDenseTritUpper (C)
open WalletAllParentPreimage (Y Line Q contact)
local notation "T" => shortcutStep

def h (t:ℕ) := 22463718196391695666458969196159472569+3^61*2^31*t
def n (t:ℕ) := 104268903201615477571785673058+2^100*t
def O (t:ℕ) := 82+288*h t
theorem raw (t:ℕ) : T^[84] (9*C (n t)-1)=9*O t-1 :=by
  apply contact (a:=24) (m:=40) (by dsimp [O,h];omega)
  unfold Line Y Q O h n
  omega

theorem lower (t:ℕ) : T^[36] (O t)=T^[120] (C (n t)) :=by
  have own:O t=6469550840560808351940183128493928099954+2^36*(3^63*t):=by unfold O h;ring
  have cost:C (n t)=6456055656771425230007956624967592353842+2^120*(3^10*t):=by unfold C n;ring
  rw [own,cost,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  have so:shortcutOddCount 36 6469550840560808351940183128493928099954=6:=by decide +kernel
  have sc:shortcutOddCount 120 6456055656771425230007956624967592353842=59:=by decide +kernel
  have eo:T^[36] 6469550840560808351940183128493928099954=68631235084741336883808158755304:=by decide +kernel
  have ec:T^[120] 6456055656771425230007956624967592353842=68631235084741336883808158755304:=by decide +kernel
  rw [so,sc,eo,ec];ring

theorem paid_clock (t:ℕ) : C (n t)<O t ∧ T^[36] (O t)=T^[120] (C (n t)) ∧
    T^[36] (9*O t-1)=T^[120] (9*C (n t)-1) :=by
  refine ⟨by dsimp [O,h,C,n];omega,lower t,?_⟩
  rw [show 120=36+84 by decide,Function.iterate_add_apply _ 36 84,raw]

theorem phase {a m h n:ℕ} (line:Line a m (82+288*h) n) :
    2^m*(2^a*737+1)≡3^m*Q [MOD 81] :=by
  unfold Line Y at line
  rw [show 9*(82+288*h)-1=737+81*(32*h) by omega] at line
  have base : 2^m*(2^a*737+1)≡2^m*(2^a*(737+81*(32*h))+1) [MOD 81] :=by
    apply (Nat.modEq_iff_exists_eq_add ?_).mpr
    · exact ⟨2^m*2^a*(32*h),by ring⟩
    · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _)
  rw [line] at base
  apply base.trans
  apply (Nat.modEq_iff_exists_eq_add (Nat.le_add_right ..)).mpr _ |>.symm
  refine ⟨3^(m+21)*n,?_⟩
  rw [show m+25=4+(m+21) by omega,pow_add];ring

theorem asymptotic {a m:ℕ} (cofinal:∀ B,∃ h n,B<82+288*h ∧ Line a m (82+288*h) n ∧ C n<82+288*h) :
    2^(20+m+a)≤3^(13+m) :=by
  let u:=2^(20+m)
  let v:=2^a
  let L:=3^(m+15)
  let K:=u*v+11650842*3^m
  obtain ⟨h,n,large,line,small⟩:=cofinal K
  let O:=82+288*h
  have eq:L*C n+11650842*3^m=u*(v*(9*O-1)+1):=by
    have id:=congrArg ((2:ℕ)^20*·) line
    change 2^20*Y a m O=2^20*(3^m*Q+3^(m+25)*n) at id
    change _=2^(20+m)*(2^a*(9*O-1)+1)
    rw [pow_add (2:ℕ) 20 m,Nat.mul_assoc]
    change _=2^20*Y a m O
    rw [id];unfold L C Q;rw [pow_add,pow_add];ring
  have before:9*O-1+1=9*O:=by dsimp [O];omega
  have lhs:L*C n+11650842*3^m+u*v=(9*u*v)*O+u:=by
    rw [eq]
    calc
      _=u*v*((9*O-1)+1)+u:=by ring
      _=_:=by rw [before];ring
  by_contra! tooBig
  have nine:3^(m+15)=9*3^(13+m):=by rw [show m+15=2+(13+m) by omega,pow_add];ring
  have denom:L<9*u*v:=by
    dsimp [L,u,v];rw [nine,pow_add (2:ℕ) (20+m) a] at *
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left tooBig (by decide:0<9)
  have grow: L*O+O≤(9*u*v)*O:=by
    simpa only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right O (Nat.succ_le_of_lt denom)
  have lo:L*C n≤L*O:=Nat.mul_le_mul_left _ small.le
  change K<O at large
  have allSmall:L*C n+11650842*3^m+u*v < L*O+O:=by
    calc
      _=L*C n+K:=by dsimp [K];ring
      _<L*O+O:=Nat.add_lt_add_of_le_of_lt lo large
  exact (Nat.not_lt_of_le (grow.trans (Nat.le_add_right ((9*u*v)*O) u))) (lhs ▸ allSmall)

private theorem screen : ∀ a m:Fin 65, 20+m.val+a.val≤84 →
    2^m.val*(2^a.val*737+1)%81=3^m.val*Q%81 →
    2^(20+m.val+a.val)≤3^(13+m.val) → a.val=24 ∧ m.val=40 :=by
  decide +kernel
theorem first {a m:ℕ} (cap:20+m+a≤84)
    (cofinal:∀ B,∃ h n,B<82+288*h ∧ Line a m (82+288*h) n ∧ C n<82+288*h) :
    a=24 ∧ m=40 :=by
  obtain ⟨h,n,_,line,_⟩:=cofinal 0
  exact screen ⟨a,by omega⟩ ⟨m,by omega⟩ cap (phase line) (asymptotic cofinal)
#print axioms paid_clock
#print axioms first
end CollatzConjecture.WalletParentLiteral
