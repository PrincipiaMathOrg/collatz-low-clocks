import Collatz.Community.Ledger.WalletLinearPadding
namespace CollatzConjecture.WalletAllLayerClocks
open WalletClockPaddingCore (T)
open WalletClockPaddingTickets (Data)
open WalletScaledReceipts (Ticket A B)
open private data0 data1 data2 coarse from Collatz.Community.Ledger.WalletClockPaddingTickets
open private periodic powers from Collatz.Community.Ledger.WalletClockPaddingCore

private def aligned2 : Data WalletScaledReceipts.r2 :=
  {data2 with phase:=3,H:=15,phase_c:=by decide +kernel,phase_d:=by decide +kernel}
theorem aligned {r : Ticket} (mem : r∈WalletScaledReceipts.book) :
    ∃ pr : Data r,pr.M=98+pr.phase ∧ pr.H≤50 :=by
  simp [WalletScaledReceipts.book] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨data0,rfl,by decide⟩
  · exact ⟨data1,rfl,by decide⟩
  · exact ⟨aligned2,rfl,by decide⟩
private theorem modswap (j : ℕ) : T^[j] 1%2≠T^[j] 2%2 :=by
  induction j with
  | zero=>decide
  | succ j ih=>rw [Function.iterate_succ_apply,Function.iterate_succ_apply,show T 1=2 by decide,show T 2=1 by decide];exact Ne.symm ih

private theorem phase (k D r : ℕ) (addr : 2^D ∣ 98+k) : ∃w,3^((98+r)+k)=3^r+2^(D+1)*w :=by
  obtain ⟨v,p⟩:=periodic D
  obtain ⟨q,eq⟩:=addr
  obtain ⟨s,h⟩:=powers (2^(D+1)) v q
  refine ⟨3^r*s,?_⟩
  rw [show 98+r+k=r+(98+k) by omega,eq,pow_add,pow_mul,p,h];ring

def Rigidity (r : Ticket) (C : ℕ) := ∀ P k,C+20*P≤k → let n:=200+2*k
    ∀ i j,i≤n+P → j≤n+P → T^[i] (r.b0+9*2^n)=T^[j] ((9*r.b0-1)+81*2^n) → i=j
private theorem thresholds : ∃ C,∀ r∈WalletScaledReceipts.book,Rigidity r C :=by
  obtain ⟨c,hc⟩:=WalletLinearPadding.unique data0
  obtain ⟨d,hd⟩:=WalletLinearPadding.unique data1
  obtain ⟨e,he⟩:=WalletLinearPadding.unique aligned2
  refine ⟨c+d+e,?_⟩
  intro r mem P k big
  simp [WalletScaledReceipts.book] at mem
  rcases mem with rfl|rfl|rfl
  · exact hc P k (by omega)
  · exact hd P k (by omega)
  · exact he P k (by omega)

def NoContact (x limit : ℕ) := ∀ i j,i≤limit → j≤limit → T^[i] x≠T^[j] (9*x-1)
theorem layers : ∃ C,∀ L k,C+20*(L+210)≤k → 2^(L+260)∣98+k →
    ∀ r∈WalletScaledReceipts.book,∃ t,k≤t ∧ B r t=r.b0+9*2^(200+2*k) ∧
       NoContact (B r t) ((B r t).log2+L) ∧ NoContact (A r t) ((A r t).log2+L) :=by
  obtain ⟨C,rigid⟩:=thresholds
  refine ⟨C,?_⟩
  intro L k size congr r mem
  obtain ⟨pr,align,small⟩:=aligned mem
  let P:=L+210
  let D:=L+260
  let n:=200+2*k
  let t:=2^(n-pr.e)
  obtain ⟨w,p⟩:=phase k D pr.phase congr
  rw [←align] at p
  have base : T^[D] (pr.c+3^pr.phase)%2≠T^[D] (pr.d+3^(pr.phase+pr.δ))%2 :=by
    rw [show D=(D-pr.H)+pr.H by dsimp only [D];omega]
    simp only [Function.iterate_add_apply (m:=D-pr.H) (n:=pr.H),pr.phase_c,pr.phase_d]
    exact modswap _
  have lo:=WalletClockPaddingCore.anchor _ _ _ _ pr.c0 pr.c200 pr.slope_c k
  have hi:=WalletClockPaddingCore.anchor _ _ _ _ pr.d0 pr.d200 pr.slope_d k
  have sep : T^[D+n] (r.b0+9*2^n)≠T^[D+n] ((9*r.b0-1)+81*2^n) :=by
    dsimp only [n];simp only [Function.iterate_add_apply (m:=D) (n:=200+2*k),lo,hi]
    rw [show pr.M+pr.δ+k=pr.M+k+pr.δ by omega]
    exact WalletClockPaddingCore.separate _ _ _ _ _ _ _ p base
  have kt : k≤t :=(show k≤n-pr.e by have:=pr.es;dsimp only [n];omega).trans Nat.lt_two_pow_self.le
  obtain ⟨sb,lb,la⟩:=coarse r pr k
  change B r t=r.b0+9*2^n at sb
  change (B r t).log2<n+4 at lb
  change (A r t).log2<n+10 at la
  have upper : 9*B r t-1=(9*r.b0-1)+81*2^n :=by rw [sb];have:=pr.small.1;omega
  have square : NoContact (B r t) (n+P) :=by
    intro i j il jl eq
    rw [upper,sb] at eq
    have same:=rigid r mem P k size i j il jl eq
    subst j
    exact WalletClockPaddingCore.persist sep i (by dsimp only [D,P] at *;omega) eq
  refine ⟨t,kt,sb,?_,?_⟩
  · intro i j ii jj;exact square i j (by dsimp only [P];omega) (by dsimp only [P];omega)
  · intro i j ii jj eq
    have h:=congrArg (T^[pr.q+6]) eq
    change T^[pr.q+6] (T^[i] (A r t))=T^[pr.q+6] (T^[j] (9*A r t-1)) at h
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      show pr.q+6+i=(i+pr.q)+6 by omega,show pr.q+6+j=j+(pr.q+6) by omega,
      Function.iterate_add_apply (m:=i+pr.q) (n:=6),Function.iterate_add_apply (m:=j) (n:=pr.q+6),
      show T^[6] (A r t)=B r t from WalletUniformScale.lower _,←pr.contact,←Function.iterate_add_apply] at h
    exact square _ _ (by have:=pr.qs;dsimp only [P];omega) (by have:=pr.qs;dsimp only [P];omega) h

private theorem exponential (d : ℕ) (big : 8≤d) : (d+1)^2≤2^d :=by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le big
  induction u with
  | zero=>decide
  | succ u ih=>
    rw [show 8+(u+1)=(8+u)+1 by omega,pow_succ 2]
    nlinarith [ih (by omega),Nat.zero_le u]

def horizon (x : ℕ) :=x.log2+x.log2.log2-261

theorem loglog : ∃ D0,∀ d≥D0,∀ r∈WalletScaledReceipts.book,∃ t,d≤t ∧
    B r t=r.b0+9*2^(2^(d+1)+4) ∧
    NoContact (B r t) (horizon (B r t)) ∧ NoContact (A r t) (horizon (A r t)) :=by
  obtain ⟨C,main⟩:=layers
  refine ⟨C+300,?_⟩
  intro d big r mem
  let k:=2^d-98
  let L:=d-260
  have exp:=(exponential d (by omega))
  have far : d≤k :=by dsimp only [k];nlinarith [Nat.sub_add_cancel (show 98≤2^d by nlinarith)]
  have size : C+20*(L+210)≤k :=by
    dsimp only [L,k];have c : 260+(d-260)=d :=by omega
    have h : 98≤2^d :=by nlinarith
    have :=Nat.sub_add_cancel h
    nlinarith
  have addr : 2^(L+260)∣98+k :=by rw [show L+260=d by dsimp only [L];omega,show 98+k=2^d by dsimp only [k];omega]
  obtain ⟨t,kt,shape,nb,na⟩:=main L k size addr r mem
  have n : 200+2*k=2^(d+1)+4 :=by rw [pow_succ];dsimp only [k];omega
  rw [n] at shape
  obtain ⟨pr⟩:=WalletClockPaddingTickets.data mem
  have bsmall : r.b0<2^(2^(d+1)+4) :=pr.small.2.trans_le (Nat.pow_le_pow_right (by decide)
    (by have :=Nat.lt_two_pow_self (n:=d+1);omega))
  have bl : (B r t).log2<2^(d+1)+8 :=by
    apply (Nat.log2_lt (by rw [shape];positivity)).mpr
    rw [shape,show 2^(2^(d+1)+8)=16*2^(2^(d+1)+4) by rw [show 2^(d+1)+8=(2^(d+1)+4)+4 by omega,pow_add];ring]
    omega
  have al : (A r t).log2<2^(d+1)+14 :=by
    apply (Nat.log2_lt (by unfold A;rw [shape];positivity)).mpr
    unfold A;rw [shape,show 2^(2^(d+1)+14)=1024*2^(2^(d+1)+4) by rw [show 2^(d+1)+14=(2^(d+1)+4)+10 by omega,pow_add];ring]
    omega
  have logtop {x : ℕ} (xl : x<2^(d+1)+14) : x.log2≤d+1 :=by
    by_cases zero : x=0
    · simp [zero]
    have h : 14≤2^(d+1) :=(by decide : 14≤2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have b : x.log2<(d+1)+1 :=(Nat.log2_lt zero).mpr (by rw [pow_succ];omega)
    omega
  have hb : horizon (B r t)≤(B r t).log2+L :=by have:=logtop (by omega : (B r t).log2<2^(d+1)+14);dsimp only [horizon,L];omega
  have ha : horizon (A r t)≤(A r t).log2+L :=by have:=logtop al;dsimp only [horizon,L];omega
  exact ⟨t,far.trans kt,shape,fun i j ib jb=>nb i j (ib.trans hb) (jb.trans hb),
    fun i j ia ja=>na i j (ia.trans ha) (ja.trans ha)⟩

#print axioms layers
#print axioms loglog
end CollatzConjecture.WalletAllLayerClocks
