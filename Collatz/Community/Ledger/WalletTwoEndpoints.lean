import Collatz.Community.Ledger.WalletTernaryLadder
import Collatz.Community.Ledger.WalletBinaryScalar
namespace CollatzConjecture.WalletDifferentSeeds
open WalletLadderWords (C up)
noncomputable section
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
def B:ℕ:=11890
def D:ℕ:=C 186
theorem initial :
    T^[38] B=1 ∧ T^[38] (up B)=2 ∧ O 38 B=15 ∧ O 38 (up B)=14 ∧
    T^[201] D=1 ∧ T^[201] (up D)=2 ∧ O 201 D=99 ∧ O 201 (up D)=98:=by decide +kernel
theorem two (z:ℕ) (f:z=1 ∨ z=2) :
    T^[2] z=z ∧ O 2 z=1:=by rcases f with rfl|rfl <;> decide
theorem laps (u z:ℕ) (f:z=1 ∨ z=2):(T^[2*u] z)=z ∧ O (2*u) z=u:=by
  induction u with
  | zero=>simp [shortcutOddCount]
  | succ u ih=>
    rw [Nat.mul_succ,Function.iterate_add_apply,shortcutOddCount_add]
    rw [(two z f).1,ih.1,ih.2,(two z f).2];simp
theorem extend {j b z:ℕ} (meet:T^[j] b=z) (f:z=1 ∨ z=2) (u:ℕ):
    T^[j+2*u] b=z ∧ O (j+2*u) b=O j b+u:=by
  rw [Nat.add_comm j,Function.iterate_add_apply,meet,(laps u z f).1]
  have eq:=shortcutOddCount_add j (2*u) b
  rw [Nat.add_comm (2*u) j,eq,meet,(laps u z f).2];simp
theorem lift {j b z o:ℕ} (hit:T^[j] b=z) (od:O j b=o) (v:ℕ):
    T^[j] (b+2^j*v)=z+3^o*v:=by rw [shortcutIterate_add_pow,hit,shortcutSlope_eq_three_pow,od]
theorem up_add (b a:ℕ) (pos:0<b):up (b+a)=up b+9*a:=by unfold up;rw [Nat.mul_add];omega
#print axioms initial
#print axioms extend
end
end CollatzConjecture.WalletDifferentSeeds
namespace CollatzConjecture.WalletDifferentReceipts
open WalletDifferentSeeds (B D)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
noncomputable section
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
def W (G:ℕ):ℕ:=1225+4*G
def clock (G:ℕ):ℕ:=2438+8*G
def hand (a:ℕ):ℕ:=201+8*a
def baseStep (G:ℕ):ℕ:=2^(clock G)*3^10
def cashStep (a g:ℕ):ℕ:=2^(hand a)*3^(1126+4*g)
def owner (G u:ℕ):ℕ:=B+baseStep G*u
def donor (a g u:ℕ):ℕ:=D+cashStep a g*u
def index (G u:ℕ):ℕ:=41+2^(2433+8*G)*3^8*u
def place (a g u:ℕ):ℕ:=186+2^(181+8*a)*3^(1116+4*g)*u
def p (G u:ℕ):ℕ:=1+3^(W G)*u
def q (G u:ℕ):ℕ:=2+3^(W G+1)*u
theorem row (G u:ℕ):owner G u=82+288*index G u:=by
  unfold owner B baseStep clock index
  rw [show 2438+8*G=5+(2433+8*G) by omega,pow_add];ring
theorem stock (a g u:ℕ): donor a g u=C (place a g u):=by
  unfold donor D cashStep hand place C
  rw [show 201+8*a=20+(181+8*a) by omega,show 1126+4*g=10+(1116+4*g) by omega,pow_add,pow_add];ring
private theorem capture (b j o k w t:ℕ) (bp:0<b) (lo:T^[j] b=1) (hi:T^[j] (up b)=2)
    (lc:shortcutOddCount j b=o+1) (hc:shortcutOddCount j (up b)=o) (shape:w=o+1+k):
    T^[j] (b+(2^j*3^k)*t)=1+3^w*t ∧ T^[j] (up (b+(2^j*3^k)*t))=2+3^(w+1)*t:=by
  rw [WalletDifferentSeeds.up_add b _ bp,Nat.mul_assoc,
      show 9*(2^j*(3^k*t))=2^j*(9*(3^k*t)) by ring,
      WalletDifferentSeeds.lift lo lc,WalletDifferentSeeds.lift hi hc]
  subst w
  constructor
  · rw [pow_add (3:ℕ) (o+1) k];ring
  · rw [show o+1+k+1=o+2+k by omega,pow_add (3:ℕ) (o+2) k,pow_add (3:ℕ) o 2];ring
theorem caller (G u:ℕ):T^[clock G] (owner G u)=p G u ∧ T^[clock G] (up (owner G u))=q G u:=by
  obtain ⟨lo,hi,lc,hc,_⟩:=WalletDifferentSeeds.initial
  let h:=1200+4*G
  obtain ⟨a,b⟩:=WalletDifferentSeeds.extend lo (Or.inl rfl) h
  obtain ⟨c,d⟩:=WalletDifferentSeeds.extend hi (Or.inr rfl) h
  have w:38+2*h=clock G:=by dsimp [h,clock];omega
  rw [w,lc] at b;rw [w,hc] at d;rw [w] at a c
  exact capture B (clock G) (14+h) 10 (W G) u (by decide) a c (by omega) d (by dsimp [W,h];omega)
theorem guest (a g u:ℕ):T^[hand a] (donor a g u)=p (a+g) u ∧ T^[hand a] (up (donor a g u))=q (a+g) u:=by
  obtain ⟨_,_,_,_,lo,hi,lc,hc⟩:=WalletDifferentSeeds.initial
  obtain ⟨b,v⟩:=WalletDifferentSeeds.extend lo (Or.inl rfl) (4*a)
  obtain ⟨c,d⟩:=WalletDifferentSeeds.extend hi (Or.inr rfl) (4*a)
  have w:201+2*(4*a)=hand a:=by unfold hand;omega
  rw [w,lc] at v;rw [w,hc] at d;rw [w] at b c
  exact capture D (hand a) (98+4*a) (1126+4*g) (W (a+g)) u (by decide) b c (by omega) d (by unfold W;omega)
#print axioms caller
#print axioms guest
end
end CollatzConjecture.WalletDifferentReceipts
namespace CollatzConjecture.WalletDifferentPrice
open WalletDifferentSeeds (B D)
open WalletDifferentReceipts (donor owner cashStep baseStep hand clock)
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
theorem step (a g:ℕ):2^330*3^g*cashStep a g<baseStep (a+g):=by
  have num:(2:ℕ)^531*3^1126<2^2438*3^10:=by decide +kernel
  have turn:(3^5:ℕ)^g≤(2^8)^g:=Nat.pow_le_pow_left (by decide) _
  have positive:0<(2:ℕ)^(8*a)*(3^5)^g:=by positivity
  calc
    _=(2^531*3^1126)*(2^(8*a)*(3^5)^g):=by
      unfold cashStep hand
      rw [pow_add (2:ℕ) 201,pow_add (3:ℕ) 1126,pow_mul (3:ℕ) 4 g,
        show (3^5:ℕ)=3*3^4 by decide,mul_pow,show (2^531:ℕ)=2^330*2^201 by decide +kernel];ring
    _<(2^2438*3^10)*(2^(8*a)*(3^5)^g):=Nat.mul_lt_mul_of_pos_right num positive
    _≤(2^2438*3^10)*(2^(8*a)*(2^8)^g):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ turn)
    _=_:=by unfold baseStep clock;rw [Nat.mul_add,pow_add (2:ℕ) 2438,pow_add (2:ℕ) (8*a),pow_mul (2:ℕ) 8 g];ring
theorem base_le (a g:ℕ):D≤cashStep a g:=by
  have bound:D≤2^201:=by decide +kernel
  exact bound.trans ((Nat.pow_le_pow_right (by decide) (show 201≤hand a by unfold hand;omega)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
theorem cost {fee:ℕ→ℕ} (don:∀n,fee (WalletLadderWords.C n)≤2^329*WalletLadderWords.C n) (floor:∀n,n≤fee n)
    (a g t:ℕ) (tp:0<t):3^g*fee (donor a g t)<fee (owner (a+g) t):=by
  have co:=don (WalletDifferentReceipts.place a g t)
  rw [←WalletDifferentReceipts.stock] at co
  have twice:donor a g t≤2*(cashStep a g*t):=by
    have cmp:=(base_le a g).trans (Nat.le_mul_of_pos_right _ tp)
    unfold donor;omega
  calc
    _≤3^g*(2^329*(2*(cashStep a g*t))):=Nat.mul_le_mul_left _ (co.trans (Nat.mul_le_mul_left _ twice))
    _=(2^330*3^g*cashStep a g)*t:=by rw [show (2^330:ℕ)=2^329*2 by decide +kernel];ring
    _<baseStep (a+g)*t:=Nat.mul_lt_mul_of_pos_right (step a g) tp
    _≤fee (owner (a+g) t):=(Nat.le_add_left _ _).trans (floor _)
theorem consecutive (a g:ℕ):81*cashStep (a+1) g=256*cashStep a (g+1):=by
  unfold cashStep hand
  rw [show 201+8*(a+1)=201+8*a+8 by omega,show 1126+4*(g+1)=1126+4*g+4 by omega,pow_add (2:ℕ) _ 8,pow_add (3:ℕ) _ 4];ring
theorem rising (a g t:ℕ) (tp:0<t):donor a (g+1) t<donor (a+1) g t:=by
  have pos:0<cashStep a (g+1):=by unfold cashStep;positivity
  have eq:=consecutive a g
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega:cashStep a (g+1)<cashStep (a+1) g) tp) _
#print axioms cost
#print axioms rising
end CollatzConjecture.WalletDifferentPrice
namespace CollatzConjecture.WalletDifferentSeparation
open WalletDifferentReceipts (W p q clock owner)
open WalletLadderWords (up)
local notation "T" => shortcutStep
noncomputable section
set_option exponentiation.threshold 4096
theorem pairs (G m v:ℕ):
    let z:=3^m*(3^(W G)*v)
    T^[2*m] (p G (2^(2*m)*v))=1+z ∧ T^[2*m] (q G (2^(2*m)*v))=2+3*z:=by
  obtain ⟨p₁,o₁⟩:=WalletDifferentSeeds.laps m 1 (Or.inl rfl)
  obtain ⟨p₂,o₂⟩:=WalletDifferentSeeds.laps m 2 (Or.inr rfl)
  unfold p q
  rw [show 3^(W G)*(2^(2*m)*v)=2^(2*m)*(3^(W G)*v) by ring,
      show 3^(W G+1)*(2^(2*m)*v)=2^(2*m)*(3^(W G+1)*v) by ring,
      WalletDifferentSeeds.lift p₁ o₁,WalletDifferentSeeds.lift p₂ o₂,pow_succ]
  constructor <;> ring
theorem odds (G m v:ℕ):
    let z:=3^(m+1)*(3^(W G)*v)
    T^[2*m+1] (p G (2^(2*m+1)*v))=2+z ∧ T^[2*m+1] (q G (2^(2*m+1)*v))=1+z:=by
  obtain ⟨a,b⟩:=WalletDifferentSeeds.laps m 1 (Or.inl rfl)
  obtain ⟨c,d⟩:=WalletDifferentSeeds.laps m 2 (Or.inr rfl)
  have o₁:shortcutOddCount (2*m+1) 1=m+1:=by rw [shortcutOddCount_add,a,b];rfl
  have o₂:shortcutOddCount (2*m+1) 2=m:=by rw [shortcutOddCount_add,c,d];rfl
  have p₁:T^[2*m+1] 1=2:=by rw [Nat.add_comm,Function.iterate_add_apply,a];rfl
  have p₂:T^[2*m+1] 2=1:=by rw [Nat.add_comm,Function.iterate_add_apply,c];rfl
  unfold p q
  rw [show 3^(W G)*(2^(2*m+1)*v)=2^(2*m+1)*(3^(W G)*v) by ring,
      show 3^(W G+1)*(2^(2*m+1)*v)=2^(2*m+1)*(3^(W G+1)*v) by ring,
      WalletDifferentSeeds.lift p₁ o₁,WalletDifferentSeeds.lift p₂ o₂,pow_succ (3:ℕ) (W G),pow_succ (3:ℕ) m]
  constructor <;> ring
theorem apart (G d v:ℕ):T^[d] (p G (2^d*v))≠T^[d] (q G (2^d*v)):=by
  let m:=d/2
  have split:=Nat.mod_add_div d 2
  have rem:=Nat.mod_lt d (by decide:0<2)
  rcases (show d=2*m ∨ d=2*m+1 by dsimp [m];omega) with eq|eq
  · rw [eq,(pairs G m v).1,(pairs G m v).2];omega
  · rw [eq,(odds G m v).1,(odds G m v).2];omega
theorem strict (G d v j:ℕ) (within:j≤clock G+d):
    T^[j] (owner G (2^d*v))≠T^[j] (up (owner G (2^d*v))):=by
  obtain ⟨a,b⟩:=WalletDifferentReceipts.caller G (2^d*v)
  intro h
  have f:=congrArg (T^[clock G+d-j]) h
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.sub_add_cancel within,Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,a,b] at f
  exact apart G d v f
open WalletPairedWords (Arm val)
open PairedWalk (Holds fraction live avg)
def l (G:ℕ):Arm:=⟨1,3^(W G),(by decide:Odd (3:ℕ)).pow⟩
def r (G:ℕ):Arm:=⟨2,3^(W G+1),(by decide:Odd (3:ℕ)).pow⟩
theorem invariant (G:ℕ):Holds (1,-1) (l G) (r G):=by
  intro u;dsimp only [l,r,val];push_cast;rw [pow_succ (3:ℤ) (W G)];ring
theorem universal (G d:ℕ):1-fraction (l G) (r G) d=avg d live (1,-1):=by
  rw [PairedWalk.fraction,PairedWalk.exact_count (invariant G),mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity),sub_sub_cancel]
theorem law : WalletFairTail.Law (fraction (l 0) (r 0)):=by
  apply WalletFairTail.holds (invariant 0)
  intro h;have eq:=h 0
  change 1+3^(W 0)*0=2+3^(W 0+1)*0 at eq;omega
#print axioms strict
#print axioms universal
#print axioms law
end
end CollatzConjecture.WalletDifferentSeparation
namespace CollatzConjecture.WalletDifferentPermanent
open WalletDifferentReceipts (owner clock p q)
open WalletLadderWords (up)
local notation "T" => shortcutStep
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 3000000
def step (x:ℕ):ℕ:=if x%2=0 then x/2 else (3*x+1)/2
def run:ℕ→ℕ→ℕ
  | 0,n=>n
  | k+1,n=>run k (step n)
theorem eqT (k x:ℕ):run k x=T^[k] x:=by
  induction k generalizing x with
  | zero=>rfl
  | succ k ih=>rw [run,ih,Function.iterate_succ_apply];congr 1;simp only [step,shortcutStep,Nat.even_iff]
theorem cycle (j:ℕ):T^[j] 1≠T^[j] 2:=by
  induction j with
  | zero=>decide
  | succ j ih=>simpa only [Function.iterate_succ_apply,show T 1=2 by decide,show T 2=1 by decide] using Ne.symm ih
theorem forever {G u H:ℕ} (verified:(run H (p G u)=1 ∧ run H (q G u)=2) ∨ (run H (p G u)=2 ∧ run H (q G u)=1)) (j:ℕ):
    T^[j] (owner G u)≠T^[j] (up (owner G u)):=by
  obtain ⟨a,b⟩:=WalletDifferentReceipts.caller G u
  simp only [eqT] at verified
  intro h
  have meet:=congrArg (T^[clock G+H]) h
  simp only [←Function.iterate_add_apply] at meet
  rw [show clock G+H+j=j+(H+clock G) by omega] at meet
  simp only [Function.iterate_add_apply,a,b] at meet
  rcases verified with ⟨v,w⟩|⟨v,w⟩ <;>rw [v,w] at meet
  · exact cycle j meet
  · exact cycle j meet.symm
theorem seed0 : run 9538 (p 0 59)=2 ∧ run 9538 (q 0 59)=1:=by decide +kernel
theorem seed8 : run 9888 (p 8 5)=2 ∧ run 9888 (q 8 5)=1:=by decide +kernel
theorem seed64 : run 11362 (p 64 15)=1 ∧ run 11362 (q 64 15)=2:=by decide +kernel
theorem seed256 : run 17463 (p 256 7)=1 ∧ run 17463 (q 256 7)=2:=by decide +kernel
#print axioms seed0
#print axioms seed256
#print axioms forever
end CollatzConjecture.WalletDifferentPermanent
namespace CollatzConjecture.WalletDifferentScalar
open WalletDifferentReceipts (owner clock p q W)
open WalletDifferentSeparation (l r)
open WalletLadderWords (up)
open PairedWalk (Win)
local notation "T" => shortcutStep
theorem exact_word {G d u:ℕ} (large:2^d≤u) :
    T^[clock G+d] (owner G u)=T^[clock G+d] (up (owner G u)) ↔ Win (l G) (r G) d (u%2^d):=by
  obtain ⟨a,b⟩:=WalletDifferentReceipts.caller G u
  rw [Nat.add_comm,Function.iterate_add_apply (m:=d) (n:=clock G),Function.iterate_add_apply (m:=d) (n:=clock G),a,b]
  constructor
  · intro eq
    apply WalletBinaryScalar.binary_word (WalletDifferentSeparation.invariant G) _ eq
    change 3^1*2^d+18*Int.natAbs (-1:ℤ)<12*3^1*(1+3^(W G)*u)
    have h:=Nat.le_mul_of_pos_left u (show 0<3^(W G) by positivity)
    norm_num;omega
  · intro win
    have h:=win (u/2^d)
    rw [Nat.mod_add_div] at h
    exact h
theorem different {G a b u:ℕ} (ab:a<b) (bg:b≤G) (pos:0<u):
    WalletLadderWords.C (WalletDifferentReceipts.place a (G-a) u)<
    WalletLadderWords.C (WalletDifferentReceipts.place b (G-b) u):=by
  rw [←WalletDifferentReceipts.stock,←WalletDifferentReceipts.stock]
  induction b with
  | zero=>omega
  | succ b ih=>
    have f:=WalletDifferentPrice.rising b (G-(b+1)) u pos
    rw [show G-(b+1)+1=G-b by omega] at f
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ab) with prior|eq
    · exact (ih prior (by omega)).trans f
    · rwa [eq]
#print axioms different
#print axioms exact_word
end CollatzConjecture.WalletDifferentScalar
