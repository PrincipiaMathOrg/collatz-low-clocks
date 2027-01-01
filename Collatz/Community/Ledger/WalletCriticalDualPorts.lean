import Collatz.Community.Ledger.WalletTwoEndpoints
namespace CollatzConjecture.WalletCriticalSeeds
open WalletLadderWords (C up)
local notation "T" => shortcutStep
set_option exponentiation.threshold 4096
set_option maxRecDepth 20000
def a (b:Bool):ℕ:=if b then 27023769890578 else 5004055690642
def S (b:Bool):ℕ:=if b then 21134460321792 else 2972033482752
def r (b:Bool):ℕ:=if b then 259 else 13
def raw (b:Bool) (t:ℕ):ℕ:=a b+S b*t
def j (b:Bool):ℕ:=if b then 221 else 230
def odds (b:Bool):ℕ:=if b then 106 else 116
def trits (b:Bool):ℕ:=if b then 9 else 11
def bits (b:Bool):ℕ:=if b then 30 else 24
def extra (b:Bool):ℕ:=if b then 12 else 0
def split (b:Bool):ℕ:=if b then 215 else 206
def rounds (b:Bool) (G:ℕ):ℕ:=extra b+4*G
def k (b:Bool) (G:ℕ):ℕ:=j b+2*rounds b G
def Gclock (g:ℕ):ℕ:=201+8*g
def width (G:ℕ):ℕ:=127+4*G
def x (b:Bool) (G t:ℕ):ℕ:=r b+2^(split b+8*G)*t
def parentRay (b:Bool) (G t:ℕ):ℕ:=raw b (x b G t)
def donorStep (a g:ℕ):ℕ:=2^(Gclock a)*3^(28+4*g)
def donor (a g t:ℕ):ℕ:=C 186+donorStep a g*t
def chart (a g t:ℕ):ℕ:=186+2^(181+8*a)*3^(18+4*g)*t
def p (G t:ℕ):ℕ:=1+3^(width G)*t
def q (G t:ℕ):ℕ:=2+3^(width G+1)*t
theorem initial (b:Bool) :
    T^[j b] (raw b (r b))=1 ∧ T^[j b] (up (raw b (r b)))=2 ∧
    shortcutOddCount (j b) (raw b (r b))=odds b ∧
    shortcutOddCount (j b) (up (raw b (r b)))=odds b-1:=by cases b <;> decide +kernel
theorem owner_shape (b:Bool) (G t:ℕ):
    parentRay b G t=raw b (r b)+(2^(k b G)*3^(trits b))*t:=by
  have s:S b=2^(bits b)*3^(trits b):=by cases b <;> decide
  have e:bits b+(split b+8*G)=k b G:=by cases b <;> unfold bits split k j rounds extra <;> simp <;> omega
  unfold parentRay x raw;rw [s,←e,pow_add];ring
theorem chart_eq (a g t:ℕ):donor a g t=C (chart a g t):=by
  unfold donor donorStep Gclock C chart
  rw [show 201+8*a=20+(181+8*a) by omega,show 28+4*g=10+(18+4*g) by omega,pow_add,pow_add];ring
open private capture from Collatz.Community.Ledger.WalletTwoEndpoints
theorem owner_ends (b:Bool) (G u:ℕ):
    T^[k b G] (parentRay b G u)=p G u ∧ T^[k b G] (up (parentRay b G u))=q G u:=by
  obtain ⟨l,h,o,v⟩:=initial b
  obtain ⟨l',o'⟩:=WalletDifferentSeeds.extend l (Or.inl rfl) (rounds b G)
  obtain ⟨h',v'⟩:=WalletDifferentSeeds.extend h (Or.inr rfl) (rounds b G)
  rw [o] at o';rw [v] at v'
  have pos:0<raw b (r b):=by cases b <;> decide
  rw [owner_shape]
  exact capture _ _ (odds b-1+rounds b G) (trits b) (width G) u pos l' h'
    (o'.trans (by cases b <;> unfold odds <;> simp <;> omega)) v'
    (by cases b <;> unfold odds rounds trits width extra <;> simp <;> omega)
theorem donor_ends (a g u:ℕ):
    T^[Gclock a] (donor a g u)=p (a+g) u ∧ T^[Gclock a] (up (donor a g u))=q (a+g) u:=by
  obtain ⟨_,_,_,_,lo,hi,lc,hc⟩:=WalletDifferentSeeds.initial
  obtain ⟨b,v⟩:=WalletDifferentSeeds.extend lo (Or.inl rfl) (4*a)
  obtain ⟨c,d⟩:=WalletDifferentSeeds.extend hi (Or.inr rfl) (4*a)
  have w:201+2*(4*a)=Gclock a:=by unfold Gclock;omega
  rw [w,lc] at v;rw [w,hc] at d;rw [w] at b c
  exact capture WalletDifferentSeeds.D (Gclock a) (98+4*a) (28+4*g) (width (a+g)) u (by decide) b c (by omega) d (by unfold width;omega)
#print axioms owner_ends
#print axioms donor_ends
end CollatzConjecture.WalletCriticalSeeds
namespace CollatzConjecture.WalletCriticalPrice
open WalletCriticalSeeds
open WalletLadderWords (C)
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
theorem slope (b:Bool) (a g:ℕ):
    2*3^g*donorStep a g<2^30*(2^(k b (a+g))*3^(trits b)):=by
  have start:(2:ℕ)^202*3^28<2^260:=by decide
  have turn:(3^5:ℕ)^g≤(2^8)^g:=Nat.pow_le_pow_left (by decide) _
  have clock:230+8*(a+g)≤k b (a+g):=by cases b <;> unfold k j rounds extra <;> simp <;> omega
  have next:(2:ℕ)^(230+8*(a+g))≤2^(k b (a+g))*3^(trits b):=
    (Nat.pow_le_pow_right (by decide) clock).trans (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _=(2^202*3^28)*(2^(8*a)*(3^5)^g):=by
      unfold donorStep Gclock
      rw [pow_add (2:ℕ) 201,pow_add (3:ℕ) 28,pow_mul (3:ℕ) 4 g,
        show (3^5:ℕ)=3*3^4 by decide,mul_pow,show (2^202:ℕ)=2*2^201 by decide];ring
    _<2^260*(2^(8*a)*(3^5)^g):=Nat.mul_lt_mul_of_pos_right start (by positivity)
    _≤2^260*(2^(8*a)*(2^8)^g):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ turn)
    _=2^30*2^(230+8*(a+g)):=by
      rw [Nat.mul_add,pow_add (2:ℕ) 230,pow_add (2:ℕ) (8*a),pow_mul (2:ℕ) 8 g,
        show (2^260:ℕ)=2^30*2^230 by decide];ring
    _≤_:=Nat.mul_le_mul_left _ next
private theorem basepay (b:Bool):C 186<2^30*raw b (r b):=by cases b <;>decide +kernel
private theorem positive_price (b:Bool) (a g t:ℕ) (tp:0<t):
    3^g*donor a g t<2^30*parentRay b (a+g) t:=by
  have paid:WalletDifferentSeeds.D≤donorStep a g:=
    (show WalletDifferentSeeds.D≤2^201 by decide).trans ((Nat.pow_le_pow_right (by decide) (show 201≤Gclock a by unfold Gclock;omega)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have enough:WalletDifferentSeeds.D≤donorStep a g*t:=paid.trans (Nat.le_mul_of_pos_right _ (by omega))
  have unit:donor a g t≤2*(donorStep a g*t):=by change WalletDifferentSeeds.D+_≤_;omega
  rw [owner_shape]
  calc
    _≤3^g*(2*(donorStep a g*t)):=Nat.mul_le_mul_left _ unit
    _=(2*3^g*donorStep a g)*t:=by ring
    _<(2^30*(2^(k b (a+g))*3^(trits b)))*t:=Nat.mul_lt_mul_of_pos_right (slope b a g) (by omega)
    _≤_:=by rw [Nat.mul_assoc,Nat.mul_add];omega
private theorem zero_donor (a g:ℕ):donor a g 0=C 186:=by unfold donor;rw [Nat.mul_zero,Nat.add_zero]
private theorem zero_parent (b:Bool) (G:ℕ):parentRay b G 0=raw b (r b):=by unfold parentRay x;rw [Nat.mul_zero,Nat.add_zero]
private theorem zero_fee (b:Bool) (a:ℕ):3^0*donor a 0 0<2^30*parentRay b (a+0) 0:=by
  rw [zero_donor,zero_parent,pow_zero,one_mul]
  exact basepay b
theorem raw_price (b:Bool) (a g t:ℕ) (pos:0<t ∨ g=0):
    3^g*donor a g t<2^30*parentRay b (a+g) t:=by
  cases t with
  | zero=>
    have z:=pos.resolve_left (Nat.lt_irrefl 0)
    subst g;exact zero_fee b a
  | succ t=>exact positive_price b a g (t+1) (Nat.succ_pos _)
theorem actual {fee:ℕ→ℕ} {K:ℕ} (kp:0<K) (ceiling:∀n,fee (C n)≤K*C n)
    (rates:∀b t,fee (raw b t)=K*(2^30*raw b t))
    (b:Bool) (a g t:ℕ) (pos:0<t ∨ g=0):
    3^g*fee (C (chart a g t))<fee (parentRay b (a+g) t):=by
  rw [parentRay,rates]
  calc
    _≤3^g*(K*C (chart a g t)):=Nat.mul_le_mul_left _ (ceiling _)
    _=K*(3^g*donor a g t):=by rw [chart_eq];ring
    _<_:=Nat.mul_lt_mul_of_pos_left (raw_price b a g t pos) kp
#print axioms actual
end CollatzConjecture.WalletCriticalPrice
namespace CollatzConjecture.WalletCriticalPhases
open WalletCriticalSeeds
open WalletLadderWords (up)
local notation "T" => shortcutStep
set_option exponentiation.threshold 4096
theorem transport (G u:ℕ):
    p G (3^1098*u)=WalletDifferentReceipts.p G u ∧ q G (3^1098*u)=WalletDifferentReceipts.q G u:=by
  unfold p q width WalletDifferentReceipts.p WalletDifferentReceipts.q WalletDifferentReceipts.W
  constructor <;> congr 1 <;> rw [←Nat.mul_assoc,←pow_add] <;> congr 2 <;> omega
theorem never (b:Bool) (j:ℕ):
    T^[j] (parentRay b 256 (3^1098*7))≠T^[j] (up (parentRay b 256 (3^1098*7))):=by
  obtain ⟨p₁,p₂⟩:=owner_ends b 256 (3^1098*7)
  rw [(transport _ _).1] at p₁;rw [(transport _ _).2] at p₂
  intro meet
  have h:=congrArg (T^[k b 256+17463]) meet
  simp only [←Function.iterate_add_apply] at h
  rw [show k b 256+17463+j=j+(17463+k b 256) by omega] at h
  simp only [Function.iterate_add_apply,p₁,p₂] at h
  have v:=WalletDifferentPermanent.seed256
  simp only [WalletDifferentPermanent.eqT] at v
  rw [v.1,v.2] at h
  exact WalletDifferentPermanent.cycle j h
def idx (b:Bool) (t:ℕ):ℕ:=(a b-82)/288+S b/288*t
theorem index_eq (b:Bool) (t:ℕ):raw b t=82+288*idx b t:=by
  have x:a b=82+288*((a b-82)/288):=by cases b <;> decide
  have y:S b=288*(S b/288):=by cases b <;> decide
  unfold raw idx
  calc
    _=(82+288*((a b-82)/288))+(288*(S b/288))*t:=by nth_rw 1 [x];nth_rw 1 [y]
    _=_:=by ring
#print axioms never
end CollatzConjecture.WalletCriticalPhases
