import Collatz.Community.Ledger.KeptPairLanguage
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.RayFortyReturns
open Function
open LaneSevenDirect (along)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

def B (v : ℕ) := 48158230212370+169075682574336*v
def E (v : ℕ) := 8938342108+31381059609*v
def ix (v : ℕ) := (B v-82)/288

theorem initial (v : ℕ) :
    shortcutStep^[33] (B v)=E v ∧ shortcutStep^[33] (9*B v-1)=9*E v-1 := by
  have h : 9*B v-1=433424071911329+1521681143169024*v := by unfold B;omega
  rw [h]
  unfold B E
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[33] 48158230212370=8938342108 by decide +kernel,
    show shortcutSlope 33 48158230212370*(169075682574336/2^33)=31381059609 by decide +kernel,
    show shortcutStep^[33] 433424071911329=80445078971 by decide +kernel,
    show shortcutSlope 33 433424071911329*(1521681143169024/2^33)=282429536481 by decide +kernel]
  omega

def width (b : Bool) : ℕ := if b then 6 else 5
def residue (b : Bool) : ℕ := if b then 6 else 3
def gain (b : Bool) : ℕ := if b then 7 else 3
def input (b : Bool) (u : ℕ) := residue b+2^width b*u
def clock : List Bool → ℕ
  | [] => 0
  | b::w => width b + clock w
def credit : List Bool → ℕ
  | [] => 1
  | b::w => gain b * credit w
def Trace : List Bool → ℕ → ℕ → Prop
  | [],x,d => x=d
  | b::w,x,d => ∃ u, x=input b u ∧ Trace w (1+9*u) d

theorem one (b : Bool) (u : ℕ) (unit : input b u%9=1) :
    shortcutStep^[width b] (input b u)=1+9*u ∧
    shortcutStep^[width b] (9*input b u-1)=9*(1+9*u)-1 ∧
    gain b*(1+9*u) ≤ input b u ∧ input b u%288≠82 := by
  have eq : 9*input b u-1=(9*residue b-1)+(9*2^width b)*u := by
    cases b <;> norm_num [input,residue,width] <;> omega
  have lo : shortcutStep^[width b] (residue b)=1 := by cases b <;> decide +kernel
  have hi : shortcutStep^[width b] (9*residue b-1)=8 := by cases b <;> decide +kernel
  have sl : shortcutSlope (width b) (residue b)*(2^width b/2^width b)=9 := by cases b <;> decide
  have sh : shortcutSlope (width b) (9*residue b-1)*(9*2^width b/2^width b)=81 := by cases b <;> decide
  rw [eq]
  unfold input
  rw [along _ _ _ _ (dvd_refl _),along _ _ _ _ (dvd_mul_left _ _),lo,hi,sl,sh]
  cases b <;> norm_num [gain,input,residue,width] at unit ⊢ <;> omega

theorem travel {w : List Bool} {x d : ℕ} (tr : Trace w x d) (unit : x%9=1) :
    shortcutStep^[clock w] x=d ∧ shortcutStep^[clock w] (9*x-1)=9*d-1 ∧
    credit w*d≤x ∧ d%9=1 := by
  induction w generalizing x with
  | nil =>
    change x=d at tr
    subst x
    simp [clock,credit,unit]
  | cons b w ih =>
    obtain ⟨u,rfl,next⟩:=tr
    obtain ⟨a,h,c,_⟩:=one b u unit
    obtain ⟨l,r,e,t⟩:=ih next (by omega)
    rw [clock,Nat.add_comm (width b),iterate_add_apply,a,
      iterate_add_apply shortcutStep (clock w) (width b),h,credit,mul_assoc]
    exact ⟨l,r,(Nat.mul_le_mul_left _ e).trans c,t⟩

theorem missed {w : List Bool} {x d : ℕ} (tr : Trace w x d) (unit : x%9=1) (ne : w≠[]) :
    x%288≠82 := by
  cases w with
  | nil => contradiction
  | cons b w =>
    obtain ⟨u,rfl,_⟩:=tr
    exact (one b u unit).2.2.2

theorem progression (w : List Bool) (a s j r : ℕ) (odd : Odd s) (sm : r<2^j) :
    ∃ p, p < 2^(clock w+j) ∧ ∀ z : ℕ, ∃ d, Trace w (a+s*(p+2^(clock w+j)*z)) d ∧ d%2^j=r := by
  induction w generalizing a s with
  | nil =>
    obtain ⟨p,hp,u,eq⟩:=KeptPairLanguage.digit a s j r odd sm
    rw [clock,zero_add]
    refine ⟨p,hp,fun z => ⟨_,rfl,?_⟩⟩
    rw [show a+s*(p+2^j*z)=r+2^j*(u+s*z) by linear_combination eq,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  | cons b w ih =>
    obtain ⟨p,hp,u,eq⟩:=KeptPairLanguage.digit a s (width b) (residue b) odd
      (by cases b <;> decide)
    obtain ⟨q,hq,t⟩:=ih (1+9*u) (9*s) ((by decide : Odd (9:ℕ)).mul odd)
    rw [clock,add_assoc,pow_add]
    refine ⟨p+2^width b*q,?_,?_⟩
    · calc
        _ < 2^width b*(q+1) := by rw [mul_add,mul_one];omega
        _ ≤ _ := Nat.mul_le_mul_left _ hq
    intro z
    obtain ⟨d,hd,md⟩:=t z
    refine ⟨d,⟨u+s*(q+2^(clock w+j)*z),?_,?_⟩,md⟩
    · unfold input;linear_combination eq
    rw [show 1+9*(u+s*(q+2^(clock w+j)*z))=1+9*u+9*s*(q+2^(clock w+j)*z) by ring]
    exact hd

theorem physical (v : ℕ) : E v%9=1 ∧ 5387*E v<B v ∧ Row314CommonRank.parent (ix v)=B v := by
  unfold ix Row314CommonRank.parent B E;omega

theorem occurs (w : List Bool) (j r : ℕ) (sm : r<2^j) :
    ∃ p, p < 2^(clock w+j) ∧ ∀ z : ℕ, ∃ d, Trace w (E (p+2^(clock w+j)*z)) d ∧ d%2^j=r :=
  progression w _ _ j r (by decide : Odd 31381059609) sm

theorem paid {v d : ℕ} {w : List Bool} (tr : Trace w (E v) d)
    {W : ℕ → ℕ} {K M : ℕ} (kp : 0<K) (buy : W (B v)=K*(2^30*B v))
    (price : W d≤K*(M*d)) (fit : M≤2^30*(5387*credit w)) :
    Row314CommonRank.Paid W (ix v) := by
  obtain ⟨un,margin,form⟩:=physical v
  obtain ⟨lo,hi,small,du⟩:=travel tr un
  have strict : M*d<2^30*B v := by
    apply (Nat.mul_le_mul_right _ fit).trans_lt
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left _ small).trans_lt margin) (by decide)
  right;right;left
  rw [form,buy]
  refine ⟨d,by omega,du,price.trans_lt (Nat.mul_lt_mul_of_pos_left strict kp),
    ⟨clock w+33,0,?_⟩,⟨clock w+33,0,?_⟩⟩
  · rw [iterate_add_apply,(initial v).1,lo,iterate_zero_apply]
  rw [iterate_add_apply,(initial v).2,hi,iterate_zero_apply]

#print axioms initial
#print axioms travel
#print axioms missed
#print axioms occurs
#print axioms paid
end CollatzConjecture.RayFortyReturns
