import Collatz.Community.Ledger.HeavyLockSeedWindow
import Mathlib.RingTheory.Coprime.Lemmas
namespace CollatzConjecture.HeavyLockWordControl
open Function HeavyLockSignedTrace HeavyLockSeedWindow HeavyLockSeedGeometry
set_option maxRecDepth 55000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 30000

structure Sig where
  len : ℕ
  odd : ℕ
  drift : ℕ
  deriving DecidableEq

def Sound (w : Sig) : Prop := ∀ x y : ℤ, 2^w.len*y=3^w.odd*x+w.drift →
  ctrl^[w.len] x=y ∧ prod x w.len=3^w.odd

def cat (a b : Sig) : Sig := ⟨a.len+b.len,a.odd+b.odd,3^b.odd*a.drift+2^a.len*b.drift⟩
private theorem prod_plus (x : ℤ) (a b : ℕ) : prod x (a+b)=prod (ctrl^[a] x) b*prod x a := by
  induction a generalizing x with
  | zero => simp [prod]
  | succ a ih => rw [Nat.succ_add,prod,ih,iterate_succ_apply,prod];ring

theorem compose {a b : Sig} (left : Sound a) (right : Sound b) : Sound (cat a b) := by
  intro x y h
  change (2:ℤ)^(a.len+b.len)*y=3^(a.odd+b.odd)*x+((3^b.odd*a.drift+2^a.len*b.drift:ℕ):ℤ) at h
  push_cast at h
  rw [pow_add,pow_add] at h
  let z:=(3:ℤ)^a.odd*x+a.drift
  have div : (2:ℤ)^a.len ∣ 3^b.odd*z := ⟨(2:ℤ)^b.len*y-b.drift,by dsimp [z];linear_combination -h⟩
  have two : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have cop : IsCoprime ((2:ℤ)^a.len) (3^b.odd) := two.pow_left.pow_right
  obtain ⟨u,hu⟩:=cop.dvd_of_dvd_mul_left div
  obtain ⟨ax,ap⟩:=left x u hu.symm
  have transfer : 2^b.len*y=3^b.odd*u+b.drift := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^a.len≠0)
    dsimp [z] at hu
    linear_combination h+(3:ℤ)^b.odd*hu
  obtain ⟨by_,bp⟩:=right u y transfer
  change ctrl^[a.len+b.len] x=y ∧ prod x (a.len+b.len)=3^(a.odd+b.odd)
  constructor
  · rw [Nat.add_comm,iterate_add_apply,ax,by_]
  · rw [prod_plus,ax,bp,ap,pow_add];ring

def empty : Sig := ⟨0,0,0⟩
def singleton (x : ℕ) : Sig := if x%2=0 then ⟨1,0,0⟩ else ⟨1,1,729⟩
theorem none : Sound empty := by intro x y h;change (2:ℤ)^0*y=3^0*x+0 at h;simp at h;exact ⟨h.symm,rfl⟩
theorem one (bit : ℕ) : Sound (singleton bit) := by
  unfold singleton;split
  · intro x y h
    change 2^1*y=3^0*x+0 at h
    have e : x%2=0 := by norm_num at h;omega
    change ctrl x=y ∧ 1*gain x=1
    simp [ctrl,gain,e];omega
  · intro x y h
    change 2^1*y=3^1*x+729 at h
    have e : x%2≠0 := by norm_num at h;omega
    change ctrl x=y ∧ 1*gain x=3
    simp [ctrl,gain,e];omega

def block (mask : ℕ) : ℕ→Sig
  | 0 => singleton mask
  | depth+1 =>
    let base:=2^(2^depth)
    cat (block (mask%base) depth) (block (mask/base) depth)

theorem block_sound (mask depth : ℕ) : Sound (block mask depth) := by
  induction depth generalizing mask with
  | zero => exact one _
  | succ d ih => exact compose (ih _) (ih _)

def pack : List (ℕ×ℕ)→Sig
  | [] => empty
  | (m,d)::rest => cat (block m d) (pack rest)
theorem pack_sound (ws : List (ℕ×ℕ)) : Sound (pack ws) := by
  induction ws with
  | nil => exact none
  | cons v l ih => exact compose (block_sound v.1 v.2) ih

def ready (m j odd : ℕ) (words : List (ℕ×ℕ)) :=
  let w:=pack words
  decide (w.len=j ∧ w.odd=odd ∧ 729*2^j+w.drift=729*m*3^odd)

theorem landed {m j odd : ℕ} {ws : List (ℕ×ℕ)} (yes : ready m j odd ws=true) :
    ctrl^[j] (-729*(m:ℤ))= -729 ∧ prod (-729*(m:ℤ)) j=3^odd := by
  have ⟨len,count,eq⟩:=of_decide_eq_true yes
  have e : (729:ℤ)*2^j+(pack ws).drift=729*m*3^odd := by exact_mod_cast eq
  have h:=pack_sound ws (-729*(m:ℤ)) (-729) (by rw [len,count];linear_combination -e)
  rwa [len,count] at h

private theorem pad {z : ℤ} {j k o : ℕ} (small : j≤k)
    (hit : ctrl^[j] z= -729) (receipt : prod z j=3^o) :
    prod z k=3^(k-j+o) := by
  have follow (n : ℕ) : prod (-729) n=3^n := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [prod,show ctrl (-729)= -729 by decide,ih,show gain (-729)=3 by decide,pow_succ]
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le small
  rw [prod_plus,hit,receipt,follow,show j+u-j=u by omega,pow_add]

theorem sound {s : Seed} {lo hi : ℕ} {L R : List (ℕ×ℕ)}
    (arithmetic : 0<s.period ∧ b s 0+s.shift=576*s.period*s.back ∧
      e s 0≡2^s.atDepth+slope s*s.period*s.back [MOD 2^(s.atDepth+1)] ∧ lo+s.rightClock≠2+hi+s.leftClock)
    (left : ready s.shift s.leftClock lo L=true) (right : ready (9*s.shift+1) s.rightClock hi R=true) :
    Valid s ∧ Unequal s := by
  obtain ⟨lh,lp⟩:=landed left
  obtain ⟨rh,rp⟩:=landed right
  refine ⟨⟨arithmetic.1,arithmetic.2.1,arithmetic.2.2.1,lh,rh⟩,?_⟩
  unfold Unequal first second
  have jl : s.leftClock≤J s := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have jr : s.rightClock≤J s := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  rw [pad jl lh lp,pad jr rh rp]
  intro eq
  have ex : (3:ℤ)^(J s-s.leftClock+lo)=3^(2+(J s-s.rightClock+hi)) := by
    rw [pow_add (3:ℤ) 2 (J s-s.rightClock+hi)];exact eq
  have same:=(pow_right_injective₀ (by decide : (0:ℤ)<3) (by decide : (3:ℤ)≠1)) ex
  have neq:=arithmetic.2.2.2;omega

#print axioms sound
end CollatzConjecture.HeavyLockWordControl
