import Collatz.Community.Ledger.WalletWholeWindow
namespace CollatzConjecture.WalletInverseOddGrowth
open WalletWholeWindow (T halves)
def clock (r : ℕ) (high : Bool) : ℕ :=
  match r with
  | 1 => if high then 4 else 2
  | 2 => if high then 3 else 1
  | 4 => if high then 2 else 6
  | 5 => if high then 5 else 3
  | 7 => if high then 6 else 4
  | 8 => if high then 1 else 5
  | _ => 1
def child (side : Bool) (b : ℕ) :=(2^(clock (b%9) side)*b-1)/3

private theorem chart (s : Bool) (b : ℕ) (bp : 0<b) (unit : ¬3∣b) :
    1≤clock (b%9) s ∧ clock (b%9) s≤6 ∧
    3*child s b+1=2^(clock (b%9) s)*b ∧
    child s b%3=(if s then 2 else 1) ∧ child s b%2=1 :=by
  have r:=Nat.mod_lt b (by decide : 0<9)
  have repr:=Nat.mod_add_div b 9
  interval_cases h : b%9 <;> cases s <;> simp [child,h,clock] at * <;> omega

theorem one (s : Bool) (b : ℕ) (bp : 0<b) (unit : ¬3∣b) :
    Odd (child s b) ∧ ¬3∣child s b ∧ 3*child s b < 64*b ∧
    T^[clock (b%9) s] (child s b)=b :=by
  obtain ⟨lo,hi,aff,row,odd⟩:=chart s b bp unit
  have cap : 2^(clock (b%9) s)≤64 := Nat.pow_le_pow_right (by decide) hi
  refine ⟨Nat.odd_iff.mpr odd,?_,?_,?_⟩
  · cases s <;> simp at row <;> omega
  · have:=Nat.mul_le_mul_right b cap;omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le lo
  have k1 : clock (b%9) s=k+1 :=by omega
  rw [k1,pow_succ',Nat.mul_assoc] at aff
  have no : ¬Even (child s b) :=by rw [Nat.even_iff];omega
  rw [k1,Function.iterate_succ_apply]
  have dyn : T (child s b)=2^k*b :=by rw [T,shortcutStep,if_neg no,aff];omega
  rw [dyn,halves]

theorem odd_core {i j x y : ℕ} (hx : Odd x) (hy : Odd y) (eq : 2^i*x=2^j*y) : x=y :=by
  wlog h : i≤j generalizing i j x y
  · exact (this hy hx eq.symm (by omega)).symm
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [pow_add,Nat.mul_assoc] at eq
  have same:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) eq
  cases k with
  | zero => simpa using same
  | succ k =>
    rw [pow_succ',Nat.mul_assoc] at same
    obtain ⟨v,hv⟩:=hx
    omega

theorem inject {s t : Bool} {b c : ℕ} (bo : Odd b) (co : Odd c)
    (bu : ¬3∣b) (cu : ¬3∣c) (equal : child s b=child t c) : s=t ∧ b=c :=by
  have bp : 0<b :=by obtain ⟨v,h⟩:=bo;omega
  have cp : 0<c :=by obtain ⟨v,h⟩:=co;omega
  obtain ⟨_,_,x,r,_⟩:=chart s b bp bu
  obtain ⟨_,_,y,u,_⟩:=chart t c cp cu
  rw [equal] at x r
  refine ⟨?_,odd_core bo co (x.symm.trans y)⟩
  cases s <;> cases t <;> simp_all

theorem layers (h b : ℕ) (bo : Odd b) (bu : ¬3∣b) :
    ∃ S : Finset ℕ,S.card=2^h ∧ ∀ y∈S,Odd y ∧ ¬3∣y ∧
       3^h*y≤64^h*b ∧ ∃ j≤6*h,T^[j] y=b :=by
  classical
  induction h with
  | zero => exact ⟨{b},by simp,by simpa using And.intro bo (And.intro bu (show b≤b ∧ ∃ j≤0,T^[j] b=b from ⟨le_rfl,0,le_rfl,rfl⟩))⟩
  | succ h ih =>
    obtain ⟨S,card,win⟩:=ih
    let D := (Finset.univ : Finset Bool) ×ˢ S
    let f := fun v : Bool × ℕ => child v.1 v.2
    have inj : Set.InjOn f D :=by
      rintro ⟨s,x⟩ hx ⟨t,y⟩ hy eq
      have one:=win x (Finset.mem_product.mp hx).2
      have two:=win y (Finset.mem_product.mp hy).2
      exact Prod.ext (inject one.1 two.1 one.2.1 two.2.1 eq).1 (inject one.1 two.1 one.2.1 two.2.1 eq).2
    refine ⟨D.image f,?_,?_⟩
    · rw [Finset.card_image_iff.mpr inj,Finset.card_product,card,pow_succ']
      rfl
    intro z hz
    obtain ⟨⟨s,x⟩,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨xo,xu,small,j,jb,land⟩:=win x (Finset.mem_product.mp hx).2
    have xp : 0<x :=by obtain ⟨v,h⟩:=xo;omega
    obtain ⟨yo,yu,size,path⟩:=one s x xp xu
    have upper:= (chart s x xp xu).2.1
    refine ⟨yo,yu,?_,j+clock (x%9) s,by omega,?_⟩
    · change 3^(h+1)*child s x ≤ 64^(h+1)*b
      calc _ = 3^h*(3*child s x) :=by ring
           _ ≤ 3^h*(64*x) :=Nat.mul_le_mul_left _ size.le
           _ = 64*(3^h*x) :=by ring
           _ ≤ 64*(64^h*b) :=Nat.mul_le_mul_left _ small
           _ = _ :=by ring
    · rw [Function.iterate_add_apply];exact (congrArg (T^[j]) path).trans land
#print axioms layers
end CollatzConjecture.WalletInverseOddGrowth
