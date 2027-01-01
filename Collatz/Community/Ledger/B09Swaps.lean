import Collatz.Community.Ledger.B09Unified
import Collatz.Community.Ledger.WalletTernaryPower

/-!
At each block swap the even inverse into any of three slots between two odd
inverses. Every word admits arbitrarily large halving exponents. Distinct
words of one length impose disjoint trit conditions. An earlier interval
of labels then settles the comparison with an (8/9)^m improvement.
-/
namespace CollatzConjecture.B09SwapReturn
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

inductive Slot where
  | first
  | middle
  | last
  deriving DecidableEq

def charge : Slot → ℕ
  | .first => 5
  | .middle => 7
  | .last => 10

def code : List Slot → ℕ
  | [] => 0
  | h::w => 8^w.length*charge h + 9*code w

def Fits (w : List Slot) (s : ℕ) :=
  2^s * code w + 8^w.length ≡ 0 [MOD 9^w.length]

private theorem unit (a : Slot) (w : List Slot) : ¬3 ∣ code (a::w) := by
  rw [code]
  intro h
  have e : 3 ∣ 8^w.length * charge a := by omega
  have c := ((by decide : Nat.Coprime 3 8).pow_right w.length).dvd_of_dvd_mul_left e
  cases a <;> revert c <;> decide

theorem large (w : List Slot) (H : ℕ) : ∃ s, H ≤ s ∧ Fits w s := by
  cases w with
  | nil => exact ⟨H,le_rfl,by simp [Fits,code,Nat.ModEq]⟩
  | cons a w =>
    let n := (a::w).length
    have cmp : 8^n≤(9:ℕ)^n := Nat.pow_le_pow_left (by decide) _
    have nine : 3∣9^n := by unfold n;rw [List.length_cons,pow_succ]; omega
    have eight : ¬3∣8^n := by
      intro h
      have t := ((by decide : Nat.Coprime 3 8).pow_right n).dvd_of_dvd_mul_left
        (show 3∣8^n*1 by simpa using h)
      omega
    obtain ⟨s,lo,x⟩ := WalletTernaryPower.scaled (2*n) (9^n-8^n) (code (a::w)) H
      (Or.inr (by omega)) (unit a w)
    rw [pow_mul,show (3:ℕ)^2=9 by decide] at x
    refine ⟨s,lo,?_⟩
    apply (x.add_right (8^n)).trans
    rw [Nat.sub_add_cancel cmp]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

private theorem strip {n a b : ℕ} (h : 9*a ≡ 9*b [MOD 9*n]) : a ≡ b [MOD n] := by
  rw [Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<9) h

private theorem code_inj {v w : List Slot} (eq : v.length=w.length)
    (h : code v ≡ code w [MOD 9^v.length]) : v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at eq
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      rw [List.length_cons,pow_succ',code,code,←eq] at h
      have k := h.of_dvd (dvd_mul_right 9 _)
      rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at k
      have same : charge a ≡ charge b [MOD 9] :=
        Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 9 8).pow_right v.length) k
      have ab : a=b := by cases a <;> cases b <;> revert same <;> decide
      subst b
      exact congrArg (List.cons a) (ih eq (strip
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)))

theorem distinct {v w : List Slot} {s : ℕ} (eq : v.length=w.length)
    (a : Fits v s) (b : Fits w s) : v=w := by
  unfold Fits at a b
  rw [←eq] at b
  have rel := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (a.trans b.symm)
  apply code_inj eq
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 9 2).pow_left v.length).pow_right s) rel

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem digit (a : Slot) (x : ℕ) (h : 8*x ≡ charge a [MOD 9]) :
    ∃ y, 0<y ∧ 8*x=charge a+9*y ∧ (P x ↔ P y) := by
  cases a <;> simp only [Nat.ModEq,charge] at h ⊢
  · obtain ⟨t,rfl⟩ : ∃ t,x=4+9*t := ⟨x/9,by omega⟩
    exact ⟨3+8*t,by omega,by omega,(shortcutLabel_add_mul_of_eq inv
      (k:=3) (r:=3) (y:=4) (c:=2) (β:=8) (γ:=9) (u:=1)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) t).symm⟩
  · obtain ⟨t,rfl⟩ : ∃ t,x=2+9*t := ⟨x/9,by omega⟩
    exact ⟨1+8*t,by omega,by omega,(shortcutLabel_add_mul_of_eq inv
      (k:=3) (r:=1) (y:=2) (c:=2) (β:=8) (γ:=9) (u:=1)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) t).symm⟩
  · obtain ⟨t,rfl⟩ : ∃ t,x=8+9*t := ⟨x/9,by omega⟩
    exact ⟨6+8*t,by omega,by omega,(shortcutLabel_add_mul_of_eq inv
      (k:=3) (r:=6) (y:=8) (c:=2) (β:=8) (γ:=9) (u:=1)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) t).symm⟩

theorem transport (w : List Slot) (x : ℕ) (pos : 0<x)
    (h : 8^w.length*x ≡ code w [MOD 9^w.length]) :
    ∃ y, 0<y ∧ (P x ↔ P y) ∧ 9^w.length*y ≤ 8^w.length*x := by
  induction w generalizing x with
  | nil => exact ⟨x,pos,Iff.rfl,by simp⟩
  | cons a w ih =>
    rw [List.length_cons,pow_succ (8:ℕ),pow_succ' (9:ℕ),Nat.mul_assoc,code] at h
    have m := h.of_dvd (dvd_mul_right 9 _)
    rw [Nat.ModEq,Nat.add_mul_mod_self_left] at m
    obtain ⟨v,vp,eq,l⟩ := digit inv a x
      (Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 9 8).pow_right w.length) m)
    rw [eq,Nat.mul_add, Nat.mul_left_comm _ 9] at h
    obtain ⟨y,yp,rel,size⟩ := ih v vp (strip
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h))
    refine ⟨y,yp,l.trans rel,?_⟩
    rw [List.length_cons,pow_succ' (9:ℕ),pow_succ (8:ℕ),Nat.mul_assoc,Nat.mul_assoc,eq,
      Nat.mul_add,Nat.mul_left_comm _ 9]
    exact (Nat.mul_le_mul_left _ size).trans (Nat.le_add_left _ _)

theorem close {j b q s C : ℕ} (w : List Slot)
    (seg : ∀ n, 0<n → C*n<b9 j → (P n ↔ P 1))
    (scale : 48341+59049*j=2^b*q) (br : 2*w.length≤b)
    (fit : Fits w s) (div : 2^s ∣ 3^b*q-1)
    (right : C≤4*2^b)
    (left : C*8^w.length*3^b ≤ 4*2^s*9^w.length*2^b) :
    Q P (b9 j) := by
  have pos : 0<q := by
    by_contra! z
    rw [show q=0 by omega,Nat.mul_zero] at scale
    omega
  have pay : 4*2^b*q<b9 j := by rw [Nat.mul_assoc,←scale];unfold b9;omega
  obtain ⟨v,hv⟩ := div
  have pp : 0<3^b*q := by positivity
  have eq : 3^b*q=2^s*v+1 := by omega
  have big : 1<3^b*q := by
    by_contra! h
    have qb := Nat.le_mul_of_pos_left q (by positivity : 0<3^b)
    have db : 2^b*q≤3^b*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide) _)
    omega
  have vp : 0<v := by by_contra! h;rw [show v=0 by omega,Nat.mul_zero] at eq;omega
  have mod3 : 2^s*v+1 ≡ 0 [MOD 9^w.length] := by
    rw [←eq,show (9:ℕ)=3^2 by decide,←pow_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 3 br) _)
  have good := mod3.mul_left (8^w.length)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.mul_left_comm (8^w.length)] at good
  have match0 : 8^w.length*v ≡ code w [MOD 9^w.length] :=
    Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 9 2).pow_left w.length).pow_right s)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (good.trans fit.symm))
  obtain ⟨y,yp,id,size⟩ := transport inv w v vp match0
  have fee : C*y<b9 j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^s*9^w.length)
    calc
      _ = 2^s*C*(9^w.length*y) := by ring
      _ ≤ 2^s*C*(8^w.length*v) := Nat.mul_le_mul_left _ size
      _ = C*8^w.length*(2^s*v) := by ring
      _ ≤ C*8^w.length*(3^b*q) := Nat.mul_le_mul_left _ (by omega)
      _ = C*8^w.length*3^b*q := by ring
      _ ≤ 4*2^s*9^w.length*2^b*q := Nat.mul_le_mul_right _ left
      _ = 2^s*9^w.length*(4*2^b*q) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left pay (by positivity)
  have a := id.trans ((seg y yp fee).trans
    (seg q pos ((Nat.mul_le_mul_right q right).trans_lt pay)).symm)
  rw [nine inv j]
  unfold Near
  rw [←Nat.add_assoc,←Nat.add_assoc 2]
  have ex : 48340+59049*j=2^b*q-1 := by omega
  change P (48340+59049*j) ↔ P (48341+59049*j)
  rw [ex,scale,shortcutLabel_two_pow_mul_sub_one inv b q,shortcutLabel_two_pow_mul inv b q,hv,
    shortcutLabel_two_pow_mul inv s v]
  exact a

#print axioms large
#print axioms distinct
#print axioms transport
#print axioms close
end CollatzConjecture.B09SwapReturn

/-!
The normalized quotient (4^(3^k)-1)/3^(k+1) stabilizes at every ternary precision.
The exponent k can therefore prescribe the entire next inverse itinerary modulo
any fixed power of three. In particular a long carry and an arbitrary word of
inverse swaps can be used consecutively.
-/
namespace CollatzConjecture.B09CarryTail
open AdjacentSmoothTransport B09SwapReturn
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def coeff : ℕ → ℕ
  | 0 => 1
  | k+1 => coeff k + 3^(k+1)*(coeff k ^ 2 + 3^k*coeff k ^ 3)

theorem expansion (k : ℕ) :
    2^(2*3^k) = 1+3^(k+1)*coeff k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (3:ℕ) k,←Nat.mul_assoc,pow_mul,ih,coeff,
      pow_succ (3:ℕ) (k+1),pow_succ (3:ℕ) k]
    ring

theorem unit (k : ℕ) : ¬3 ∣ coeff k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [coeff,pow_succ' (3:ℕ) k,Nat.mul_assoc]
    omega

theorem stable {m k : ℕ} (le : m≤k) :
    coeff k ≡ coeff m [MOD 3^m] := by
  induction k, le using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ k le ih =>
    rw [coeff]
    have z : 3^(k+1)*(coeff k ^ 2 + 3^k*coeff k ^ 3) ≡ 0 [MOD 3^m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _)
    simpa using ih.add z

private theorem trit {k m b q v : ℕ} (hi : k+1+m≤b) (lo : m≤k)
    (eq : 3^b*q=2^(2*3^k)*v+1) :
    ∃ z, v+1=3^(k+1)*z ∧ z ≡ coeff m [MOD 3^m] := by
  rw [expansion] at eq
  have big : 3^(k+1)*3^m ∣ 3^b*q := by
    rw [←pow_add]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hi) q
  have one : (1+3^(k+1)*coeff k) ≡ 1 [MOD 3^(k+1)] := by
    rw [Nat.ModEq,Nat.add_mul_mod_self_left]
  have dv : 3^(k+1) ∣ v+1 := by
    have rep := (one.mul_right v).add_right 1
    rw [one_mul,←eq] at rep
    exact Nat.modEq_zero_iff_dvd.mp (rep.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_right _ _) big)))
  obtain ⟨z,hz⟩ := dv
  refine ⟨z,hz,?_⟩
  have split : 3^b*q = 3^(k+1)*(z+coeff k*v) := by
    rw [eq,Nat.mul_add,Nat.add_mul,one_mul,←hz,Nat.mul_assoc]
    omega
  rw [split] at big
  have h : z+coeff k*v ≡ 0 [MOD 3^m] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left (by positivity) big)
  have j : coeff k+coeff k*v ≡ 0 [MOD 3^m] := by
    rw [Nat.add_comm,←Nat.mul_succ,Nat.succ_eq_add_one,hz]
    exact Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _) _)
  exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h.trans j.symm)).trans (stable lo)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem prescribe (m A U H : ℕ) (a : ¬3 ∣ A) (u : ¬3 ∣ U) :
    ∃ k, H≤k ∧ ∀ b q v, k+1+m≤b → 3^b*q=2^(2*3^k)*v+1 →
      ∃ y, 0<y ∧ (P v ↔ P y) ∧ 3^(k+1)*y≤2^(k+1)*v ∧ U*(y+1) ≡ A [MOD 3^m] := by
  have pr : Nat.Prime 3 := by decide
  have prod : ¬3∣U*2*coeff m := by
    rw [pr.dvd_mul,pr.dvd_mul]
    exact fun e=>e.elim (fun f=>f.elim u (by decide)) (unit m)
  obtain ⟨k,hk,fit⟩ := WalletTernaryPower.scaled m A (U*2*coeff m)
    (H+m) (Or.inr a) prod
  refine ⟨k,by omega,?_⟩
  intro b q v hi eq
  obtain ⟨z,hz,md⟩ := trit hi (by omega) eq
  have zp : 0<z := by by_contra! h;rw [show z=0 by omega,Nat.mul_zero] at hz;omega
  have vp : 2≤2^(k+1)*z :=
    le_trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤k+1 by omega))
      (Nat.le_mul_of_pos_right _ zp)
  refine ⟨2^(k+1)*z-1,by omega,?_,?_,?_⟩
  · rw [shortcutLabel_two_pow_mul_sub_one inv (k+1) z,←hz,Nat.add_sub_cancel]
  · have rep : 3^(k+1)*(2^(k+1)*z)=2^(k+1)*(v+1) := by rw [hz];ring
    have bound : 2^(k+1)≤3^(k+1) := Nat.pow_le_pow_left (by decide) _
    rw [Nat.mul_sub,Nat.mul_one,rep,Nat.mul_add,Nat.mul_one]
    omega
  · rw [Nat.sub_add_cancel (show 1≤2^(k+1)*z by omega),
      show U*(2^(k+1)*z)=2^k*(U*2*z) by rw [pow_succ];ring]
    exact ((md.mul_left (U*2)).mul_left (2^k)).trans fit

theorem mixed (w : List Slot) (H : ℕ) :
    ∃ k, H≤k ∧ ∀ b q v, k+1+2*w.length≤b → 3^b*q=2^(2*3^k)*v+1 →
      ∃ y, 0<y ∧ (P v ↔ P y) ∧
        3^(k+1)*9^w.length*y ≤ 2^(k+1)*8^w.length*(2*v) := by
  have cop : ¬3 ∣ 8^w.length := by
    intro d
    have h := ((by decide : Nat.Coprime 3 8).pow_right w.length).dvd_of_dvd_mul_left
      (show 3 ∣ 8^w.length*1 by simpa using d)
    omega
  obtain ⟨c,cp,cv,unit⟩ : ∃ c : ℕ, (c=1 ∨ c=2) ∧ ¬3 ∣ (8^w.length*c) ∧
      ¬3 ∣ code w+8^w.length*c := by
    by_cases z : 3∣code w+8^w.length
    · exact ⟨2,Or.inr rfl,by omega,by omega⟩
    · exact ⟨1,Or.inl rfl,by omega,by omega⟩
  obtain ⟨k,hk,good⟩ := prescribe inv (2*w.length) _ _ H unit cv
  refine ⟨k,hk,?_⟩
  intro b q v br eq
  obtain ⟨x,xp,xv,size,key⟩ := good b q v br eq
  rw [pow_mul,show (3:ℕ)^2=9 by decide,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at key
  have fit : 8^w.length*(c*x) ≡ code w [MOD 9^w.length] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) key
  have cx : P (c*x) ↔ P x := by
    rcases cp with rfl|rfl
    · rw [one_mul]
    · exact shortcutLabel_two_pow_mul inv 1 x
  have pos : 0<c := by omega
  obtain ⟨y,yp,ret,lt⟩ := transport inv w (c*x) (by positivity) fit
  refine ⟨y,yp,xv.trans (cx.symm.trans ret),?_⟩
  calc
    _ = 3^(k+1)*(9^w.length*y) := by ring
    _ ≤ 3^(k+1)*(8^w.length*(c*x)) := Nat.mul_le_mul_left _ lt
    _ = c*8^w.length*(3^(k+1)*x) := by ring
    _ ≤ c*8^w.length*(2^(k+1)*v) := Nat.mul_le_mul_left _ size
    _ ≤ 2*8^w.length*(2^(k+1)*v) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : c≤2))
    _ = _ := by ring

#print axioms stable
#print axioms prescribe
#print axioms mixed
end CollatzConjecture.B09CarryTail
