import Collatz.Community.Ledger.WalletNinefoldOwner
namespace CollatzConjecture.WalletSoleSignedFloor
local notation "T" =>shortcutStep
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

def c (u : ℕ) :=50507448274+4696546738176*u
def m (u : ℕ) :=31961744611+2972033482752*u
def Y (u : ℕ) :=738062544266+68630377364883*u
theorem lift (a s j t : ℕ) (flat : 2^j∣s) :
    T^[j] (a+s*t)=T^[j] a+(shortcutSlope j a*(s/2^j))*t :=by
  have eq:=Nat.mul_div_cancel' flat
  calc
    _=T^[j] (a+2^j*((s/2^j)*t)) :=by rw [←Nat.mul_assoc,eq]
    _=_ :=by rw [shortcutIterate_add_pow];ring
private def table (a s b m k : ℕ) : Bool := (List.range (k+1)).all
    (fun j=>decide (2^j∣s ∧ b≤T^[j] a ∧ m ≤ shortcutSlope j a*(s/2^j)))
private theorem above {a s b m k : ℕ} (check : table a s b m k=true) (t j : ℕ) (early : j≤k) :
    b+m*t≤T^[j] (a+s*t) :=by
  obtain ⟨flat,lo,hi⟩:=of_decide_eq_true (List.all_eq_true.mp check j (List.mem_range.mpr (by omega)))
  rw [lift _ _ _ _ flat];exact Nat.add_le_add lo (Nat.mul_le_mul_right _ hi)
private theorem one (z j : ℕ) (p : 0 < z) (early : j≤11) :
    2048*z-17≤T^[j] (2048*z-17) :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [show 2048*(v+1)-17=2031+2048*v by omega]
  exact above (k:=11) (by decide +kernel) v j early
private theorem lap (z : ℕ) (p : 0 < z) : T^[11] (2048*z-17)=2187*z-17 :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [show 2048*(v+1)-17=2031+2048*v by omega,lift _ _ _ _ (by decide)]
  change 2170+2187*v=2187*(v+1)-17;omega

theorem trapped (N z j : ℕ) (zp : 0 < z) (early : j≤11*N) :
    2048^N*z-17≤T^[j] (2048^N*z-17) :=by
  induction N generalizing z j with
  | zero =>
    have hz : j=0 :=by omega
    subst j;rfl
  | succ N ih =>
    have form : 2048^(N+1)*z=2048*(2048^N*z) :=by rw [pow_succ];ring
    rw [form]
    by_cases short : j≤11
    · exact one _ _ (by positivity) short
    obtain ⟨t,eq⟩:=Nat.exists_eq_add_of_le (show 11≤j by omega)
    rw [eq,Nat.add_comm 11 t,Function.iterate_add_apply,lap _ (by positivity),
      show 2187*(2048^N*z)=2048^N*(2187*z) by ring]
    have order : 2048*(2048^N*z)≤2048^N*(2187*z) :=by
      calc
        _≤2187*(2048^N*z) :=Nat.mul_le_mul_right _ (by decide)
        _=_ :=by ring
    exact (Nat.sub_le_sub_right order 17).trans (ih _ _ (by positivity) (by omega))

private theorem lead (Z j : ℕ) (pos : 32≤Z) (early : j≤4) :
    4*Z≤T^[j] (16*Z-31) :=by
  let v:=Z-32
  have eq : 16*Z-31=481+16*v :=by dsimp [v];omega
  rw [eq,show 4*Z=128+4*v by dsimp [v];omega]
  exact above (k:=4) (by decide +kernel) v j early
private theorem enter (Z : ℕ) (pos : 32≤Z) : T^[4] (16*Z-31)=9*Z-17 :=by
  let v:=Z-32
  rw [show 16*Z-31=481+16*v by dsimp [v];omega,lift _ _ _ _ (by decide)]
  change 271+9*v=9*Z-17;dsimp [v];omega
private theorem normal (u : ℕ) :
    T^[24] (3*m u)=3*Y u+20 ∧ T^[24] (9*m u)=Y u :=by
  have e : 3*m u=95885233833+8916100448256*u :=by unfold m;ring
  have f : 9*m u=287655701499+26748301344768*u :=by unfold m;ring
  rw [e,f,lift _ _ _ _ (by decide),lift _ _ _ _ (by decide)]
  change 2214187632818+205891132094649*u=3*Y u+20 ∧ 738062544266+68630377364883*u=Y u
  unfold Y;constructor <;> ring
private theorem earlier (u j : ℕ) (early : j≤24) :
    c u<T^[j] (3*m u) ∧ c u<T^[j] (9*m u) :=by
  have e : 3*m u=95885233833+8916100448256*u :=by unfold m;ring
  have f : 9*m u=287655701499+26748301344768*u :=by unfold m;ring
  rw [e,f];unfold c
  have low:=above (a:=95885233833) (s:=8916100448256) (b:=50507448275) (m:=4696546738176) (k:=24) (by decide +kernel) u j early
  have high:=above (a:=287655701499) (s:=26748301344768) (b:=50507448275) (m:=4696546738176) (k:=24) (by decide +kernel) u j early
  omega

private theorem scaleBounds {Z u : ℕ} (h : Y u+17=16*Z) : 32≤Z ∧ c u<12*Z :=by
  have Yhi : 512≤Y u :=(by decide : 512≤738062544266).trans (Nat.le_add_right ..)
  have order : 4*c u<Y u :=by
    unfold c Y
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right _ (by decide))
  omega

/-- Under the signed -17 lock both the middle and upper homogeneous ports
stay above the *actual original gate* through any requested finite horizon. -/
theorem wall (u N w : ℕ) (lock : Y u+17=16*2048^N*w) (j : ℕ) (ordinary : j≤24+11*N) :
    c u<T^[j] (3*m u) ∧ c u<T^[j] (9*m u) :=by
  by_cases pre : j≤24
  · exact earlier u j pre
  obtain ⟨t,eqj⟩:=Nat.exists_eq_add_of_le (show 24≤j by omega)
  rw [eqj,Nat.add_comm 24 t,Function.iterate_add_apply,Function.iterate_add_apply,
      (normal u).1,(normal u).2]
  let Z:=2048^N*w
  have shape : Y u+17=16*Z :=by dsimp [Z];simpa only [Nat.mul_assoc] using lock
  have wp : 0 < w :=by
    by_contra! weak
    have hn : w=0 :=by omega
    rw [hn,Nat.mul_zero] at lock;omega
  have Ypos : c u<Y u :=by unfold c Y;omega
  obtain ⟨Zpos,Csmall⟩:=scaleBounds shape
  have limit : t≤11*N :=by omega
  have wide : Y u=2048^N*(16*w)-17 :=by
    rw [show 2048^N*(16*w)=16*Z by dsimp [Z];ring];omega
  have upper : c u<T^[t] (Y u) :=by
    have q:=trapped N (16*w) t (by positivity) limit
    change _≤_ at q
    rw [←wide] at q
    exact Ypos.trans_le q
  refine ⟨?_,upper⟩
  have mid : 3*Y u+20=16*(3*Z)-31 :=by omega
  rw [mid]
  by_cases four : t≤4
  · have q:=lead (3*Z) t (by omega) four;omega
  obtain ⟨b,et⟩:=Nat.exists_eq_add_of_le (show 4≤t by omega)
  rw [et,Nat.add_comm 4 b,Function.iterate_add_apply,enter _ (by omega)]
  have zm : 9*(3*Z)=2048^N*(27*w) :=by dsimp [Z];ring
  rw [zm]
  have q:=trapped N (27*w) b (by positivity) (by omega)
  rw [←zm] at q ⊢
  omega

theorem locked (N H : ℕ) : ∃ u≥H,∃ w,Y u+17=16*2048^N*w :=by
  let D:=2^(11*N+4)
  have dp : 0<D :=Nat.two_pow_pos _
  let a:=Y H+17
  let s:=68630377364883
  have cop : Nat.Coprime s D :=(show Odd s by decide +kernel).coprime_two_right.pow_right _
  let b:=D*a-a
  have ab : a+b=D*a :=by have h:=Nat.le_mul_of_pos_left a dp;dsimp [b];omega
  obtain ⟨v,_,eq⟩:=Nat.exists_mul_mod_eq_of_coprime b cop dp.ne'
  have addr : (a+s*v)%D=0 :=by rw [Nat.add_mod a (s*v),eq,←Nat.add_mod,ab,Nat.mul_mod_right]
  obtain ⟨w,hw⟩:=Nat.dvd_of_mod_eq_zero addr
  have factor : D=16*2048^N :=by dsimp [D];rw [pow_add,pow_mul];ring
  refine ⟨H+v,by omega,w,?_⟩
  have ne : Y (H+v)+17=a+s*v :=by dsimp [Y,a,s];ring
  rw [ne,hw,factor]
theorem cofinal (N H : ℕ) : ∃ u≥H,∀ j≤24+11*N,c u<T^[j] (3*m u) ∧ c u<T^[j] (9*m u) :=by
  obtain ⟨u,hu,w,hw⟩:=locked N H
  exact ⟨u,hu,wall u N w hw⟩
#print axioms wall
#print axioms cofinal
end CollatzConjecture.WalletSoleSignedFloor
