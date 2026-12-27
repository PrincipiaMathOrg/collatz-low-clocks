import Collatz.Community.Ledger.B09TritEscape

/-! A third orbit transported by every three-step contraction following
the short signed expansion. The number of contractions can be zero. -/
namespace CollatzConjecture.B09Carried
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns B09TritEscape
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-- At every even shift of the ternary exponent we may shorten the
odd-run predecessor once more. -/
theorem half {w d t e : ℕ} (out : 8*w+5=3^(d+1+2*e)*t) :
    P (2^(d+1)*t-1) ↔ P (2^d*t-1) := by
  rw [shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv,
    pow_succ',Nat.mul_assoc]
  apply finish inv
  have p : 3^(2*e)%4=1 := by rw [pow_mul,Nat.pow_mod]; simp
  have a := congrArg (fun z : ℕ => z%4) out
  rw [pow_add,show 3^(d+1)*3^(2*e)*t=3^(2*e)*(3*(3^d*t)) by ring] at a
  change (8*w+5)%4=(3^(2*e)*(3*(3^d*t)))%4 at a
  rw [Nat.mul_mod (3^(2*e)),p,one_mul,Nat.mod_mod] at a
  omega

theorem seed {w d t s : ℕ} (out : 8*w+5=3^(d+2)*t) (start : w+1=3*s) :
    P (2^d*t-1) ↔ P s := by
  rw [shortcutLabel_two_pow_mul_sub_one inv]
  rw [pow_add,show 3^d*3^2*t=9*(3^d*t) by ring] at out
  obtain ⟨v,e⟩ : ∃ v, 2*w-1=9*v := ⟨(2*w-1)/9,by omega⟩
  rw [show 3^d*t-1=2^2*v by omega,shortcutLabel_two_pow_mul inv]
  exact odd_label inv (by omega) (by omega)

theorem carry {w s : ℕ} (n : ℕ) (start : w+1=3*s) (run : 8^n ∣ 5*w-1) :
    ∃ v u, v+1=3*u ∧ 8^n*(5*v-1)=3^n*(5*w-1) ∧
      (P w ↔ P v) ∧ (P s ↔ P u) := by
  induction n generalizing w s with
  | zero => exact ⟨w,s,start,by simp,Iff.rfl,Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ] at run
    obtain ⟨k,h⟩ := run
    rw [show 8^n*8*k=8*(8^n*k) by ring] at h
    obtain ⟨a,ha,hs⟩ : ∃ a, w=24*a+5 ∧ s=8*a+2 := ⟨w/24,by omega,by omega⟩
    have back : 5*(9*a+2)-1=3*(8^n*k) := by omega
    obtain ⟨v,u,c,r,l,p⟩ := ih (w:=9*a+2) (s:=3*a+1) (by omega)
      ⟨3*k,by rw [back];ring⟩
    refine ⟨v,u,c,?_,Iff.trans ?_ l,Iff.trans ?_ p⟩
    · rw [pow_succ,pow_succ,show 8^n*8*(5*v-1)=8*(8^n*(5*v-1)) by ring,r,back,h];ring
    · rw [ha, odd_label inv (x:=24*a+5) (y:=18*a*2+8) (by omega) (by omega),
        show 18*a*2+8=2^2*(9*a+2) by omega,shortcutLabel_two_pow_mul inv]
    · rw [hs,show 8*a+2=2*(4^1*a+1) by omega,double_label inv]
      exact cycle inv 1 a
#print axioms carry

theorem smaller {v u : ℕ} (rel : v+1=3*u) (_large : 1<v)
    (form : v%2=1 ∨ v%8=6) :
    ∃ z, 0<z ∧ 6*z≤v+1 ∧ (z*6=v+1 ∨ z*8=v+2) ∧
      ((P v ↔ P u) ↔ Q P z) := by
  rcases form with a|a
  · obtain ⟨z,hz⟩ : ∃ z, u=2*z := ⟨u/2,by omega⟩
    refine ⟨z,by omega,by omega,Or.inl (by omega),?_⟩
    rw [hz,double_label inv,odd_label inv (x:=v) (y:=9*z-1) a (by omega)]
    exact iff_comm
  · obtain ⟨z,hz⟩ : ∃ z, v+2=8*z := ⟨(v+2)/8,by omega⟩
    refine ⟨z,by omega,by omega,Or.inr (by omega),?_⟩
    rw [show v=2*(4*z-1) by omega,double_label inv,
        odd_label inv (x:=4*z-1) (y:=6*z-1) (by omega) (by omega),
        odd_label inv (x:=6*z-1) (y:=9*z-1) (by omega) (by omega),
        odd_label inv (x:=u) (y:=4*z) (by omega) (by omega),
        show 4*z=2^2*z by omega,shortcutLabel_two_pow_mul inv]
    exact iff_comm

theorem transport {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (high : 6≤b) (enough : 87*3^b ≤ 2^(h+3)*2^b)
    {n : ℕ} (chain : 8^n ∣ 5*w-1) :
    ∃ v u, v+1=3*u ∧ 8^n*(5*v-1)=3^n*(5*w-1) ∧
      (P u ↔ P 1) ∧ (Q P (b9 j) ↔ (P v ↔ P u)) := by
  have ht : 8*w+5=3^(2*h+1+1+2)*t := by
    rw [out,pow_add,pow_add,pow_add,pow_mul];ring
  have dv : 64 ∣ 48341+59049*j := by
    rw [scale];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) q
  have tp : 0<t := by by_contra! he; rw [show t=0 by omega,mul_zero] at entry;omega
  have pos : 0<2^(2*h+1)*t-1 := by
    have hp : 0<2^(2*h)*t := by positivity
    rw [pow_succ',Nat.mul_assoc];omega
  obtain ⟨s,hs⟩ : ∃ s, w+1=3*s := ⟨(w+1)/3,by clear * - out;omega⟩
  obtain ⟨v,u,hu,eq,l,r⟩ := carry inv n hs chain
  have one : P u ↔ P 1 := by
    rw [←r,←seed inv ht hs,half inv (e:=1) (d:=2*h+1) ht]
    exact interval inv paid pos (budget (e:=3) scale run entry (by omega) enough)
  refine ⟨v,u,hu,eq,one,?_⟩
  rw [first_arm inv scale run,left inv entry out,l,B09ArbitraryClock.six_right inv paid dv,one]

theorem cheap {j b q h g a w k u : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*a)) (out : 8*w+5=81*(9^h*a))
    (high : 6≤b) (enough : 87*3^b ≤ 2^(h+1)*2^b)
    (suffix : w+1=2^k*u) (res : 3^k*u%4=3) : Q P (b9 j) := by
  have ht : 8*w+5=3^(2*h+3+1)*a := by
    rw [out,pow_add,pow_add,pow_mul];ring
  have div : 64 ∣ 48341+59049*j := by
    rw [scale];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) q
  have ha : 0<a := by by_contra! he; rw [show a=0 by omega,mul_zero] at entry;omega
  have pos : 0<2^(2*h+3)*a-1 := by
    rw [pow_add]
    have hp : 0<2^(2*h)*a := by positivity
    rw [show 2^(2*h)*2^3*a=8*(2^(2*h)*a) by ring];omega
  rw [first_arm inv scale run,left inv entry out,hit inv ht suffix res,half inv (e:=0) (d:=2*h+3) ht]
  exact (interval inv paid pos (budget (e:=1) scale run entry (by omega) enough)).trans
    (B09ArbitraryClock.six_right inv paid div).symm
#print axioms cheap
#print axioms transport
#print axioms smaller

/-- When the third orbit is available, every output reduces to a
comparison at most half as large. Even outputs give adjacent pairs. -/
theorem reduce {v u : ℕ} (rel : v+1=3*u) :
    (∃ z, 0<z ∧ 6*z=v+1 ∧ ((P v ↔ P u) ↔ Q P z)) ∨
    (∃ z, 0<z ∧ 2*z=v ∧ ((P v ↔ P u) ↔ A P z)) := by
  rcases show v%2=1 ∨ v%2=0 by omega with odd|even
  · obtain ⟨z,hz⟩ : ∃ z, u=2*z := ⟨u/2,by omega⟩
    left
    refine ⟨z,by omega,by omega,?_⟩
    rw [hz,double_label inv,odd_label inv (x:=v) (y:=9*z-1) odd (by omega)]
    exact iff_comm
  · obtain ⟨z,hz⟩ : ∃ z, v=2*z := ⟨v/2,by omega⟩
    right
    refine ⟨z,by omega,hz.symm,?_⟩
    rw [hz,double_label inv,odd_label inv (x:=u) (y:=z+1) (by omega) (by omega)]
    rfl

theorem endpoint {j b q h g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (high : 6≤b) (enough : 87*3^b ≤ 2^(h+3)*2^b)
    {n : ℕ} (chain : 8^n ∣ 5*w-1) :
    ∃ v z, 8^n*(5*v-1)=3^n*(5*w-1) ∧ 0<z ∧ 2*z≤v ∧ v≤w ∧
      ((6*z=v+1 ∧ (Q P (b9 j) ↔ Q P z)) ∨
       (2*z=v ∧ (Q P (b9 j) ↔ A P z))) := by
  obtain ⟨v,u,rel,e,_,equiv⟩ := transport inv paid scale run entry out high enough chain
  have le : v≤w := by
    have hh := Nat.mul_le_mul_right (5*w-1) (Nat.pow_le_pow_left (show 3≤8 by decide) n)
    rw [←e] at hh
    have aux := le_of_mul_le_mul_left hh (show 0<8^n by positivity)
    clear * - aux rel
    omega
  rcases reduce inv rel with ⟨z,p,f,hz⟩|⟨z,p,f,hz⟩
  · exact ⟨v,z,e,p,by clear * - p f;omega,le,Or.inl ⟨f,equiv.trans hz⟩⟩
  · exact ⟨v,z,e,p,f.le,le,Or.inr ⟨f,equiv.trans hz⟩⟩

#print axioms endpoint
end CollatzConjecture.B09Carried
