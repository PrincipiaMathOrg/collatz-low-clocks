import Collatz.Community.Ledger.Row314HeavyEscape
namespace CollatzConjecture.Row314ReverseTernary
open Function Row314HeavyWords
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

private theorem rotator (e : ℕ) :
    ∃ p v : ℕ, 2^p = 1+3^(e+1)*v ∧ v%3 = 1 := by
  induction e with
  | zero => exact ⟨2,1,rfl,rfl⟩
  | succ e ih =>
    obtain ⟨p,v,eq,hv⟩:=ih
    refine ⟨p*3,v+3^(e+1)*v^2+3^(2*e+1)*v^3,?_,?_⟩
    · rw [pow_mul,eq,show 2*e+1=e+e+1 by omega,pow_succ (3:ℕ) (e+1),
        pow_succ (3:ℕ) (e+e),pow_add,pow_succ];ring
    · rw [pow_succ,pow_succ (3:ℕ) (2*e)]
      simp [Nat.add_mod,Nat.mul_mod,hv]

private theorem advance {e p v x j : ℕ} (eq : 2^p=1+3^(e+1)*v)
    (hv : v%3=1) (hx : x+1=3^(e+1)*j) :
    2^p*x+1=3^(e+1)*(j+v*x) ∧ (j+v*x)%3=(j+2)%3 := by
  have hx' : x%3=2 := by rw [pow_succ,Nat.mul_right_comm] at hx;omega
  constructor
  · rw [eq];linear_combination hx
  · simp [Nat.add_mod,Nat.mul_mod,hx',hv]

theorem rotate {x : ℕ} (unit : ¬3 ∣ x) (e : ℕ) : ∃ t : ℕ, 3^(e+1) ∣ 2^t*x+1 := by
  induction e with
  | zero =>
    rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
    · exact ⟨1,by norm_num;omega⟩
    · exact ⟨0,by norm_num;omega⟩
  | succ e ih =>
    obtain ⟨t,j,hx⟩:=ih
    obtain ⟨p,v,eq,hv⟩:=rotator e
    obtain ⟨a,ha⟩:=advance eq hv hx
    obtain ⟨b,hb⟩:=advance eq hv a
    have finish {i h : ℕ} (val : 2^i*x+1=3^(e+1)*h) (mod : h%3=0) :
        3^(e+1+1) ∣ 2^i*x+1 := by
      rw [val,pow_succ (3:ℕ) (e+1)]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero mod)
    rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with h|h|h
    · exact ⟨t,finish hx h⟩
    · rw [←Nat.mul_assoc,←pow_add] at a
      exact ⟨p+t,finish a (by omega)⟩
    · rw [←Nat.mul_assoc,←pow_add,←Nat.mul_assoc,←pow_add] at b
      exact ⟨p+p+t,finish b (by omega)⟩

theorem refine_phase {a s : ℕ} (sp : 0<s) (unit : ¬3 ∣ a) :
    ∃ t : ℕ, ∀ d : ℕ, 0<d → ∃ r : ℕ, ∀ j : ℕ,
      3^d ∣ 2^t*(a+s*(r+3^d*j))+1 := by
  obtain ⟨e,u,hu,es⟩:=Nat.exists_eq_pow_mul_and_not_dvd sp.ne' 3 (by decide)
  obtain ⟨t,ht⟩:=rotate unit e
  obtain ⟨w,hw⟩:=(Nat.pow_dvd_pow 3 (Nat.le_succ e)).trans ht
  refine ⟨t,?_⟩
  intro d dp
  have cp : Nat.Coprime (2^t*u) (3^d) := by
    apply Nat.Coprime.pow_right
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).mul_left
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hu).symm
  have gt : 1 < 3^d := Nat.one_lt_pow dp.ne' (by decide)
  obtain ⟨z,_,hz⟩:=Nat.exists_mul_mod_eq_one_of_coprime cp gt
  let r := z*(3^d-w%3^d)
  have hz' : (2^t*u)*z ≡ 1 [MOD 3^d] := by unfold Nat.ModEq;rw [hz,Nat.mod_eq_of_lt gt]
  have red : 3^d ∣ w+2^t*u*r := by
    have mod := (hz'.mul_right (3^d-w%3^d)).add_left w
    rw [Nat.mul_assoc (2^t*u),one_mul] at mod
    apply (mod.dvd_iff (dvd_refl _)).mpr
    have sm := Nat.mod_lt w (by positivity : 0<3^d)
    have cut := Nat.mod_add_div w (3^d)
    exact ⟨w/3^d+1,by rw [Nat.mul_add,Nat.mul_one];omega⟩
  refine ⟨r,?_⟩
  intro j
  rw [show 2^t*(a+s*(r+3^d*j))+1=3^e*(w+2^t*u*r)+3^d*(2^t*s*j) by
    rw [es];linear_combination hw]
  exact dvd_add (dvd_mul_of_dvd_right red _) (dvd_mul_right ..)

/-- A positive reverse contact straight into the original value. -/
def Small (C x : ℕ) : Prop := ∃ y i, 0<y ∧ shortcutStep^[i] y=x ∧ C*y<x

theorem margin (C t : ℕ) : ∃ d : ℕ, 0 < d ∧ C*2^(t+1)*2^d < 3^d := by
  let g := C*2^(t+1)+1
  have gp : 0<g := Nat.succ_pos _
  have h : C*2^(t+1)<2^g := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  refine ⟨2*g,by omega,?_⟩
  calc
    _ < 2^g*2^(2*g) := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 8^g := by rw [pow_mul,←mul_pow];rfl
    _ ≤ 3^(2*g) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _

theorem contact {d t C x : ℕ} (dp : 0<d) (xp : 0<x) (fee : C*2^(t+1)*2^d < 3^d)
    (phase : 3^d ∣ 2^t*x+1) : Small C x := by
  obtain ⟨u,hu⟩:=phase
  have up : 0<u := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hu;omega)
  have high : 1 < 2^d*u :=
    (Nat.one_lt_pow dp.ne' (by decide : 1< (2:ℕ))).trans_le (Nat.le_mul_of_pos_right _ up)
  refine ⟨2^d*u-1,t+d,by omega,?_,?_⟩
  · rw [iterate_add_apply,(Row314HeavyEscape.ascent d u up).1,←hu,Nat.add_sub_cancel,
      Row314HeavyEscape.halve]
  have e : 3^d*u ≤ 2^(t+1)*x := by
    rw [←hu,pow_succ',Nat.mul_assoc]
    have pos : 0<2^t*x := by positivity
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
  calc
    _ ≤ 3^d*(C*(2^d*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    _ = C*2^d*(3^d*u) := by ring
    _ ≤ C*2^d*(2^(t+1)*x) := Nat.mul_le_mul_left _ e
    _ = C*2^(t+1)*2^d*x := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right fee xp

theorem single {a s : ℕ} (sp : 0<s) (unit : ¬3 ∣ a) (C : ℕ) :
    ∃ d r : ℕ, ∀ j, Small C (a+s*(r+3^d*j)) := by
  obtain ⟨t,ht⟩:=refine_phase sp unit
  obtain ⟨d,dp,fee⟩:=margin C t
  obtain ⟨r,hr⟩:=ht d dp
  exact ⟨d,r,fun j => contact dp (by omega) fee (hr j)⟩

abbrev Line := ℕ × ℕ
def eval (f : Line) (t : ℕ) := f.1+f.2*t

theorem common (fs : List Line) (C : ℕ)
    (ok : ∀ f∈fs, 0<f.2 ∧ ¬3 ∣ f.1) :
    ∃ m r : ℕ, ∀ z, ∀ f∈fs, Small C (eval f (r+3^m*z)) := by
  suffices h : ∀ a s : ℕ, 3 ∣ a → 3 ∣ s → 0<s →
      ∃ m r : ℕ, ∀ z, ∀ f∈fs, Small C (eval f (a+s*(r+3^m*z))) by
    obtain ⟨m,r,hits⟩:=h 0 3 (by decide) (by decide) (by decide)
    refine ⟨m+1,3*r,?_⟩
    intro z f hf
    simpa only [zero_add,Nat.mul_add,pow_succ' (3:ℕ) m,Nat.mul_assoc] using hits z f hf
  induction fs with
  | nil =>
    intro a s _ _ _
    exact ⟨0,0,by simp⟩
  | cons f fs ih =>
    intro a s ha hs sp
    obtain ⟨fp,fu⟩:=ok f (List.mem_cons_self ..)
    have unit : ¬3 ∣ f.1+f.2*a := by
      intro bad
      exact fu ((Nat.dvd_add_left (dvd_mul_of_dvd_right ha _)).mp bad)
    obtain ⟨d,r,first⟩:=single (Nat.mul_pos fp sp) unit C
    obtain ⟨m,b,tail⟩:=ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))
      (a+s*r) (s*3^d) (dvd_add ha (dvd_mul_of_dvd_left hs _))
        (dvd_mul_of_dvd_left hs _) (by positivity)
    refine ⟨d+m,r+3^d*b,?_⟩
    intro z g hg
    rcases List.mem_cons.mp hg with rfl|mem
    · unfold eval
      convert first (b+3^m*z) using 1
      rw [pow_add];ring
    · convert tail z g mem using 2
      rw [pow_add];ring

def PairSmall (C b : ℕ) : Prop :=
  ∃ x y i j, 0<x ∧ 0<y ∧ shortcutStep^[i] x=b ∧ shortcutStep^[j] y=9*b-1 ∧ C*max x y < b

theorem pair {a s : ℕ} (sp : 0<s) (unit : ¬3 ∣ a) (C : ℕ) :
    ∃ m r : ℕ, ∀ z, PairSmall C (a+s*(r+3^m*z)) := by
  let f : Line := (a,s)
  let g : Line := (9*a-1,9*s)
  have ap : 0<a := by omega
  obtain ⟨m,r,hits⟩:=common [f,g] (9*C) (by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl <;> simp only [f,g] <;> omega)
  refine ⟨m,r,?_⟩
  intro z
  let b := a+s*(r+3^m*z)
  have hi : eval g (r+3^m*z) = 9*b-1 := by
    simp only [g,eval,b,Nat.mul_add,Nat.mul_assoc];omega
  have lo : eval f (r+3^m*z) = b := rfl
  have u:=hits z f (by simp)
  have v:=hits z g (by simp)
  rw [lo] at u;rw [hi] at v
  obtain ⟨x,i,xp,xe,xf⟩:=u
  obtain ⟨y,j,yp,ye,yf⟩:=v
  refine ⟨x,y,i,j,xp,yp,xe,ye,?_⟩
  rw [Nat.mul_assoc] at xf yf
  change C*max x y<b
  rcases le_total x y with h|h
  · rw [max_eq_right h];omega
  · rw [max_eq_left h];omega

#print axioms rotate
#print axioms refine_phase
#print axioms single
#print axioms common
#print axioms pair
end CollatzConjecture.Row314ReverseTernary
