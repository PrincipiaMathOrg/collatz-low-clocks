import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

/-! # Transporting low odd-cost receivers through a guarded crest

Support for the first affordable contact obstruction on m-f3191c395625, at
OneFamilyChainEndToEnd.StepOnS. `Back z a t y` reads an actual path from y to z
backwards, counting a odds and t evens. `of_iter` and `to_iter` tie it to
shortcutStep. `transport` reduces a meeting after a guarded crest C to a
possibly scaled target at C. No unconditional comparison on S is claimed.
The proof keeps the signed projection at -1 and tests a cleared offset to
exclude discounted scales. The inverse odd clock is allowed to grow.
-/
namespace CollatzConjecture.SparsePostCrestTransport


inductive Code : ℕ → ℕ → ℕ → Prop
| nil : Code 0 0 0
| H {b e p : ℕ} (w : Code b e p) : Code b (e+1) (p+2^(b+e))
| O {b e p : ℕ} (w : Code b e p) : Code (b+1) e (3*p)

theorem code_bound {b e p : ℕ} (w : Code b e p) : p + 3^b ≤ 2^e*3^b := by
  induction w with
  | nil => decide
  | @H b e p w ih =>
    have z : 2^b ≤ (3:ℕ)^b := Nat.pow_le_pow_left (by decide) _
    rw [pow_add, pow_succ]
    nlinarith [Nat.mul_le_mul_right (2^e) z]
  | O w ih => rw [pow_succ]; nlinarith

theorem odd_offset {b e p : ℕ} (w : Code b e p) (odd : p%2=1) : 3^b ≤ p := by
  induction w with
  | nil => omega
  | @H b e p w ih =>
    by_cases zero : b+e=0
    · have : b=0 := by omega
      rw [zero,this]; simp
    have dv : 2 ∣ (2:ℕ)^(b+e) := dvd_pow_self _ zero
    have h := ih (by omega)
    exact h.trans (Nat.le_add_right _ _)
  | O w ih => rw [pow_succ]; have := ih (by omega); omega

inductive Back : ℤ → ℕ → ℕ → ℤ → Prop
| nil (x : ℤ) : Back x 0 0 x
| D {x z : ℤ} {o e : ℕ} (rest : Back (2*x) o e z) : Back x o (e+1) z
| I {x y z : ℤ} {o e : ℕ} (branch : 3*y+1=2*x) (rest : Back y o e z) : Back x (o+1) e z

/-- A multiple of 3^o lifts through any signed inverse prefix using o odds. -/
theorem shadow {x z : ℤ} {o e : ℕ} (path : Back x o e z) (m : ℤ) :
    Back (x-3^o*m) o e (z-2^(o+e)*m) := by
  induction path generalizing m with
  | nil x => simp; exact Back.nil _
  | @D x z o e rest ih =>
    apply Back.D
    convert ih (2*m) using 1 <;> ring
  | @I x y z o e h rest ih =>
    apply Back.I (y := y-3^o*(2*m))
    · rw [pow_succ]; linarith
    · rw [show o+1+e=o+e+1 by omega, pow_succ]
      convert ih (2*m) using 1; ring

theorem zero_back {x z : ℤ} {o e : ℕ} (path : Back x o e z) (hx : x=0) : o=0 := by
  induction path with
  | nil x => rfl
  | D rest ih => exact ih (by omega)
  | I h rest ih => omega

theorem positive_back {x z : ℤ} {o e : ℕ} (path : Back x o e z) (hx : 1 ≤ x) :
    1 ≤ z ∧ z * 3^o ≤ x * 2^(o+e) := by
  induction path with
  | nil x => simp [hx]
  | @D x z o e rest ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    refine ⟨p, ?_⟩
    rw [← Nat.add_assoc, pow_succ]; nlinarith
  | @I x y z o e br rest ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    refine ⟨p, ?_⟩
    rw [show o+1+e=o+e+1 by omega, pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show 3*y ≤ 2*x by omega) (show 0 ≤ (2:ℤ)^(o+e) by positivity)]

theorem negative_back {x z : ℤ} {o e : ℕ} (path : Back x o e z) (hx : x ≤ -2) :
    z ≤ -2 ∧ (-z)*4^o ≤ (-x)*2^e*3^o := by
  induction path with
  | nil x => simp [hx]
  | @D x z o e rest ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    refine ⟨p, ?_⟩; rw [pow_succ]; nlinarith
  | @I x y z o e br rest ih =>
    obtain ⟨p,h⟩ := ih (by omega)
    refine ⟨p, ?_⟩; rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show 4*(-y) ≤ 3*(-x) by omega)
      (show 0 ≤ (2:ℤ)^e*3^o by positivity)]

/-- Normalized offset guard excludes all discounted regradings at the projected loop. -/
theorem guard {b u f p q : ℕ} (w : Code u f q) (hp : p%2=1)
    (small : p < 3*3^b) (same : p=q) : u ≤ b := by
  subst q
  have lo := odd_offset w hp
  by_contra! bad
  have h := Nat.pow_le_pow_right (n:=3) (by decide) (show b+1 ≤ u by omega)
  rw [pow_succ] at h; omega

private theorem ratio43 {r t : ℕ} (h : (4:ℤ)^r ≤ 2^t*3^r) : 2*r ≤ 5*t := by
  have ht : (2:ℤ)^(2*r) * 3^(5*r) ≤ 2^(5*t)*3^(5*r) := calc
    _ = ((2:ℤ)^2*3^5)^r := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ ((4:ℤ)^5)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((4:ℤ)^r)^5 := by rw [← pow_mul, mul_comm 5, pow_mul]
    _ ≤ ((2:ℤ)^t*3^r)^5 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t, mul_comm r]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp ((le_of_mul_le_mul_right ht (by positivity)))

private theorem ratio32 {j t : ℕ} (h : (3:ℤ)^j ≤ 2^(t+j)) : j ≤ 2*t := by
  have ht : (2:ℤ)^(3*j) ≤ 2^((t+j)*2) := calc
    _ = ((2:ℤ)^3)^j := by rw [pow_mul]
    _ ≤ ((3:ℤ)^2)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((3:ℤ)^j)^2 := by rw [← pow_mul, mul_comm 2, pow_mul]
    _ ≤ ((2:ℤ)^(t+j))^2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [pow_mul]
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp ht
  omega

private theorem negative_cost {r v E t : ℕ} {z z' : ℤ} (path : Back z r E z')
    (ze : z ≤ -2) (zm : -z ≤ 2^v) (ev : E+v ≤ t) : 2*r ≤ 5*t := by
  obtain ⟨neg,wt⟩ := negative_back path ze
  apply ratio43
  calc
    (4:ℤ)^r ≤ -z' * 4^r := le_mul_of_one_le_left (by positivity) (by omega)
    _ ≤ -z * 2^E * 3^r := wt
    _ ≤ (2:ℤ)^v * 2^E * 3^r := by gcongr
    _ = (2:ℤ)^(v+E)*3^r := by rw [pow_add]
    _ ≤ (2:ℤ)^t * 3^r := by
      rw [Nat.add_comm v E]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ev) (by positivity)

private theorem positive_cost {r v E t e b u : ℕ} {z z' : ℤ} (path : Back z r E z')
    (ze : 1 ≤ z) (zm : z*3^u ≤ 2^e*3^b) (ev : E+v ≤ t)
    (sz : u+v=b+e) (rb : b ≤ r+u) : r+u ≤ b+2*t := by
  obtain ⟨pos,wt⟩ := positive_back path ze
  let j := r+u-b
  have jj : r+u=j+b := by dsimp [j]; omega
  have big : (3:ℤ)^j * 3^b ≤ 2^(t+j)*3^b := calc
    _ = (3:ℤ)^r * 3^u := by rw [← pow_add, ← pow_add, jj]
    _ ≤ z' * 3^r * 3^u := by gcongr; exact le_mul_of_one_le_left (by positivity) pos
    _ ≤ z * 2^(r+E) * 3^u := by gcongr
    _ = z * 3^u * 2^(r+E) := by ring
    _ ≤ (2:ℤ)^e * 3^b * 2^(r+E) := by gcongr
    _ = (2:ℤ)^(e+(r+E)) * 3^b := by rw [pow_add]; ring
    _ ≤ (2:ℤ)^(t+j)*3^b := by
      have hle : e + (r+E) ≤ t+j := by omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (by positivity)
  have := ratio32 (le_of_mul_le_mul_right big (by positivity))
  omega

/-- At the seam, a backward prefix is supplied on the actual integer x. Only
    the signature of the two suffixes, height inequality and the split counts
    are needed. The conclusion isolates the nonnegative regrading or forces
    both of the claimed delays. -/
theorem dichotomy {b e p u v q a t h L R E : ℕ} {x y m : ℤ}
    (buyer : Code b e p) (recvr : Code u v q) (sz : u+v=b+e)
    (odd : p%2=1) (small : p < 3*3^b) (wide : 8*e ≤ L) (long : 0 < L)
    (height : b+L+h+t ≤ a+1+2*e) (hh : 1 ≤ h)
    (len : R+u=min a (L+b)) (ev : E+v ≤ t) (path : Back x R E y)
    (seam : 3^u*(x-3^R*m+1)+(q:ℤ)=p) :
    (x-3^R*m = -1 ∧ u ≤ b) ∨
    (10*(h+3+L+b)+L ≤ 10*(a+4) ∧ 40*(h+5+L+(b+e))+13*L ≤ 40*(a+t+6)) := by
  have lift := shadow path m
  let z := x-3^R*m
  change Back z R E _ at lift
  change 3^u*(z+1)+(q:ℤ)=p at seam
  by_cases loop : z = -1
  · left; refine ⟨loop,guard recvr odd small ?_⟩
    simp [loop] at seam; omega
  right
  have rr : 0 < R := by omega
  have zer : z ≠ 0 := fun he => (Nat.ne_of_gt rr) (zero_back lift he)
  have bound : 2*R ≤ 5*t ∨ R+u ≤ b+2*t := by
    by_cases neg : z ≤ -2
    · left
      have qb : (q:ℤ)+3^u ≤ 2^v*3^u := by exact_mod_cast code_bound recvr
      have zm : -z ≤ 2^v := by
        refine le_of_mul_le_mul_right ?_ (show (0:ℤ) < 3^u by positivity)
        linarith [show (0:ℤ) ≤ p by positivity]
      exact negative_cost lift neg zm ev
    · right
      have pb : (p:ℤ)+3^b ≤ 2^e*3^b := by exact_mod_cast code_bound buyer
      have zm : z*3^u ≤ 2^e*3^b := by
        linarith [show (0:ℤ) ≤ q by positivity, show (0:ℤ) ≤ 3^b by positivity,
          show (0:ℤ) ≤ 3^u by positivity]
      exact positive_cost lift (by omega) zm ev sz (by omega)
  have enough : 2*e ≤ t := by omega
  have full : R+u=L+b := by omega
  have cost : 2*(L-e) ≤ 5*t := by omega
  constructor <;> omega

#print axioms dichotomy

#print axioms code_bound
#print axioms shadow
#print axioms guard
#print axioms positive_back
#print axioms negative_back

/-! A Back path is also a genuine forward path, with separate counts.
    The next lemmas remove the split and signed path hypotheses of dichotomy. -/
open Function

theorem of_iter (n y : ℕ) : ∃ a t, a+t=n ∧ Back (shortcutStep^[n] y) a t y := by
  induction n with
  | zero => exact ⟨0,0,rfl,Back.nil _⟩
  | succ n ih =>
    obtain ⟨a,t,sz,h⟩ := ih
    rw [iterate_succ_apply']
    simp only [shortcutStep, Nat.even_iff]
    split
    · refine ⟨a,t+1,by omega,Back.D ?_⟩
      convert h using 1; omega
    · exact ⟨a+1,t,by omega,Back.I (by omega) h⟩

theorem to_iter {x y : ℤ} {a t : ℕ} (w : Back x a t y) (hy : 0 < y) :
    0 < x ∧ (shortcutStep^[a+t] y.toNat : ℤ) = x := by
  induction w with
  | nil => simp [hy,Int.toNat_of_nonneg (le_of_lt hy)]
  | @D x z a t rest ih =>
    obtain ⟨_,h⟩ := ih hy
    rw [← Nat.add_assoc,iterate_succ_apply']
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega
  | @I x y z a t br rest ih =>
    obtain ⟨_,h⟩ := ih hy
    rw [show a+1+t=a+t+1 by omega,iterate_succ_apply']
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega

theorem code_of_back {x y : ℤ} {a t : ℕ} (w : Back x a t y) :
    ∃ p, Code a t p ∧ (2:ℤ)^(a+t)*(x+1) = 3^a*(y+1)+(p:ℤ) := by
  induction w with
  | nil x => exact ⟨0,Code.nil,by simp⟩
  | @D x z a t path ih =>
    obtain ⟨p,h,eq⟩ := ih
    refine ⟨_,Code.H h,?_⟩
    rw [← Nat.add_assoc,pow_succ]; push_cast; linarith
  | @I x y z a t br path ih =>
    obtain ⟨p,h,eq⟩ := ih
    refine ⟨_,Code.O h,?_⟩
    rw [show a+1+t=a+t+1 by omega,pow_succ,pow_succ]; push_cast
    linear_combination 3*eq - (2:ℤ)^(a+t)*br

private theorem cut {x y : ℤ} {a t : ℕ} (w : Back x a t y) {n : ℕ} (le : n ≤ a+t) :
    ∃ z u v c f, u+v=n ∧ u+c=a ∧ v+f=t ∧ Back x u v z ∧ Back z c f y := by
  induction w generalizing n with
  | nil x => exact ⟨x,0,0,0,0,by omega,rfl,rfl,Back.nil _,Back.nil _⟩
  | @D x y a t rest ih =>
    cases n with
    | zero => exact ⟨x,0,0,a,t+1,rfl,by omega,by omega,Back.nil _,Back.D rest⟩
    | succ k =>
      obtain ⟨z,u,v,c,f,sz,eo,ee,r,s⟩ := ih (n:=k) (by omega)
      exact ⟨z,u,v+1,c,f,by omega,by omega,by omega,Back.D r,s⟩
  | @I x x' y a t br rest ih =>
    cases n with
    | zero => exact ⟨x,0,0,a+1,t,rfl,by omega,by omega,Back.nil _,Back.I br rest⟩
    | succ k =>
      obtain ⟨z,u,v,c,f,sz,eo,ee,r,s⟩ := ih (n:=k) (by omega)
      exact ⟨z,u+1,v,c,f,by omega,by omega,by omega,Back.I br r,s⟩

private theorem truncate {x y : ℤ} {a t : ℕ} (w : Back x a t y) {r : ℕ} (le : r ≤ a) :
    ∃ z e, e ≤ t ∧ Back x r e z := by
  induction w generalizing r with
  | nil x =>
    have : r=0 := by omega
    subst r
    exact ⟨x,0,by omega,Back.nil _⟩
  | D rest ih =>
    obtain ⟨z,e,ev,pr⟩ := ih le
    exact ⟨z,e+1,by omega,Back.D pr⟩
  | @I x x' y a t br rest ih =>
    cases r with
    | zero => exact ⟨x,0,by omega,Back.nil _⟩
    | succ k =>
      obtain ⟨z,e,ev,pr⟩ := ih (r:=k) (by omega)
      exact ⟨z,e,ev,Back.I br pr⟩

private theorem bounds {x y : ℤ} {a t : ℕ} (w : Back x a t y) (hy : 0 < y) :
    0 < x ∧ (3/2:ℚ)^t * (x+1:ℚ) ≤ (3/2:ℚ)^a * (y+1:ℚ) ∧
      (3/2:ℚ)^a * (y+1:ℚ) ≤ (3/2:ℚ)^(2*t) * (x+1:ℚ) := by
  induction w with
  | nil x => simp [hy]
  | @D x z a t rest ih =>
    obtain ⟨p,u,l⟩ := ih hy
    push_cast at u l
    have hx : (1:ℚ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    refine ⟨by omega,?_,?_⟩
    · refine le_trans ?_ u
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hx (show (0:ℚ) ≤ (3/2:ℚ)^t by positivity)]
    · refine le_trans l ?_
      rw [show 2*(t+1)=2*t+2 by omega,pow_add]
      nlinarith [mul_le_mul_of_nonneg_left (show (2:ℚ)*x+1 ≤ (3/2:ℚ)^2*(x+1) by linarith)
        (show (0:ℚ) ≤ (3/2:ℚ)^(2*t) by positivity)]
  | @I x y z a t br rest ih =>
    obtain ⟨p,u,l⟩ := ih hy
    have bq : (x+1:ℚ) = (3/2:ℚ)*(y+1:ℚ) := by
      have : 3*(y:ℚ)+1=2*(x:ℚ) := by exact_mod_cast br
      linarith
    refine ⟨by omega,?_,?_⟩ <;> rw [bq,pow_succ]
    · linarith
    · linarith

private theorem compare_height {C y z : ℤ} {L b e a t : ℕ}
    (buyer : Back z b e C) (rcv : Back z a t y) (cy : 0 < C) (py : 0 < y)
    (tall : (3/2:ℚ)^L * (y+1:ℚ) < (3/2:ℚ)*(C+1:ℚ)) :
    b+L+t ≤ a+2*e := by
  have lo := (bounds buyer cy).2.2
  have hi := (bounds rcv py).2.1
  have pos : 0 < (y+1:ℚ) := by exact_mod_cast (show 0 < y+1 by omega)
  have h : (3/2:ℚ)^(b+L+t)*(y+1:ℚ) < (3/2:ℚ)^(a+2*e+1)*(y+1:ℚ) := calc
    _ = (3/2:ℚ)^(b+t)*((3/2:ℚ)^L*(y+1:ℚ)) := by rw [show b+L+t=b+t+L by omega,pow_add]; ring
    _ < (3/2:ℚ)^(b+t)*((3/2:ℚ)*(C+1:ℚ)) := by gcongr
    _ = (3/2:ℚ)^(t+1)*((3/2:ℚ)^b*(C+1:ℚ)) := by rw [pow_add,pow_succ]; ring
    _ ≤ (3/2:ℚ)^(t+1)*((3/2:ℚ)^(2*e)*(z+1:ℚ)) := by gcongr
    _ = (3/2:ℚ)^(2*e+1)*((3/2:ℚ)^t*(z+1:ℚ)) := by rw [pow_succ,pow_succ]; ring
    _ ≤ (3/2:ℚ)^(2*e+1)*((3/2:ℚ)^a*(y+1:ℚ)) := by gcongr
    _ = _ := by rw [pow_succ,pow_succ,pow_add]; ring
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 3/2)).mp
    (lt_of_mul_lt_mul_right h pos.le)
  omega

/-- An actual meeting at a guarded suffix after a 3-adically deep crest forces an
    earlier scaled meeting at the same relative odd budget, with no bound on the
    receiver clock. Here b+e is the suffix length; M is the allowed excess over
    L+1+b. The endpoint at the earlier meeting is 3^d*(C+1)-1. -/
theorem transport {C y z m : ℤ} {L b e a t M p : ℕ}
    (buyer : Back z b e C) (rcv : Back z a t y) (cy : 0 < C) (py : 0 < y)
    (crest : C+1=3^L*m) (tall : (3/2:ℚ)^L*(y+1:ℚ) < (3/2:ℚ)*(C+1:ℚ))
    (offset : (2:ℤ)^(b+e)*(z+1)=3^b*(C+1)+(p:ℤ)) (odd : p%2=1) (small : p < 3*3^b)
    (wide : 8*e ≤ L) (margin : 10*(M+1) < L) (cheap : a ≤ L+1+b+M) :
    ∃ d c f, d ≤ b ∧ c ≤ L+1+d+M ∧ c+f+(b+e)=a+t ∧ Back (3^d*(C+1)-1) c f y := by
  have height := compare_height buyer rcv cy py tall
  obtain ⟨p',pb,eq⟩ := code_of_back buyer
  have : p'=p := by omega
  subst p'
  obtain ⟨x,u,v,c,f,sz,eo,ee,short,pre⟩ := cut rcv (n:=b+e) (by omega)
  obtain ⟨q,qb,eqs⟩ := code_of_back short
  rw [sz,offset] at eqs
  let R := min a (L+b) - u
  have len : R+u=min a (L+b) := by dsimp [R]; omega
  obtain ⟨y',E,ev,path⟩ := truncate pre (r:=R) (by omega)
  let m' := 3^(L+b-(R+u))*m
  have prod : (3:ℤ)^u*(3^R*m')=3^b*(C+1) := by
    dsimp [m']; rw [crest,← mul_assoc,← mul_assoc,← pow_add,← mul_assoc,← pow_add,← pow_add]
    rw [show u+R+(L+b-(R+u))=b+L by omega]
  have seam : 3^u*(x-3^R*m'+1)+(q:ℤ)=p := by linarith
  have main := dichotomy (h:=1) (a:=a) (t:=t) (R:=R) (m:=m') pb qb sz odd small wide (by omega) (by omega) (by omega)
    len (by omega) path seam
  rcases main with ⟨loop,ub⟩ | ⟨delay,_⟩
  · let d := b-u
    have du : u+d=b := by dsimp [d]; omega
    have hx : x=3^d*(C+1)-1 := by
      have eq1 : 3^u*(x+1)=(3:ℤ)^u*(3^d*(C+1)) := calc
        _ = 3^u*(3^R*m') := by rw [show x+1=3^R*m' by omega]
        _ = _ := by rw [prod,← mul_assoc,← pow_add,du]
      have := mul_left_cancel₀ (show (3:ℤ)^u ≠ 0 by positivity) eq1
      omega
    exact ⟨d,c,f,by omega,by omega,by omega,hx ▸ pre⟩
  · omega

#print axioms of_iter
#print axioms to_iter
#print axioms transport

end CollatzConjecture.SparsePostCrestTransport
