import Collatz.Community.Ledger.PairedPhase

/-!
# Direct B preimages above the terminal value

For fixed trit depth a one clock, independent of the unit residue, works
on an entire deeper progression in each unit class. No point of the
exhibited path drops below the target. A multiple of three has no
positive-length B preimage at all.
-/
namespace CollatzConjecture.PairedInverse
open PairedOrbitCover PairedPhase PairedOrbitTurns Function
-- Elementary trit lifting from PairedOrbitProgressions in PairedOrbitTurns.
private theorem linear (x d : ℕ) (p : d%3≠0) (a : ℕ) :
    ∃ l : ℕ, 3^a ∣ x+d*l := by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨l,y,r⟩ := ih
    have extra : ∃ t : ℕ, 3 ∣ y+d*t := by
      by_cases f : y%3=0
      · exact ⟨0,by omega⟩
      by_cases g : (y+d)%3=0
      · exact ⟨1,by omega⟩
      refine ⟨2,Nat.dvd_of_mod_eq_zero ?_⟩
      by_cases i : y%3=1 <;> by_cases h : d%3=1 <;> omega
    obtain ⟨t,v,h⟩ := extra
    refine ⟨l+3^a*t,v,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,r,mul_left_comm d (3^a),← Nat.mul_add,h,pow_succ,
      Nat.mul_assoc]

private theorem unit (k v : ℕ) (u : v%3≠0) : (2^k*v)%3≠0 := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',Nat.mul_assoc]; omega


local notation "T" => shortcutStep
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
variable {x y z n k l b c : ℕ}

structure Path (b x y k : ℕ) : Prop where
  endpt : T^[k] x = y
  lower : ∀ i, i ≤ k → b ≤ T^[i] x

theorem Path.start (h : Path b x y k) : b ≤ x := h.lower 0 (Nat.zero_le _)
theorem Path.weaken (h : Path b x y k) (le : c ≤ b) : Path c x y k :=
  ⟨h.endpt,fun i e => le.trans (h.lower i e)⟩
theorem Path.append (h : Path b x y k) (g : Path b y z l) : Path b x z (l+k) := by
  refine ⟨by rw [iterate_add_apply,h.endpt,g.endpt],?_⟩
  intro i a
  by_cases d : i ≤ k
  · exact h.lower i d
  rw [show i=(i-k)+k by omega,iterate_add_apply,h.endpt]
  exact g.lower _ (by omega)

private theorem halves (d r : ℕ) : Path r (2^d*r) r d := by
  induction d with
  | zero => simp only [pow_zero,one_mul]; exact ⟨rfl,by intro i h; rw [show i=0 by omega]; exact le_rfl⟩
  | succ d ih =>
    have e : T (2^(d+1)*r)=2^d*r := by
      rw [pow_succ',Nat.mul_assoc,shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
      exact Nat.mul_div_cancel_left _ (by decide)
    refine ⟨by rw [iterate_succ_apply,e,ih.endpt],?_⟩
    rintro (_|i) a
    · exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [iterate_succ_apply,e]
    exact ih.lower _ (by omega)

private theorem digit (r : ℕ) (u : r%3≠0) :
    ∃ d z : ℕ, 1≤d ∧ d≤4 ∧ z%3≠0 ∧ 3*z+1=2^(d+1)*r := by
  have a : r%9=1 ∨ r%9=2 ∨ r%9=4 ∨ r%9=5 ∨ r%9=7 ∨ r%9=8 := by omega
  rcases a with a|a|a|a|a|a
  · exact ⟨1,(4*r)/3,by decide,by decide,by omega,by norm_num; omega⟩
  · exact ⟨2,(8*r)/3,by decide,by decide,by omega,by norm_num; omega⟩
  · exact ⟨1,(4*r)/3,by decide,by decide,by omega,by norm_num; omega⟩
  · exact ⟨2,(8*r)/3,by decide,by decide,by omega,by norm_num; omega⟩
  · exact ⟨3,(16*r)/3,by decide,by decide,by omega,by norm_num; omega⟩
  · exact ⟨4,(32*r)/3,by decide,by decide,by omega,by norm_num; omega⟩

private theorem odd_path {d : ℕ} (p : 1≤d) (e : 3*x+1=2^(d+1)*y) :
    Path y x y (d+1) := by
  have s := Nat.pow_le_pow_right (by decide : 0<2) p
  have a := Nat.mul_le_mul_right y s
  rw [pow_succ',Nat.mul_assoc] at e
  have eq : T x=2^d*y := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  refine ⟨by rw [iterate_succ_apply,eq,(halves d y).endpt],?_⟩
  rintro (_|i) h
  · rw [iterate_zero_apply]; omega
  rw [iterate_succ_apply,eq]
  exact (halves d y).lower _ (by omega)

private theorem branch (a r : ℕ) (u : r%3≠0) :
    ∃ k z : ℕ, k≤5*a ∧ ∀ t, Path (r+3^a*t) (z+2^k*t) (r+3^a*t) k := by
  induction a generalizing r with
  | zero =>
    refine ⟨0,r,le_rfl,fun t => ?_⟩
    simp only [pow_zero,one_mul]
    exact ⟨rfl,by intro i h; rw [show i=0 by omega]; exact le_rfl⟩
  | succ a ih =>
    obtain ⟨d,z,p,q,b,e⟩ := digit r u
    obtain ⟨k,v,c,h⟩ := ih z b
    refine ⟨d+1+k,v,by omega,?_⟩
    intro t
    have g : Path (r+3^(a+1)*t) (z+3^a*(2^(d+1)*t)) (r+3^(a+1)*t) (d+1) := by
      apply odd_path p
      rw [Nat.mul_add,Nat.add_right_comm,e,pow_succ' 3]; ring
    have path := ((h (2^(d+1)*t)).weaken g.start).append g
    rw [pow_add 2 (d+1) k,Nat.mul_comm (2^(d+1)),Nat.mul_assoc (2^k)]; exact path

private def K (a : ℕ) := 6+5*a

private theorem padded (a r : ℕ) (u : r%3≠0) :
    ∃ z, ∀ t, Path (r+3^a*t) (z+2^(K a)*t) (r+3^a*t) (K a) := by
  obtain ⟨k,z,c,h⟩ := branch a r u
  have e : K a=k+(K a-k) := by unfold K; omega
  refine ⟨2^(K a-k)*z,fun t => ?_⟩
  have f := ((halves (K a-k) _).weaken (h t).start).append (h t)
  rw [Nat.mul_add,←Nat.mul_assoc,←pow_add,Nat.add_comm (K a-k),←e] at f
  exact f

private theorem lap (w : ℕ) (o : 0<w) :
    Path (8*w-5) (8*w-5) (9*w-5) 3 := by
  have e : T (8*w-5)=12*w-7 := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have f : T (12*w-7)=18*w-10 := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have g : T (18*w-10)=9*w-5 := by simp only [shortcutStep, Nat.even_iff]; split <;> omega
  refine ⟨by rw [show (3:ℕ)=2+1 by rfl,iterate_succ_apply,e,iterate_succ_apply,f]; exact g,?_⟩
  intro i h
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> simp [iterate_succ_apply,e,f,g] <;> omega

private theorem laps (j w : ℕ) (o : 0<w) :
    Path (8^j*w-5) (8^j*w-5) (9^j*w-5) (3*j) := by
  induction j generalizing w with
  | zero =>
    simp only [pow_zero,one_mul,mul_zero]
    exact ⟨rfl,by intro i h; rw [show i=0 by omega]; exact le_rfl⟩
  | succ j ih =>
    have g := lap (8^j*w) (by positivity)
    have t := ih (9*w) (by omega)
    rw [Nat.mul_left_comm (8^j) 9,←Nat.mul_assoc (9^j) 9,←pow_succ] at t
    rw [pow_succ' 8,Nat.mul_assoc, Nat.mul_succ]
    exact g.append (t.weaken (by omega))

private def Cheap (a j : ℕ) := 2*(2^(K a)*8^j) ≤ 3*(3^a*9^j)
private theorem calibrate (a : ℕ) : ∃ j, 21≤j ∧ j≤21*a+33 ∧ Cheap a j ∧
    4*(3^a*9^j)<3*(2^(K a)*8^j) := by
  have init : ¬Cheap a 21 := by
    have h := Nat.mul_lt_mul_of_pos_right
      (show 3*9^21 < 2*2^6*8^21 by decide) (show 0<3^a by positivity)
    have d := Nat.pow_le_pow_left (show 3≤2^5 by decide) a
    unfold Cheap K
    rw [pow_add,pow_mul]
    apply not_le_of_gt
    calc
      _ = (3*9^21)*3^a := by ring
      _ < _ := h
      _ ≤ (2*2^6*8^21)*(2^5)^a := Nat.mul_le_mul_left _ d
      _ = _ := by ring
  have far : Cheap a (21*a+33) := by
    have h := Nat.mul_le_mul (show 2*2^6*8^33 ≤ 3*9^33 by decide)
      (Nat.pow_le_pow_left (show 2^5*8^21 ≤ 3*9^21 by decide) a)
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at h
    unfold Cheap K
    rw [pow_add,pow_add 8,pow_add 9]
    convert h using 1 <;> ring
  have exj : ∃ j, 21≤j ∧ Cheap a j := ⟨_,by omega,far⟩
  classical
  let j := Nat.find exj
  have e : 21≤j ∧ Cheap a j := Nat.find_spec exj
  refine ⟨j,e.1,Nat.find_min' exj ⟨by omega,far⟩,e.2,?_⟩
  have big : 21<j := lt_of_le_of_ne e.1 (by intro f; exact init (f.symm ▸ e.2))
  have prev : ¬Cheap a (j-1) := fun c => (Nat.find_min exj (show j-1<j by omega)) ⟨by omega,c⟩
  unfold Cheap at prev
  rw [show j=j-1+1 by omega,pow_succ 9,pow_succ 8,←Nat.mul_assoc (3^a),←Nat.mul_assoc (2^(K a))]
  omega

private theorem compare {a j z t r w : ℕ}
    (u : Cheap a j) (l : 4*(3^a*9^j)<3*(2^(K a)*8^j))
    (m : 3*(r+5)+5*(z+5)<t)
    (d : z+2^(K a)*t+5=9^j*w) :
    r+3^a*t < 8^j*w-5 ∧ 5*(8^j*w-5) < 9*(r+3^a*t) := by
  have rp := Nat.le_mul_of_pos_left t (show 0<3^a by positivity)
  have kp := Nat.le_mul_of_pos_left t (show 0<2^(K a) by positivity)
  have f : 3*(r+3^a*t+5) ≤ 4*(3^a*t) := by omega
  have g : 5*(9^j*w)<6*(2^(K a)*t) := by omega
  have h : 4*(9^j*(3^a*t)) < 3*(8^j*(2^(K a)*t)) := by
    convert Nat.mul_lt_mul_of_pos_right l (show 0<t by omega) using 1 <;> ring
  have e : 2*(8^j*(2^(K a)*t)) ≤ 3*(9^j*(3^a*t)) := by
    unfold Cheap at u
    convert Nat.mul_le_mul_right t u using 1 <;> ring
  constructor
  · have low : r+3^a*t+5<8^j*w := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3*9^j)
      calc
        _ = 9^j*(3*(r+3^a*t+5)) := by ring
        _ ≤ 9^j*(4*(3^a*t)) := Nat.mul_le_mul_left _ f
        _ = 4*(9^j*(3^a*t)) := by ring
        _ < _ := h
        _ ≤ 3*(8^j*(9^j*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    omega
  have high : 5*(8^j*w) < 9*(3^a*t) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=9^j)
    calc
      _ = 8^j*(5*(9^j*w)) := by ring
      _ < 8^j*(6*(2^(K a)*t)) := Nat.mul_lt_mul_of_pos_left g (by positivity)
      _ = 3*(2*(8^j*(2^(K a)*t))) := by ring
      _ ≤ 3*(3*(9^j*(3^a*t))) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  omega

/-- The same clock works in every unit class at a given depth.
The target progression has step 3^(a+2*j) and starts above any
prescribed N. Its source index has step 8^(j-21)*2^(6+5*a). -/
theorem uniform (a : ℕ) :
    ∃ j, 21≤j ∧ j≤21*a+33 ∧ ∀ r N : ℕ, r%3≠0 →
      ∃ x p, N<x ∧ 0<p ∧ 3^a ∣ x-r ∧ r≤x ∧ ∀ n : ℕ,
        let y := x+3^(a+2*j)*n
        let q := p+8^(j-21)*2^(6+5*a)*n
        Path y (B q) y (6+5*a+3*j) ∧ y<B q ∧ 5*B q<9*y := by
  obtain ⟨j,v,m,h,g⟩ := calibrate a
  refine ⟨j,v,m,?_⟩
  intro r N u
  obtain ⟨z,tree⟩ := padded a r u
  have b : 2^(K a)%3 ≠ 0 := by simpa using unit (K a) 1 (by decide)
  obtain ⟨l,w,d⟩ := linear (z+5) (2^(K a)) b (2*j)
  rw [pow_mul,show 3^2=9 by decide] at d
  let M := 3*(r+5)+5*(z+5)+N+1
  let t := l+9^j*M
  let W := w+2^(K a)*M
  have lot : M ≤ t := by unfold t; exact le_add_left (Nat.le_mul_of_pos_left _ (by positivity))
  have inc : 3*(r+5)+5*(z+5)<t := by unfold M at lot; omega
  have start : N<r+3^a*t := by
    have := Nat.le_mul_of_pos_left t (show 0<3^a by positivity)
    unfold M at lot; omega
  have pos : 0<W := by unfold W M; positivity
  refine ⟨r+3^a*t,8^(j-21)*W,start,by positivity,⟨t,by omega⟩,by omega,?_⟩
  intro n
  let t' := t + 9^j*n
  let w' := W + 2^(K a)*n
  have wp : 0<w' := by unfold w'; omega
  have l' : 3*(r+5)+5*(z+5)<t' := by unfold t'; omega
  have d' : z+2^(K a)*t'+5=9^j*w' := by
    unfold t' t w' W
    calc
      _ = z+5+2^(K a)*l+9^j*(2^(K a)*M+2^(K a)*n) := by ring
      _ = _ := by rw [d]; ring
  have c := compare h g l' d'
  have y : r+3^a*t+3^(a+2*j)*n=r+3^a*t' := by
    unfold t'
    rw [pow_add,pow_mul,show 3^2=9 by decide]; ring
  have e : B (8^(j-21)*W+8^(j-21)*2^(6+5*a)*n)=8^j*w'-5 := by
    unfold B w' K
    rw [Nat.mul_assoc (8^(j-21)) (2^(6+5*a)),
      ←Nat.mul_add,←Nat.mul_assoc,show 2^63=8^21 by decide,←pow_add,Nat.add_sub_of_le v]
  dsimp only
  rw [y,e]
  refine ⟨?_,c⟩
  have f := (laps j w' wp).weaken c.1.le
  rw [←d',Nat.add_sub_cancel] at f
  exact f.append (tree t')

theorem no_multiple {p i : ℕ} (hp : 0<p) (o : 0 < i) : T^[i] (B p)%3≠0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  clear o
  have step (y : ℕ) (a : y%3≠0 ∨ y%2=1) : T y%3≠0 := by
    intro h
    obtain ⟨v,e⟩ := Nat.dvd_of_mod_eq_zero h
    simp only [shortcutStep,Nat.even_iff] at e
    split at e <;> omega
  induction k with
  | zero => exact step _ (Or.inr (by unfold B; omega))
  | succ k ih =>
    rw [iterate_succ_apply']
    exact step _ (Or.inl ih)

theorem h_purchase {p i : ℕ} (o : 0<p) (h : T^[i] (B p)=x) (a : 5*B p < 9*x) :
    Hit x (x/2^40+1) := by
  refine .inr ⟨p,o,?_,0,i,h.symm⟩
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by decide)]
  unfold B at a
  omega

theorem j_purchase {p i v : ℕ} (o : 0<p) (h : T^[i] (B p)=C v) (a : 5*B p < 9*C v) :
    Hit (C v) (PairedGapTransfer.threshold v) := by
  have z := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (PairedGapTransfer.band v).1)
  refine .inr ⟨p,o,?_,0,i,h.symm⟩
  unfold B C at a
  unfold PairedGapTransfer.threshold
  omega

theorem layer_zero {p i : ℕ} (g : Live x) (f : Floor x x)
    (h : T^[i] (B p)=x) (a : 5*B p < 9*x) : depth (B p)=0 := by
  have life := g.transfer (show Same x (B p) from ⟨0,i,h.symm⟩)
  have c := (interval life).1
  have l : x ≤ base (B p) := by
    apply f _ (base_pos life)
    obtain ⟨k,d⟩ := into (B p)
    exact ⟨k,i+k,by rw [←h,iterate_add_apply,←iterate_add_apply,Nat.add_comm k i,
      iterate_add_apply,d]⟩
  by_contra! ne
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
    (show 1≤depth (B p) by omega)) l
  omega

#print axioms uniform
#print axioms no_multiple
#print axioms h_purchase
#print axioms j_purchase
#print axioms layer_zero
end CollatzConjecture.PairedInverse

/-!
# Simultaneously paying both orbit tests after one forward step

First take a prescribed ternary and binary class through a positive odd
index. Two clocks work for an entire subprogression, one for H and one
for J. Their lengths depend only on the number of prescribed trits.
All points on each B prefix remain above the meeting value.
-/
namespace CollatzConjecture.PairedInverse
open Function PairedOrbitCover PairedPhase PairedOrbitTurns PairedGapTransfer
local notation "T" => shortcutStep
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

private theorem linear2 (c h b : ℕ) : ∃ t w : ℕ, c+3^h*t=2^b*w := by
  induction b with
  | zero => exact ⟨0,c,by simp⟩
  | succ b ih =>
    obtain ⟨t,w,e⟩ := ih
    obtain ⟨k,dk⟩ := (show Odd 3 from ⟨1,rfl⟩).pow (n:=h)
    by_cases d : w%2=0
    · exact ⟨t,w/2,by rw [e,pow_succ,Nat.mul_assoc,show 2*(w/2)=w by omega]⟩
    refine ⟨t+2^b,(w+3^h)/2,?_⟩
    rw [Nat.mul_add,←Nat.add_assoc,e,pow_succ,Nat.mul_assoc,
      show 2*((w+3^h)/2)=w+3^h by omega]
    ring

def Entry (L x : ℕ) := ∃ p, 0<p ∧ Path (T x) (B p) (T x) L ∧
    T x<B p ∧ 5*B p<9*T x

private theorem lift (a : ℕ) :
    ∃ j, 21≤j ∧ j≤21*a+33 ∧
      ∀ (F : ℕ → ℕ) (r b : ℕ), r%3≠0 →
        (∀ u, T (F u)=r+3^a*2^b*u) → ∀ N : ℕ,
        ∃ w>N, ∀ n : ℕ, Entry (6+5*a+3*j) (F (w+3^(2*j)*n)) := by
  obtain ⟨j,p,l,g⟩ := uniform a
  refine ⟨j,p,l,?_⟩
  intro F r b U f N
  obtain ⟨x,q,_,o,⟨c,e⟩,u,h⟩ := g r 0 U
  obtain ⟨t,w,d⟩ := linear2 c (2*j) b
  have y : x=r+3^a*c := by omega
  refine ⟨w+3^(2*j)*(N+1),?_,?_⟩
  · have := Nat.le_mul_of_pos_left (N+1) (show 0<3^(2*j) by positivity)
    omega
  intro n
  let m := t+2^b*(N+1+n)
  have E : T (F (w+3^(2*j)*(N+1)+3^(2*j)*n)) = x+3^(a+2*j)*m := by
    rw [f,y,pow_add 3 a]
    unfold m
    calc
      _ = r+3^a*(2^b*w) + 3^a*3^(2*j)*(2^b*(N+1+n)) := by ring
      _ = _ := by rw [←d]; ring
  obtain ⟨A,B,C⟩ := h m
  refine ⟨q+8^(j-21)*2^(6+5*a)*m,by positivity,?_⟩
  rw [E]
  exact ⟨A,B,C⟩

private theorem odd_step {x : ℕ} (o : x%2=1) : 2*T x=3*x+1 := by
  simp only [shortcutStep,Nat.even_iff]; split <;> omega

private theorem right_step {x : ℕ} (p : 0<x) : T (C x) + 25 = 3*2^66*x := by
  have := odd_step (x:=C x) (by unfold C; omega)
  unfold C at *
  omega

private theorem trit {x : ℕ} (o : x%2=1) : T x%3≠0 := by
  have := odd_step o
  omega

private theorem right_affine {x : ℕ} (p : 0<x) (a b u : ℕ) :
    T (C (x+3^a*2^b*u)) = T (C x)+3^(a+1)*2^(b+66)*u := by
  have y := right_step (show 0<x+3^a*2^b*u by omega)
  have z := right_step p
  apply Nat.add_right_cancel (m:=25)
  rw [y,Nat.add_right_comm,z,pow_succ,pow_add 2 b 66]
  ring

theorem every_J (a : ℕ) :
    ∃ j, 21≤j ∧ j≤21*(a+1)+33 ∧ ∀ v b N : ℕ, 0<v →
      ∃ w>N, ∀ n : ℕ,
        Entry (6+5*(a+1)+3*j) (C (v+3^a*2^b*(w+3^(2*j)*n))) := by
  obtain ⟨j,p,m,h⟩ := lift (a+1)
  refine ⟨j,p,m,?_⟩
  intro v b N o
  exact h (fun u => C (v+3^a*2^b*u)) (T (C v)) (b+66)
    (trit (by unfold C; omega)) (right_affine o a b) N

private theorem left_affine {x : ℕ} (o : x%2=1) (a b u : ℕ) :
    T (x+3^a*2^(b+1)*u) = T x+3^(a+1)*2^b*u := by
  have odd : (x+3^a*2^(b+1)*u)%2=1 := by
    rw [pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm (2^b) 2, Nat.mul_left_comm (3^a) 2]
    omega
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [odd_step odd,Nat.mul_add 2,odd_step o,pow_succ 2 b,pow_succ 3 a]
  ring

theorem both (a : ℕ) :
    ∃ j l, 21≤j ∧ j≤21*(a+1)+33 ∧ 21≤l ∧ l≤21*(a+2*j+1)+33 ∧
      ∀ x b N : ℕ, x%2=1 → ∃ w>N, ∀ n : ℕ,
        let y := x+3^a*2^(b+1)*(w+3^(2*j+2*l)*n)
        Entry (6+5*(a+1)+3*j) y ∧ Entry (6+5*(a+2*j+1)+3*l) (C y) := by
  obtain ⟨j,p,m,h⟩ := lift (a+1)
  obtain ⟨l,t,c,g⟩ := every_J (a+2*j)
  refine ⟨j,l,p,m,t,c,?_⟩
  intro x b N o
  obtain ⟨w,d,e⟩ := h (fun u => x+3^a*2^(b+1)*u) (T x) b
    (trit o) (left_affine o a b) N
  obtain ⟨v,_,f⟩ := g (x+3^a*2^(b+1)*w) (b+1) 0 (by omega)
  refine ⟨w+3^(2*j)*v,by omega,?_⟩
  intro n
  dsimp only
  constructor
  · convert e (v+3^(2*l)*n) using 1
    rw [pow_add 3 (2*j) (2*l)]; ring
  convert f n using 2
  rw [pow_add 3 a (2*j),pow_add 3 (2*j) (2*l)]
  ring

variable {x v L : ℕ}
theorem Entry.ordinary (e : Entry L x) : Hit x (x/2^40+1) := by
  obtain ⟨p,o,f,_,a⟩ := e
  have y : T x≤2*x := by unfold shortcutStep; split <;> omega
  refine .inr ⟨p,o,?_,1,L,f.endpt.symm⟩
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by decide)]
  unfold B at a
  omega

theorem Entry.right (e : Entry L (C v)) : Hit (C v) (threshold v) := by
  obtain ⟨p,o,f,_,a⟩ := e
  have z := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (PairedGapTransfer.band v).1)
  have y : T (C v) ≤ 2*C v := by unfold shortcutStep; split <;> omega
  refine .inr ⟨p,o,?_,1,L,f.endpt.symm⟩
  unfold C at y
  unfold B C at a
  unfold threshold
  omega

private theorem earlier {p Q : ℕ} (life : Live x) (fl : Floor x Q)
    (h : T^[L] (B p)=T x) : Q ≤ base (B p) := by
  have g := life.transfer (show Same x (B p) from ⟨1,L,h.symm⟩)
  apply fl _ (base_pos g)
  obtain ⟨k,d⟩ := into (B p)
  exact ⟨k+1,L+k,by rw [iterate_succ_apply,←h,←iterate_add_apply,Nat.add_comm k L,
    iterate_add_apply,d,←iterate_add_apply]⟩

theorem layer_H {p : ℕ} (g : Live x) (fl : Floor x x)
    (h : T^[L] (B p)=T x) (a : 5*B p<9*T x) : depth (B p) ≤ 1 := by
  have c := (interval (g.transfer (show Same x (B p) from ⟨1,L,h.symm⟩))).1
  have y : T x ≤ 2*x := by unfold shortcutStep; split <;> omega
  by_contra! ne
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
    (show 2≤depth (B p) by omega)) (earlier g fl h)
  omega

theorem layer_J {p : ℕ} (g : Live (C v)) (fl : Floor (C v) (2^40*threshold v))
    (h : T^[L] (B p)=T (C v)) (a : 5*B p<9*T (C v)) : depth (B p) ≤ 5 := by
  have c := (interval (g.transfer (show Same (C v) (B p) from ⟨1,L,h.symm⟩))).1
  have y : T (C v) ≤ 2*C v := by unfold shortcutStep; split <;> omega
  have z := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (PairedGapTransfer.band v).1)
  by_contra! ne
  have q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
    (show 6≤depth (B p) by omega)) (earlier g fl h)
  unfold C at y a
  unfold threshold at q
  omega

#print axioms every_J
#print axioms both
#print axioms Entry.ordinary
#print axioms Entry.right
#print axioms layer_H
#print axioms layer_J
end CollatzConjecture.PairedInverse
