import Collatz.Ledger.HLCenterLink

/-!
# Independent pads on both sides of every change of slope

A records a gap one, B a gap two. Two finite changes of chart
suffice for arbitrary independent choices of both run lengths.
-/

namespace CollatzConjecture.HLCenter

open Function HLScopeScore

variable {x y v w z e n m k a b c d s P r t : ℕ}

/-- A constant gap for n successive odd departures.
Only the cleared equalities are needed. -/
def Run (e : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ w : ℕ, 2^e*w=3*x+1 ∧ Run e n w y

theorem Run.split (p : Run e (n+k) x y) :
    ∃ w, Run e n x w ∧ Run e k w y := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl,by simpa using p⟩
  | succ n ih =>
    rw [Nat.succ_add] at p
    obtain ⟨w,u,q⟩ := p
    obtain ⟨z,l,t⟩ := ih q
    exact ⟨z,⟨w,u,l⟩,t⟩

theorem Run.positive (p : Run e n x y) (px : 0 < x) : 0 < y := by
  induction n generalizing x with
  | zero => unfold Run at p; omega
  | succ n ih =>
    obtain ⟨w,u,q⟩ := p
    exact ih q (Nat.pos_of_mul_pos_left (by rw [u]; omega : 0<2^e*w))

theorem Run.opening (p : Run e n x y) (l : 0<e) (h : 0<n) : 0<x := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨w,u,_⟩ := p
    have v : 2 ∣ 3*x+1 := u ▸ dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') w
    omega

theorem Run.one (p : Run 1 n x y) : 2^n*(y+1)=3^n*(x+1) := by
  induction n generalizing x with
  | zero => unfold Run at p; simp [p]
  | succ n ih =>
    obtain ⟨w,u,q⟩ := p
    have t : 2*(w+1)=3*(x+1) := by omega
    rw [pow_succ',mul_assoc,ih q,pow_succ,mul_assoc,←t]
    ring

theorem Run.two (p : Run 2 n x y) : 4^n*y+3^n=3^n*x+4^n := by
  induction n generalizing x with
  | zero => unfold Run at p; simp [p]
  | succ n ih =>
    obtain ⟨w,u,q⟩ := p
    have t : 4*w=3*x+1 := by omega
    rw [pow_succ,pow_succ]
    nlinarith only [ih q,congrArg (fun l => 3^n*l) t]

def L (s P x : ℕ) := P*(x+1)-2^s
def R (s P x : ℕ) := P*x+2^s-P

theorem L_eq (big : 2^s < 2*P) (px : 0<x) :
    L s P x+2^s=P*(x+1) := by
  have h := Nat.mul_le_mul_left P (by omega : 2≤x+1)
  unfold L
  omega

theorem R_eq (small : P<2^s) : R s P x+P=P*x+2^s := by
  unfold R
  omega

theorem one_valid : Valid 1 1 1 := certify 1 (by decide) (by decide) (by decide)

theorem two_valid : Valid 2 1 1 := certify 1 (by decide) (by decide) (by decide)

theorem left_link (big : 2^s < 2*P)
    (step : 2^1*y=3*x+1) : Link s x y (L s P x) (L s P y) := by
  have px : 0 < x := by omega
  have py : 0 < y := by omega
  apply link (by decide : 0<1) (one_valid _ _ step) one_valid
  have q := congrArg (fun z => P*z) step
  nlinarith only [q,L_eq big px,L_eq big py]

theorem right_link (small : P<2^s)
    (step : 2^2*y=3*x+1) : Link s x y (R s P x) (R s P y) := by
  apply link (by decide : 0<2) (two_valid _ _ step) two_valid
  have q := congrArg (fun z => P*z) step
  nlinarith only [q,R_eq (x:=x) small,R_eq (x:=y) small]

#print axioms Run.split
#print axioms Run.positive
#print axioms Run.opening
#print axioms Run.one
#print axioms Run.two
#print axioms L_eq
#print axioms R_eq
#print axioms left_link
#print axioms right_link

structure Bridge (s P a b c d : ℕ) : Prop where
  small : P<2^s
  big : 2^s<2*P
  leaves : 0<a
  ab : ∀ x y z, Run 1 a x y → Run 2 b y z → Link s x z (L s P x) (R s P z)
  ba : ∀ x y z, Run 2 c x y → Run 1 d y z → Link s x z (R s P x) (L s P z)

theorem Link.pad_left (v₁ : 2^s<2*P) (u : Run 1 r x y)
    (q : Link s y z (L s P y) v) : Link s x z (L s P x) v := by
  induction r generalizing x with
  | zero => unfold Run at u; rwa [u]
  | succ r ih =>
    obtain ⟨w,f,g⟩ := u
    exact (left_link v₁ f).join (ih g)

theorem Link.pad_right (v₁ : P<2^s) (u : Run 2 r x y)
    (q : Link s y z (R s P y) v) : Link s x z (R s P x) v := by
  induction r generalizing x with
  | zero => unfold Run at u; rwa [u]
  | succ r ih =>
    obtain ⟨w,f,g⟩ := u
    exact (right_link v₁ f).join (ih g)

theorem Bridge.across (g : Bridge s P a b c d)
    (left : Run 1 (r+a) x y) (right : Run 2 (b+(t+c)) y z) (last : Run 1 d z v) :
    Link s x v (L s P x) (L s P v) := by
  obtain ⟨w,f,u⟩ := left.split
  obtain ⟨w',j,k⟩ := right.split
  obtain ⟨w'',l,p⟩ := k.split
  exact (((g.ab w y w' u j).join ((g.ba w'' z v p last).pad_right g.small l))).pad_left g.big f

/-- Ordinary successive runs of ones and twos. No recurrence, upper
bound or dependence between their lengths is imposed. -/
structure Runs (m : ℕ) (X Y r t : Stream) : Prop where
  start : X 0=m
  ones : ∀ i, Run 1 (r i) (X i) (Y i)
  twos : ∀ i, Run 2 (t i) (Y i) (X (i+1))

variable {X Y u v : Stream}

theorem Bridge.chain (g : Bridge s P a b c d) (p : Runs m X Y u v)
    (start : a ≤ u 0) (ones : ∀ i, d+a ≤ u (i+1)) (twos : ∀ i, b+c ≤ v i) :
    ∃ F : Stream, F 0=m ∧ Route s F (fun i => L s P (F i)) := by
  have cuts : ∀ i, ∃ f, Run 1 d (X (i+1)) f ∧ Run 1 (u (i+1)-d) f (Y (i+1)) := by
    intro i
    apply Run.split
    have := ones i
    rw [Nat.add_sub_of_le (by omega : d ≤ u (i+1))]
    exact p.ones _
  choose f hf using cuts
  let F : Stream := fun i => Nat.casesOn i (X 0) f
  refine ⟨F,p.start,fun i => ?_⟩
  have h₁ : ∃ r, Run 1 (r+a) (F i) (Y i) := by
    cases i with
    | zero =>
      refine ⟨u 0-a,?_⟩
      rw [Nat.sub_add_cancel start]
      exact p.ones 0
    | succ j =>
      have := ones j
      refine ⟨u (j+1)-d-a,?_⟩
      rw [Nat.sub_add_cancel (by omega : a ≤ u (j+1)-d)]
      exact (hf j).2
  obtain ⟨r,w⟩ := h₁
  have j := twos i
  have h₂ : Run 2 (b+(v i-b-c+c)) (Y i) (X (i+1)) := by
    rw [show b+(v i-b-c+c)=v i by omega]
    exact p.twos i
  exact g.across w h₂ (hf i).1

#print axioms Link.pad_left
#print axioms Link.pad_right
#print axioms Bridge.across
#print axioms Bridge.chain

theorem Bridge.descent (g : Bridge s P a b c d) (p : Runs m X Y u v)
    (start : a ≤ u 0) (ones : ∀ i, d+a ≤ u (i+1)) (twos : ∀ i, b+c ≤ v i)
    (escape : HasUnboundedOrbit m) :
    ∃ y : ℕ, 0 < y ∧ y < m ∧ HasUnboundedOrbit y ∧
      shortcutLimitScore y ≤ P/2^s * shortcutLimitScore m := by
  have pm : 0 < m := p.start ▸ (p.ones 0).opening (by decide) (g.leaves.trans_le start)
  obtain ⟨F,h,w⟩ := g.chain p start ones twos
  have l := g.big
  have pp : 0 < P := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) l)
  have pf : 0 < F 0 := h.symm ▸ pm
  have j := Nat.mul_le_mul_left P (show 2 ≤ F 0+1 by omega)
  have t := Nat.mul_lt_mul_of_pos_right g.small (show 0<F 0+1 by omega)
  rw [mul_add (2^s) (F 0),mul_one] at t
  have z : 0 < L s P (F 0) := by unfold L; omega
  have y : L s P (F 0) < 2^s*F 0 := by
    unfold L
    have w : 0 < 2^s * F 0 := Nat.mul_pos (by positivity) pf
    omega
  simpa only [h] using w.descent pf (h.symm ▸ escape) z y pp
    (fun i => Nat.sub_le _ _)

theorem Bridge.exclude (g : Bridge s P a b c d) (p : Runs m X Y u v)
    (start : a ≤ u 0) (ones : ∀ i, d+a ≤ u (i+1)) (twos : ∀ i, b+c ≤ v i) :
    ¬ Least m := by
  intro q
  obtain ⟨y,h,_,he,l⟩ := g.descent p start ones twos q.escapes
  have less : (P:ℝ)/2^s<1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast g.small)
  exact (q.minimal _ h he).not_gt (l.trans_lt (mul_lt_of_lt_one_left q.score_pos less))

#print axioms Bridge.descent
#print axioms Bridge.exclude

end CollatzConjecture.HLCenter
