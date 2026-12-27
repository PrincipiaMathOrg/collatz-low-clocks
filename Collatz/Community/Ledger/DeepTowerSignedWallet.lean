import Mathlib

/-!
# A finite-word obstruction at the original price

On n = 2^D t − 5, no uniform affine word using ordinary shortcut steps,
their inverses, and P(4u−1) → P(8u−1) at u ≤ 3n proves descent on the
entire positive tail. `no_pure_dyadic_descent` checks both inequalities
on the actual affine arguments. The signed orbit of −5 forces an affordable
paid step to be ordinary after dyadic refinement (`neutral_after_refinement`).
`first_exit_above_three` exhibits a first escape at every rational price
strictly above three. It proves an escape, not a subsequent descent.
-/


namespace CollatzConjecture.DeepTowerSignedWallet

/-- Squared numerator for the signed −5 component. The value 50 makes the
normalized potential exactly constant through the middle member of its cycle. -/
private def potential (p : Nat) : Nat := if p = 7 then 50 else p*p

private theorem square_le (p : Nat) : p*p ≤ potential p := by
  unfold potential
  split <;> grind

private theorem even_bound (q : Nat) : potential (2*q) ≤ 4*potential q := by
  have neq : 2*q ≠ 7 := by omega
  have h := Nat.mul_le_mul_left 4 (square_le q)
  simpa [potential,neq] using (show (2*q)*(2*q) ≤ 4*(if q=7 then 50 else q*q) from by
    change 4*(q*q) ≤ _ at h
    unfold potential at h
    grind)

/-- A signed odd state p=2q+1 advances to 3q+1. For p=5 and 7 this is
an equality for the corrected potential. For p≥9, (3q+1)^2 ≥ 2(2q+1)^2. -/
private theorem odd_bound (q : Nat) (hq : 2≤q) : 2*potential (2*q+1) ≤ potential (3*q+1) := by
  by_cases h2 : q=2
  · subst q; decide
  by_cases h3 : q=3
  · subst q; decide
  have hq4 : 4≤q := by omega
  have hq7 : 2*q+1 ≠ 7 := by omega
  have hs7 : 3*q+1 ≠ 7 := by omega
  simp only [potential, ite_eq_right hq7, ite_eq_right hs7]
  obtain ⟨z,hz⟩ : ∃ z, q=z+4 := ⟨q-4, by omega⟩
  subst q
  grind

/-- The exponent is e=2a+3b for a slope written as 2^a 3^b. -/
private def Good (p : Nat) (e : Int) : Prop :=
  5≤p ∧ ∃ k : Nat, e=k ∧ potential p ≤ 25*2^k

private def step (s : Nat × Int) : Nat × Int :=
  if s.1%2=0 then (s.1/2,s.2-2) else ((3*s.1-1)/2,s.2+1)

private theorem even_back (q : Nat) (e : Int) (h : Good q (e-2)) : Good (2*q) e := by
  obtain ⟨hq,k,he,hk⟩ := h
  refine ⟨by omega,k+2,by omega,?_⟩
  have h1 := even_bound q
  have h2 := Nat.mul_le_mul_left 4 hk
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

private theorem odd_back (q : Nat) (e : Int) (h : Good (3*q+1) (e+1)) : Good (2*q+1) e := by
  obtain ⟨hq,k,he,hk⟩ := h
  have q2 : 2≤q := by omega
  have lb := odd_bound q q2
  cases k with
  | zero =>
    have low : 49 ≤ (3*q+1)*(3*q+1) :=
      Nat.mul_le_mul (show 7≤3*q+1 by omega) (show 7≤3*q+1 by omega)
    have hsq := square_le (3*q+1)
    simp only [Nat.pow_zero,Nat.mul_one] at hk
    omega
  | succ k =>
    refine ⟨by omega,k,by omega,?_⟩
    rw [Nat.pow_succ] at hk
    omega

private theorem good_of_step (s : Nat × Int) (h : Good (step s).1 (step s).2) : Good s.1 s.2 := by
  rcases s with ⟨p,e⟩
  by_cases he : p%2=0
  · obtain ⟨q,rfl⟩ : ∃ q, p=2*q := ⟨p/2, by omega⟩
    have st : step (2*q,e) = (q,e-2) := by
      unfold step; simp only
      rw [ite_eq_left (by omega : (2*q)%2=0)]
      congr 1
      omega
    rw [st] at h
    exact even_back q e h
  · obtain ⟨q,rfl⟩ : ∃ q, p=2*q+1 := ⟨p/2, by omega⟩
    have st : step (2*q+1,e) = (3*q+1,e+1) := by
      unfold step; simp only
      rw [ite_eq_right (by omega : ¬(2*q+1)%2=0)]
      congr 1
      omega
    rw [st] at h
    exact odd_back q e h

/-- Each lifted signed predecessor of a phase of (5,0) has p² ≤ 25·2^e
and e≥0. es are normalized exponents, so the complete lifted cycle is finite. -/
private inductive InComponent : (Nat × Int) → Prop
  | phase5 : InComponent (5,0)
  | phase7 : InComponent (7,1)
  | phase10 : InComponent (10,2)
  | before {s} : InComponent (step s) → InComponent s

private theorem envelope {s} (hs : InComponent s) : Good s.1 s.2 := by
  induction hs with
  | phase5 => exact ⟨by decide,0,rfl,by decide⟩
  | phase7 => exact ⟨by decide,1,rfl,by decide⟩
  | phase10 => exact ⟨by decide,2,rfl,by decide⟩
  | before _ ih => exact good_of_step _ ih

private theorem component_after {s} (h : InComponent s) : InComponent (step s) := by
  cases h with
  | phase5 => exact InComponent.phase7
  | phase7 => exact InComponent.phase10
  | phase10 => exact InComponent.phase5
  | before h => exact h

/-- If the ternary exponent of the affine slope is nonnegative, the signed
absolute value is bounded by five times any integer cap on that slope. The
slope is represented without negative exponents as 2^a·3^b / 2^c. -/
private theorem cap_of_slope {s} (hs : InComponent s) (a b c C : Nat)
    (weight : s.2 + 2*(c:Int) = 2*(a:Int) + 3*(b:Int))
    (price : 2^a*3^b ≤ C*2^c) : s.1 ≤ 5*C := by
  obtain ⟨_,k,hk,hpot⟩ := envelope hs
  have expo : k + 2*c = 2*a + 3*b := by omega
  have lhs : 2^k*(2^c*2^c) = 2^(k+2*c) := by
    rw [show 2*c=c+c by omega, Nat.pow_add 2 k (c+c), Nat.pow_add]
  have rhs : (2:Nat)^(2*a+3*b) = (2^a*2^a)*(8^b) := by
    rw [show 2*a=a+a by omega, Nat.pow_add 2 (a+a) (3*b), Nat.pow_add, Nat.pow_mul]
  have nine : (9:Nat)^b = 3^b*3^b := calc
    (9:Nat)^b = (3^2)^b := rfl
    _ = 3^(2*b) := (Nat.pow_mul 3 2 b).symm
    _ = _ := by rw [show 2*b=b+b by omega,Nat.pow_add]
  have h89 := Nat.pow_le_pow_left (show 8≤9 by decide) b
  rw [nine] at h89
  have h1 := Nat.mul_le_mul_left (2^a*2^a) h89
  have h2 := Nat.mul_le_mul price price
  have h3 : 2^k*(2^c*2^c) ≤ (C*C)*(2^c*2^c) := calc
    _ = (2^a*2^a)*8^b := lhs.trans ((congrArg (2^·) expo).trans rhs)
    _ ≤ (2^a*2^a)*(3^b*3^b) := h1
    _ = (2^a*3^b)*(2^a*3^b) := by ac_rfl
    _ ≤ (C*2^c)*(C*2^c) := h2
    _ = _ := by ac_rfl
  have h4 := Nat.le_of_mul_le_mul_right h3
    (Nat.mul_pos (Nat.pow_pos (show 0<2 by decide)) (Nat.pow_pos (show 0<2 by decide)))
  have hp := Nat.le_trans (square_le s.1) (Nat.le_trans hpot (Nat.mul_le_mul_left 25 h4))
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ ≤ 25*(C*C) := hp
    _ = _ := by grind

private def signed (p : Nat) : Nat := if p%2=0 then p/2 else (3*p-1)/2

private def first (p : Nat) : Nat → Nat
  | 0 => p
  | k+1 => if p=1 ∨ p=5 ∨ p=17 then p else first (signed p) k

private theorem first_hits : ((List.range 14).map (fun i => first (8*(i+1)+1) 30)) =
    [5,17,17,17,17,17,1,1,17,5,5,1,1,1] := by decide


/-- The three signed cycle phases determine their exponents exactly. -/
private theorem phase_exponent {s} (hs : InComponent s) :
    (s.1=5 → s.2=0) ∧ (s.1=7 → s.2=1) ∧ (s.1=10 → s.2=2) := by
  induction hs with
  | phase5 => decide
  | phase7 => decide
  | phase10 => decide
  | @before s h ih =>
    rcases s with ⟨p,e⟩
    change (p=5 → e=0) ∧ (p=7 → e=1) ∧ (p=10 → e=2)
    refine ⟨?_,?_,?_⟩ <;> intro hp <;> subst p
    · have hs : step (5,e) = (7,e+1) := by simp +decide [step]
      rw [hs] at ih
      have h := ih.2.1 rfl
      change e+1=1 at h; omega
    · have hs : step (7,e) = (10,e+1) := by simp +decide [step]
      rw [hs] at ih
      have h := ih.2.2 rfl
      change e+1=2 at h; omega
    · have hs : step (10,e) = (5,e-2) := by simp +decide [step]
      rw [hs] at ih
      have h := ih.1 rfl
      change e-2=0 at h; omega

private def advance (s : Nat × Int) : Nat → Nat × Int
  | 0 => s
  | t+1 => step (advance s t)

private def translate (s : Nat × Int) (h : Int) : Nat × Int := (s.1,s.2+h)

private theorem step_translate (s : Nat × Int) (h : Int) :
    step (translate s h) = translate (step s) h := by
  rcases s with ⟨p,e⟩
  by_cases he : p%2=0 <;> simp [step, translate, he] <;> omega

private theorem advance_translate (s : Nat × Int) (h : Int) (t : Nat) :
    advance (translate s h) t = translate (advance s t) h := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance,ih,step_translate,advance]

private theorem component_advance {s} (h : InComponent s) (k : Nat) : InComponent (advance s k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact component_after ih

private theorem flight_exponent (p : Nat) (e δ : Int) (t : Nat)
    (h : InComponent (p,e)) (run : advance (p,0) t = (5,δ)) : e+δ=0 := by
  have base : (p,e) = translate (p,0) e := by simp [translate]
  have hh := component_advance h t
  rw [base,advance_translate,run] at hh
  have hh' := (phase_exponent hh).1 rfl
  change δ+e=0 at hh'
  omega

private theorem flight81 (e : Int) (h : InComponent (81,e)) : e=9 := by
  have := flight_exponent 81 e (-9) 15 h (by decide)
  omega

private theorem flight89 (e : Int) (h : InComponent (89,e)) : e=10 := by
  have := flight_exponent 89 e (-10) 23 h (by decide)
  omega


/-- At the signed upper p=81, subtracting the 3 powers of two carried by the
upper 8u−1 from its pinned exponent 9 gives the displayed exponent equation for
the cofactor u. Thus its slope 2^a·3^b / 2^c costs at least 3. -/
private theorem minimum81 (a b c : Nat) (weight : 2*a+3*b=2*c+3) :
    3*2^c ≤ 2^a*3^b := by
  let j := b/2
  have hb : b=2*j+1 := by dsimp [j]; omega
  have hc : c=a+3*j := by omega
  rw [hb,hc,Nat.pow_succ,Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
  change 3*(2^a*8^j) ≤ 2^a*(9^j*3)
  calc
    _ ≤ 3*(2^a*9^j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))
    _ = _ := by ac_rfl

/-- The analogous cofactor at p=89 costs at least 4. -/
private theorem minimum89 (a b c : Nat) (weight : 2*a+3*b=2*c+4) :
    4*2^c ≤ 2^a*3^b := by
  let j := b/2
  have hb : b=2*j := by dsimp [j]; omega
  have hc : c+2=a+3*j := by omega
  have h0 : (2:Nat)^(c+2)=4*2^c := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  rw [← h0,hc,hb,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 8≤9 by decide) j)

end CollatzConjecture.DeepTowerSignedWallet

namespace CollatzConjecture.DeepTowerSignedWallet

/-- On the complete dyadic class n=2^D t−5 the affine argument is m*t−p.
Slopes are nonnegative integers and p is the negative of the constant term. -/
structure Aff where
  m : Nat
  p : Int
deriving DecidableEq, Repr

def val (x : Aff) (t : Nat) : Int := (x.m:Int)*t-x.p

def root (D : Nat) : Aff := ⟨2^D,5⟩

/-- Actual shortcuts on a whole dyadic class, with the chart t unchanged. -/
inductive Ordinary : Aff → Aff → Prop
  | even (m : Nat) (q : Int) : Ordinary ⟨2*m,2*q⟩ ⟨m,q⟩
  | odd (m : Nat) (q : Int) : Ordinary ⟨2*m,2*q+1⟩ ⟨3*m,3*q+1⟩

/-- A cofactor fits when u(n) ≤ 3n on the whole positive tail. -/
def Affordable (D : Nat) (u : Aff) : Prop :=
  ∃ N : Nat, ∀ t : Nat, N≤t → val u t ≤ 3*val (root D) t

def StrictDescent (D : Nat) (x : Aff) : Prop :=
  ∃ N : Nat, ∀ t : Nat, N≤t → val x t < val (root D) t

def upper (u : Aff) : Aff := ⟨8*u.m,8*u.p+1⟩
def lower (u : Aff) : Aff := ⟨4*u.m,4*u.p+1⟩

/-- Search runs backwards through the paid implication: reaching a smaller
lower argument suffices to prove the upper. Ordinary steps are reversible. -/
inductive Letter (D : Nat) : Aff → Aff → Prop
  | fwd {x y} : Ordinary x y → Letter D x y
  | back {x y} : Ordinary x y → Letter D y x
  | paid (u : Aff) : Affordable D u → Letter D (upper u) (lower u)

inductive Word (D : Nat) : Aff → Aff → Prop
  | nil (x) : Word D x x
  | snoc {x y z} : Word D x y → Letter D y z → Word D x z

/-- Cross-multiplied form of the envelope, preserving the entire rational
slope m/2^D of a chart. -/
private theorem affine_envelope {p : Nat} {e : Int} (hp : InComponent (p,e))
    (a b D : Nat) (weight : e+2*(D:Int)=2*(a:Int)+3*(b:Int)) :
    p*2^D ≤ 5*(2^a*3^b) := by
  obtain ⟨_,k,hk,hpot⟩ := envelope hp
  have hex : k+2*D = 2*a+3*b := by omega
  have hD : 2^k*(2^D*2^D) = 2^(k+2*D) := by
    rw [show 2*D=D+D by omega,Nat.pow_add 2 k (D+D),Nat.pow_add]
  have ha : (2:Nat)^(2*a+3*b) = (2^a*2^a)*8^b := by
    rw [show 2*a=a+a by omega,Nat.pow_add 2 (a+a) (3*b),Nat.pow_add,Nat.pow_mul]
  have hnine : (9:Nat)^b = 3^b*3^b := calc
    (9:Nat)^b = (3^2)^b := rfl
    _ = 3^(2*b) := (Nat.pow_mul 3 2 b).symm
    _ = _ := by rw [show 2*b=b+b by omega,Nat.pow_add]
  have h89 := Nat.pow_le_pow_left (show 8≤9 by decide) b
  rw [hnine] at h89
  have hscale : 2^k*(2^D*2^D) ≤ (2^a*3^b)*(2^a*3^b) := calc
    _ = (2^a*2^a)*8^b := hD.trans ((congrArg (2^·) hex).trans ha)
    _ ≤ _ := Nat.mul_le_mul_left (2^a*2^a) h89
    _ = _ := by ac_rfl
  have hpsq : p*p ≤ potential p := by unfold potential; split <;> grind
  have hpp := Nat.le_trans hpsq hpot
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ = (p*p)*(2^D*2^D) := by ac_rfl
    _ ≤ (25*2^k)*(2^D*2^D) := Nat.mul_le_mul_right _ hpp
    _ = 25*(2^k*(2^D*2^D)) := Nat.mul_assoc _ _ _
    _ ≤ 25*((2^a*3^b)*(2^a*3^b)) := Nat.mul_le_mul_left _ hscale
    _ = _ := by grind

private def foreign (p : Nat) : Prop :=
  p=1 ∨ p=17 ∨ p=25 ∨ p=37 ∨ p=55 ∨ p=82 ∨ p=41 ∨ p=61 ∨ p=91 ∨ p=136 ∨ p=68 ∨ p=34

private theorem foreign_next {p} (h : foreign p) : foreign (signed p) := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> unfold foreign signed <;> decide

private theorem component_excludes {s} (h : InComponent s) : ¬foreign s.1 := by
  induction h with
  | phase5 => unfold foreign; decide
  | phase7 => unfold foreign; decide
  | phase10 => unfold foreign; decide
  | @before s _ ih =>
    intro f
    have hf := foreign_next f
    apply ih
    by_cases h0 : s.1%2=0 <;> simpa [step,signed,h0] using hf

private theorem first_excludes {s} (h : InComponent s) (n : Nat) :
    first s.1 n ≠ 1 ∧ first s.1 n ≠ 17 := by
  induction n generalizing s with
  | zero =>
    have f := component_excludes h
    change s.1≠1 ∧ s.1≠17
    exact ⟨fun x => f (Or.inl x), fun x => f (Or.inr (Or.inl x))⟩
  | succ n ih =>
    rw [first]
    split
    · obtain h1|h5|h17 := ‹s.1=1 ∨ s.1=5 ∨ s.1=17›
      · exact False.elim ((component_excludes h) (Or.inl h1))
      · omega
      · exact False.elim ((component_excludes h) (Or.inr (Or.inl h17)))
    · have := ih (component_after h)
      by_cases h0 : s.1%2=0 <;> simpa [step,signed,h0] using this

private theorem candidates (d : Nat) (hd : 1≤d) (lim : d≤14)
    {e} (h : InComponent (8*d+1,e)) : d=1 ∨ d=10 ∨ d=11 := by
  have finite : ∀ (i : Fin 15), (1 : Nat) ≤ i.val → first (8*i.val+1) 30 ≠ 1 →
      first (8*i.val+1) 30 ≠ 17 → i.val=1 ∨ i.val=10 ∨ i.val=11 := by decide
  obtain ⟨h1,h17⟩ := first_excludes h 30
  exact finite ⟨d,by omega⟩ hd h1 h17

private theorem odd_pow3 (b : Nat) : 3^b%2=1 := by
  induction b with
  | zero => decide
  | succ b ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem pow2_mod3 (a : Nat) : 2^a%3=1 ∨ 2^a%3=2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem halve_scale (m a b : Nat) (h : 2*m=2^a*3^b) :
    ∃ j, a=j+1 ∧ m=2^j*3^b := by
  cases a with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at h
    have := odd_pow3 b
    omega
  | succ j =>
    refine ⟨j,rfl,?_⟩
    rw [Nat.pow_succ] at h
    have e : 2^j*2*3^b=2*(2^j*3^b) := by ac_rfl
    omega

private theorem third_scale (m a b : Nat) (h : 3*m=2^a*3^b) :
    ∃ j, b=j+1 ∧ m=2^a*3^j := by
  cases b with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at h
    have := pow2_mod3 a
    omega
  | succ j =>
    refine ⟨j,rfl,?_⟩
    rw [Nat.pow_succ] at h
    have e : 2^a*(3^j*3)=3*(2^a*3^j) := by ac_rfl
    omega

/-- The two exponents are derived from the integral chart slope; b is never
negative on a pure dyadic chart. The input n has chart slope 2^D. -/
private def Projects (D : Nat) (x : Aff) : Prop :=
  ∃ a b p : Nat, x.m=2^a*3^b ∧ x.p=(p:Int) ∧
    InComponent (p,2*(a:Int)+3*(b:Int)-2*(D:Int))

private theorem root_projects (D : Nat) : Projects D (root D) := by
  refine ⟨D,0,5,by simp [root],rfl,?_⟩
  rw [show 2*(D:Int)+3*((0:Nat):Int)-2*D=0 by omega]
  exact InComponent.phase5

private theorem cofinal_affine (a b c d : Int)
    (h : ∃ N : Nat, ∀ t : Nat, N≤t → a*t+b ≤ c*t+d) :
    a<c ∨ (a=c ∧ b≤d) := by
  obtain ⟨N,h⟩ := h
  by_cases hlt : a<c
  · exact Or.inl hlt
  right
  by_cases he : a=c
  · subst a
    have := h N (by omega)
    exact ⟨rfl,by omega⟩
  let t := N+(d-b).toNat+1
  have ht : N≤t := by dsimp [t]; omega
  have hgap : d-b < (t:Int) := by dsimp [t]; omega
  have ah : c+1≤a := by omega
  have mul := Int.mul_le_mul_of_nonneg_right ah (show 0≤(t:Int) by omega)
  rw [Int.add_mul, Int.one_mul] at mul
  have := h t ht
  omega

private theorem budget {u D} (h : Affordable D u) :
    u.m<3*2^D ∨ (u.m=3*2^D ∧ 15≤u.p) := by
  obtain ⟨N,h⟩ := h
  have cp : ∃ N : Nat, ∀ t : Nat, N≤t →
      (u.m:Int)*t + (-u.p) ≤ (3*(2^D:Nat):Int)*t + (-15) := by
    refine ⟨N,?_⟩
    intro t ht
    have hh := h t ht
    change (u.m:Int)*t-u.p ≤ 3*(((2^D:Nat):Int)*t-5) at hh
    grind
  rcases cofinal_affine _ _ _ _ cp with small | ⟨eq,inter⟩
  · left; omega
  · right; omega

private theorem descent_cases {D x} (h : StrictDescent D x) :
    x.m<2^D ∨ (x.m=2^D ∧ 5<x.p) := by
  obtain ⟨N,h⟩ := h
  have cp : ∃ N : Nat, ∀ t : Nat, N≤t →
      (x.m:Int)*t + (-x.p) ≤ ((2^D:Nat):Int)*t + (-6) := by
    refine ⟨N,?_⟩
    intro t ht
    have hh := h t ht
    change (x.m:Int)*t-x.p < ((2^D:Nat):Int)*t-5 at hh
    omega
  rcases cofinal_affine _ _ _ _ cp with small | ⟨eq,inter⟩
  · left; omega
  · right; omega

/-- The signed two parity transitions. These equalities are used in both
directions, including on backwards ordinary letters in a proof word. -/
private theorem even_signed (q : Nat) (e : Int) : step (2*q,e) = (q,e-2) := by
  unfold step; simp only
  rw [ite_eq_left (by omega : (2*q)%2=0)]
  congr 1
  omega

private theorem odd_signed (q : Nat) (e : Int) : step (2*q+1,e) = (3*q+1,e+1) := by
  unfold step; simp only
  rw [ite_eq_right (by omega : ¬(2*q+1)%2=0)]
  congr 1
  omega

private theorem reweight {p e f} (h : InComponent (p,e)) (he : e=f) : InComponent (p,f) :=
  he ▸ h

private theorem even_transition (D m : Nat) (q : Int) :
    Projects D ⟨2*m,2*q⟩ ↔ Projects D ⟨m,q⟩ := by
  constructor
  · rintro ⟨a,b,p,hm,hp,hs⟩
    change 2*m=2^a*3^b at hm
    change 2*q=(p:Int) at hp
    obtain ⟨j,rfl,hj⟩ := halve_scale m a b hm
    have hq : 0≤q := by omega
    let z := q.toNat
    have qz : q=(z:Int) := by dsimp [z]; omega
    have pz : p=2*z := by omega
    rw [pz] at hs
    have mid := component_after hs
    rw [even_signed] at mid
    refine ⟨j,b,z,hj,qz,?_⟩
    exact reweight mid (by omega)
  · rintro ⟨a,b,p,hm,hp,hs⟩
    change m=2^a*3^b at hm
    change q=(p:Int) at hp
    refine ⟨a+1,b,2*p,?_,by change 2*q=((2*p:Nat):Int); omega,?_⟩
    · change 2*m=2^(a+1)*3^b
      rw [hm,Nat.pow_succ]; ring
    · apply InComponent.before
      rw [even_signed]
      exact reweight hs (by omega)

private theorem odd_transition (D m : Nat) (q : Int) :
    Projects D ⟨2*m,2*q+1⟩ ↔ Projects D ⟨3*m,3*q+1⟩ := by
  constructor
  · rintro ⟨a,b,p,hm,hp,hs⟩
    change 2*m=2^a*3^b at hm
    change 2*q+1=(p:Int) at hp
    obtain ⟨j,rfl,hj⟩ := halve_scale m a b hm
    have hq : 0≤q := by omega
    let z := q.toNat
    have qz : q=(z:Int) := by dsimp [z]; omega
    have pz : p=2*z+1 := by omega
    rw [pz] at hs
    have mid := component_after hs
    rw [odd_signed] at mid
    refine ⟨j,b+1,3*z+1,?_,by change 3*q+1=((3*z+1:Nat):Int); omega,?_⟩
    · change 3*m=2^j*3^(b+1)
      rw [hj,Nat.pow_succ]; ring
    · exact reweight mid (by omega)
  · rintro ⟨a,b,p,hm,hp,hs⟩
    change 3*m=2^a*3^b at hm
    change 3*q+1=(p:Int) at hp
    obtain ⟨j,rfl,hj⟩ := third_scale m a b hm
    have hq : 0≤q := by omega
    let z := q.toNat
    have qz : q=(z:Int) := by dsimp [z]; omega
    have pz : p=3*z+1 := by omega
    rw [pz] at hs
    refine ⟨a+1,j,2*z+1,?_,by change 2*q+1=((2*z+1:Nat):Int); omega,?_⟩
    · change 2*m=2^(a+1)*3^j
      rw [hj,Nat.pow_succ]; ring
    · apply InComponent.before
      rw [odd_signed]
      exact reweight hs (by omega)

private theorem ordinary_projects {D x y} (h : Ordinary x y) : Projects D x ↔ Projects D y := by
  cases h with
  | even m q => exact even_transition D m q
  | odd m q => exact odd_transition D m q

private theorem flight9 (e : Int) (h : InComponent (9,e)) : e=2 := by
  have iter : ∀ (s : Nat × Int) (t : Nat), InComponent s → InComponent (advance s t) := by
    intro s t hs
    induction t with
    | zero => exact hs
    | succ j ih => exact component_after ih
  have h7 := iter (9,e) 7 h
  have calc7 : advance (9,e) 7 = (5,e-2) := by
    simp +decide [advance,step]
    omega
  rw [calc7] at h7
  have pin := (phase_exponent h7).1 rfl
  change e-2=0 at pin
  omega

/-- The first paid letter cannot leave the signed cycle component. At the
only affordable signed cofactor d=1 the lower germ has precisely phase (5,0). -/
private theorem paid_projects {D : Nat} (u : Aff) (cost : Affordable D u)
    (hu : Projects D (upper u)) : Projects D (lower u) := by
  obtain ⟨a,b,p,hm,hp,hs⟩ := hu
  change 8*u.m=2^a*3^b at hm
  change 8*u.p+1=(p:Int) at hp
  obtain ⟨a1,ha1,hm1⟩ := halve_scale (4*u.m) a b (by omega)
  obtain ⟨a2,ha2,hm2⟩ := halve_scale (2*u.m) a1 b (by omega)
  obtain ⟨j,ha3,huj⟩ := halve_scale u.m a2 b hm2
  have haj : a=j+3 := by omega
  have co := budget cost
  have mcap : u.m≤3*2^D := by omega
  let e : Int := 2*(a:Int)+3*(b:Int)-2*(D:Int)
  have sig : e+2*(D:Int) = 2*(a:Int)+3*(b:Int) := by dsimp [e]; omega
  have hcap := cap_of_slope hs a b D 24 sig (by omega)
  obtain ⟨h5,_⟩ := envelope hs
  change 5≤p at h5
  have hdup : 1≤u.p := by omega
  let d := u.p.toNat
  have hd : u.p=(d:Int) := by dsimp [d]; omega
  have hpd : p=8*d+1 := by omega
  rw [hpd] at hs
  have choices := candidates d (by omega) (by omega) hs
  have e_sig : e=2*(a:Int)+3*(b:Int)-2*(D:Int) := rfl
  rcases choices with d1|d10|d11
  · have h9 : e=2 := flight9 e (by simpa only [d1] using hs)
    refine ⟨j+2,b,5,?_,by change 4*u.p+1=(5:Int); omega,?_⟩
    · change 4*u.m=2^(j+2)*3^b
      rw [huj,Nat.pow_add]; grind
    · apply reweight InComponent.phase5
      omega
  · have h81 : e=9 := flight81 e (by simpa only [d10] using hs)
    have min := minimum81 j b D (by omega)
    omega
  · have h89 : e=10 := flight89 e (by simpa only [d11] using hs)
    have min := minimum89 j b D (by omega)
    have den : 0<(2:Nat)^D := Nat.pow_pos (by decide)
    omega

private theorem letter_projects {D x y} (l : Letter D x y) (h : Projects D x) : Projects D y := by
  cases l with
  | fwd h' => exact (ordinary_projects h').mp h
  | back h' => exact (ordinary_projects h').mpr h
  | paid u cost => exact paid_projects u cost h

private theorem word_projects {D x y} (w : Word D x y) (h : Projects D x) : Projects D y := by
  induction w with
  | nil => exact h
  | snoc _ l ih => exact letter_projects l ih

/-- No uniform finite affine word in this grammar yields strict descent on
the pure dyadic germ n=2^D t−5 at wallet u≤3n. Both the price and the claimed
descent are tested on the entire positive tail of the original progression. -/
theorem no_pure_dyadic_descent (D : Nat) (last : Aff) (w : Word D (root D) last) :
    ¬StrictDescent D last := by
  intro descend
  obtain ⟨a,b,p,hm,hp,hs⟩ := word_projects w (root_projects D)
  obtain ⟨h5,_⟩ := envelope hs
  change 5≤p at h5
  have hbound := affine_envelope hs a b D (by omega)
  rw [←hm] at hbound
  have nonzero : 0<(2:Nat)^D := Nat.pow_pos (by decide)
  rcases descent_cases descend with smaller | ⟨same,hstrict⟩
  · have abs : 5*2^D ≤ p*2^D := Nat.mul_le_mul_right _ h5
    omega
  · have pk : 5<p := by omega
    have abs := (Nat.mul_lt_mul_right nonzero).mpr pk
    rw [same] at hbound
    omega


/-- The deterministic ordinary path used to witness the neutral signed gate
can be checked directly on a chart, as can the ordinary leg of the first exit. -/
private def next? (x : Aff) : Option Aff :=
  if x.m%2=0 then
    if x.p%2=0 then some ⟨x.m/2,x.p/2⟩
    else some ⟨3*(x.m/2),3*(x.p/2)+1⟩
  else none

private theorem next_ordinary {x y} (h : next? x=some y) : Ordinary x y := by
  rcases x with ⟨m,p⟩
  unfold next? at h
  simp only at h
  split at h
  · rename_i he
    split at h
    · rename_i pe
      have eq := Option.some.inj h
      rw [← eq]
      have h0 : Ordinary ⟨2*(m/2),2*(p/2)⟩ ⟨m/2,p/2⟩ := Ordinary.even _ _
      rw [show 2*(m/2)=m by omega, show 2*(p/2)=p by omega] at h0
      exact h0
    · rename_i po
      have eq := Option.some.inj h
      rw [← eq]
      have h0 : Ordinary ⟨2*(m/2),2*(p/2)+1⟩ ⟨3*(m/2),3*(p/2)+1⟩ := Ordinary.odd _ _
      rw [show 2*(m/2)=m by omega, show 2*(p/2)+1=p by omega] at h0
      exact h0
  · contradiction

inductive Forward : Aff → Aff → Prop
  | nil (x) : Forward x x
  | cons {x y z} : Ordinary x y → Forward y z → Forward x z

private def replay (x : Aff) : Nat → Option Aff
  | 0 => some x
  | n+1 => (next? x).bind (fun y => replay y n)

private theorem replay_sound {x y n} (h : replay x n=some y) : Forward x y := by
  induction n generalizing x with
  | zero => exact (Option.some.inj h) ▸ Forward.nil x
  | succ n ih =>
    cases eq : next? x with
    | none => simp [replay,eq] at h
    | some z =>
      simp [replay,eq] at h
      exact Forward.cons (next_ordinary eq) (ih h)

private def slopeMul (z : Nat) (x : Aff) : Aff := ⟨z*x.m,x.p⟩

private theorem scale_ordinary {x y} (h : Ordinary x y) (z : Nat) :
    Ordinary (slopeMul z x) (slopeMul z y) := by
  cases h with
  | even m q =>
    change Ordinary ⟨z*(2*m),2*q⟩ ⟨z*m,q⟩
    rw [show z*(2*m)=2*(z*m) by ac_rfl]
    exact Ordinary.even _ _
  | odd m q =>
    change Ordinary ⟨z*(2*m),2*q+1⟩ ⟨z*(3*m),3*q+1⟩
    rw [show z*(2*m)=2*(z*m) by ac_rfl,show z*(3*m)=3*(z*m) by ac_rfl]
    exact Ordinary.odd _ _

private theorem scale_forward {x y} (h : Forward x y) (z : Nat) :
    Forward (slopeMul z x) (slopeMul z y) := by
  induction h with
  | nil => exact Forward.nil _
  | cons edge _ ih => exact Forward.cons (scale_ordinary edge _) ih

/-- If u=m t−1, passing to t=16s makes the two paid arms ordinary paths
with the same endpoint 81m s−5. The upper path has seven steps, the lower six. -/
theorem neutral_after_refinement (m : Nat) :
    Forward ⟨128*m,9⟩ ⟨81*m,5⟩ ∧ Forward ⟨64*m,5⟩ ⟨81*m,5⟩ := by
  have h1 : Forward ⟨128,9⟩ ⟨81,5⟩ := replay_sound (n:=7) (by decide)
  have h2 : Forward ⟨64,5⟩ ⟨81,5⟩ := replay_sound (n:=6) (by decide)
  constructor
  · simpa only [slopeMul, Nat.mul_comm m] using scale_forward h1 m
  · simpa only [slopeMul, Nat.mul_comm m] using scale_forward h2 m

/-- At n=4096t−5, the upper argument 8(3n+5)−1 and n have an ordinary
meeting. The corresponding lower argument evaluates to −41 at the signed root. -/
private theorem first_exit_ordinary_arms :
    Forward ⟨4096,5⟩ ⟨6561,5⟩ ∧ Forward ⟨98304,81⟩ ⟨6561,5⟩ :=
  ⟨replay_sound (n:=12) (by decide), replay_sound (n:=15) (by decide)⟩

/-- The customary free fork c=4(mt−q)+3 is already in the ordinary grammar.
Each of c−1 and 3c−1 reaches the stated common argument in two steps. -/
private theorem free_fork (m : Nat) (q : Int) :
    Forward ⟨4*m,4*q-2⟩ ⟨3*m,3*q-2⟩ ∧ Forward ⟨12*m,12*q-8⟩ ⟨3*m,3*q-2⟩ := by
  have a0 := Ordinary.even (2*m) (2*q-1)
  have a1 := Ordinary.odd m (q-1)
  have b0 := Ordinary.even (6*m) (6*q-4)
  have b1 := Ordinary.even (3*m) (3*q-2)
  rw [show 2*(2*m)=4*m by omega, show 2*(2*q-1)=4*q-2 by omega] at a0
  rw [show 2*(q-1)+1=2*q-1 by omega, show 3*(q-1)+1=3*q-2 by omega] at a1
  rw [show 2*(6*m)=12*m by omega, show 2*(6*q-4)=12*q-8 by omega] at b0
  rw [show 2*(3*m)=6*m by omega, show 2*(3*q-2)=6*q-4 by omega] at b1
  exact ⟨Forward.cons a0 (Forward.cons a1 (Forward.nil _)),
    Forward.cons b0 (Forward.cons b1 (Forward.nil _))⟩

private theorem forward_iff_projects {D x y} (h : Forward x y) : Projects D x ↔ Projects D y := by
  induction h with
  | nil => exact Iff.rfl
  | cons edge _ ih => exact (ordinary_projects edge).trans ih

/-- The candidate cofactor is 3n+5 on n=4096t−5. Every rational wallet k/l
strictly above three eventually admits it, and its lower arm has no ordinary
meeting with the input, even after any purely dyadic refinement. -/
theorem first_exit_above_three (k l : Nat) (hl : 0<l) (hk : 3*l<k) :
    (∃ N : Nat, ∀ t : Nat, N≤t →
      (l:Int)*val ⟨12288,10⟩ t ≤ (k:Int)*val (root 12) t) ∧
    (∃ z, Forward (root 12) z ∧ Forward (upper ⟨12288,10⟩) z) ∧
    (∀ j : Nat, ¬∃ z, Forward (root (j+12)) z ∧
      Forward ⟨49152*2^j,41⟩ z) := by
  constructor
  · refine ⟨l+1,?_⟩
    intro t ht
    let n : Int := 4096*(t:Int)-5
    have qn : val (root 12) t=n := by rfl
    have qcost : val ⟨12288,10⟩ t=3*n+5 := by dsimp [val,n]; omega
    have nonneg : 0≤n := by dsimp [n]; omega
    have hn : 5*(l:Int)≤n := by dsimp [n]; omega
    have ratio : 3*(l:Int)+1≤(k:Int) := by omega
    have mul := Int.mul_le_mul_of_nonneg_right ratio nonneg
    rw [qn,qcost]
    grind
  · refine ⟨⟨⟨6561,5⟩, first_exit_ordinary_arms.1, first_exit_ordinary_arms.2⟩, ?_⟩
    intro j ⟨z,rz,lz⟩
    have h := (forward_iff_projects lz).mpr
      ((forward_iff_projects rz).mp (root_projects (j+12)))
    obtain ⟨a,b,p,_,h41,hc⟩ := h
    change (41:Int)=(p:Int) at h41
    have p41 : p=41 := by omega
    have bad := component_excludes hc
    have foreign41 : foreign p := by rw [p41]; unfold foreign; decide
    exact bad foreign41

#print axioms no_pure_dyadic_descent
#print axioms neutral_after_refinement
#print axioms first_exit_above_three
end CollatzConjecture.DeepTowerSignedWallet
