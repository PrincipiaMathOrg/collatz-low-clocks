import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.CancelLeads

/-!
# Plane equations along escaping shortcut orbits

Qualitative bounded-gap case of n-9bf1972d75. Uses elementary
pseudo-division on bivariate polynomials over the rationals.
An atom has minimal degree in Y on every part unbounded in X.
Two different return maps would make an atom translation invariant
on a tail, forcing a line. Commuting returns would fix the initial
integer, impossible on an escape. The output of affine_cover is a
finite collection of positive rational lines on the sampled tail.
Theorem affine_factors proves that each line used late divides the original equation.
No bound on their coefficients, quantitative density theorem or
nonexistence of escape is asserted.
-/

namespace CollatzConjecture.CurveVisit
open Polynomial
abbrev Biv := Polynomial (Polynomial ℚ)
noncomputable def val (P : Biv) (x y : ℚ) : ℚ := (P.eval (C y)).eval x
def Many (R : ℚ → ℚ → Prop) := ∀ N : ℚ, ∃ x y : ℚ, N < x ∧ R x y
def Atom (P : Biv) : Prop := P ≠ 0 ∧ Many (fun x y => val P x y = 0) ∧
  ∀ Q : Biv, Q ≠ 0 → Many (fun x y => val P x y = 0 ∧ val Q x y = 0) →
    P.natDegree ≤ Q.natDegree
def OnTail (P Q : Biv) := ∃ N : ℚ, ∀ x y : ℚ, N < x → val P x y = 0 → val Q x y = 0
def LinearOn (P : Biv) :=
  ∃ a d N : ℚ, ∀ x y : ℚ, N < x → val P x y = 0 → y = a*x+d
def Preserves (P : Biv) (a b c d : ℚ) :=
  ∃ N : ℚ, ∀ x y : ℚ, N < x → val P x y = 0 → val P (a*x+b) (c*y+d) = 0
end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Polynomial

/-- Pseudo-division in the outer variable. Multiplying by the nonzero
inner polynomial u clears all leading-coefficient denominators. -/
theorem decomp {P Q : Biv} (hq : Q ≠ 0) (d : 0 < Q.natDegree) :
    ∃ A R : Biv, ∃ u : Polynomial ℚ, u ≠ 0 ∧ C u * P = A*Q + R ∧
      R.natDegree < Q.natDegree ∧ (A = 0 ∨ A.natDegree < P.natDegree) := by
  classical
  induction P using (measure (fun f : Biv => f.natDegree)).wf.induction
  rename_i P ih
  by_cases small : P.natDegree < Q.natDegree
  · exact ⟨0,P,1,one_ne_zero,by simp,small,Or.inl rfl⟩
  have le := le_of_not_gt small
  have pos : 0<P.natDegree := d.trans_le le
  let T : Biv := C P.leadingCoeff * X^(P.natDegree-Q.natDegree)
  have drop : (Q.cancelLeads P).natDegree<P.natDegree :=
    natDegree_cancelLeads_lt_of_natDegree_le_natDegree le pos
  obtain ⟨A,R,u,hu,eq,rem,quo⟩ := ih (Q.cancelLeads P) drop
  have cancel : Q.cancelLeads P = C Q.leadingCoeff*P-T*Q := by
    simp only [cancelLeads,Nat.sub_eq_zero_of_le le,pow_zero,mul_one,T]
  rw [cancel] at eq
  refine ⟨A+C u*T,R,u*Q.leadingCoeff,mul_ne_zero hu (leadingCoeff_ne_zero.mpr hq),?_,rem,Or.inr ?_⟩
  · rw [map_mul]
    linear_combination eq
  · have smallA : A.natDegree<P.natDegree := by
      rcases quo with rfl|h
      · simpa using pos
      · exact h.trans drop
    have tcap : T.natDegree≤P.natDegree-Q.natDegree := natDegree_C_mul_X_pow_le _ _
    have ct := natDegree_mul_le (p:=C u) (q:=T)
    simp only [natDegree_C,zero_add] at ct
    exact (natDegree_add_le _ _).trans_lt (max_lt smallA (by omega))

/-- Past a fixed rational bound a nonzero polynomial has no rational root. -/
theorem one_bound {u : Polynomial ℚ} (h : u ≠ 0) : ∃ N : ℚ, ∀ x : ℚ, N < x → u.eval x ≠ 0 := by
  obtain ⟨N,upper⟩ := (finite_setOfPred_isRoot h).bddAbove
  exact ⟨N,fun x late root => (not_le_of_gt late) (upper (show u.IsRoot x from root))⟩

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Polynomial

theorem many_degree {P : Biv} (hp : P ≠ 0) (many : Many (fun x y => val P x y = 0)) :
    0 < P.natDegree := by
  by_contra! nope
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero nope)
  have nz : P.coeff 0 ≠ 0 := by
    intro e
    rw [e,map_zero] at eq
    exact hp eq
  obtain ⟨N,cap⟩ := one_bound nz
  obtain ⟨x,y,l,h⟩ := many N
  apply cap x l
  unfold val at h
  rwa [eq,eval_C] at h

theorem vanishing_quotient {P Q : Biv} (hQ : Q ≠ 0)
    (m : Many (fun x y => val P x y = 0 ∧ val Q x y = 0))
    (low : ∀ R : Biv, R ≠ 0 → Many (fun x y => val P x y = 0 ∧ val Q x y = 0 ∧ val R x y = 0) →
      Q.natDegree ≤ R.natDegree) :
    ∃ A : Biv, (A = 0 ∨ A.natDegree < P.natDegree) ∧
      ∃ u : Polynomial ℚ, u ≠ 0 ∧ C u * P = A*Q := by
  have mq : Many (fun x y => val Q x y = 0) := by
    intro N
    obtain ⟨x,y,h,_,q⟩ := m N
    exact ⟨x,y,h,q⟩
  obtain ⟨A,R,u,hu,e,d,a⟩ := decomp (P:=P) hQ (many_degree hQ mq)
  have zero : R = 0 := by
    by_contra h
    apply d.not_ge
    apply low R h
    intro N
    obtain ⟨x,y,l,p,q⟩ := m N
    refine ⟨x,y,l,p,q,?_⟩
    have t : u.eval x * val P x y = val A x y * val Q x y + val R x y := by
      simpa only [val,eval_mul,eval_add,eval_C] using congrArg (fun B : Biv => val B x y) e
    rw [p,q,mul_zero,mul_zero,zero_add] at t
    exact t.symm
  rw [zero,add_zero] at e
  exact ⟨A,a,u,hu,e⟩

theorem quotient_eval {P Q A : Biv} {u : Polynomial ℚ}
    (e : C u * P = A*Q) (x y : ℚ) : u.eval x * val P x y = val A x y * val Q x y := by
  simpa only [val,eval_mul,eval_C] using congrArg (fun B : Biv => val B x y) e

theorem atom_cover (P : Biv) (hp : P ≠ 0) :
    ∃ S : Set Biv, S.Finite ∧ (∀ Q ∈ S, Atom Q) ∧
      ∃ N : ℚ, ∀ x y : ℚ, N < x → val P x y = 0 → ∃ Q ∈ S, val Q x y = 0 := by
  classical
  induction P using WellFounded.induction (measure (fun Q : Biv => Q.natDegree)).wf with
  | h P ih =>
    by_cases h : Many (fun x y => val P x y = 0)
    · let Good (n : ℕ) := ∃ Q : Biv, Q ≠ 0 ∧
        Many (fun x y => val P x y = 0 ∧ val Q x y = 0) ∧ Q.natDegree = n
      have hg : ∃ n, Good n := by
        refine ⟨_,P,hp,?_,rfl⟩
        intro N
        obtain ⟨x,y,l,p⟩ := h N
        exact ⟨x,y,l,p,p⟩
      obtain ⟨Q,hq,m,d⟩ := Nat.find_spec hg
      have low : ∀ R : Biv, R ≠ 0 → Many (fun x y => val P x y = 0 ∧ val R x y = 0) →
          Q.natDegree ≤ R.natDegree := by
        intro R hr mr
        rw [d]
        exact Nat.find_min' hg ⟨R,hr,mr,rfl⟩
      have low' : ∀ R : Biv, R ≠ 0 → Many (fun x y => val P x y = 0 ∧ val Q x y = 0 ∧ val R x y = 0) →
          Q.natDegree ≤ R.natDegree := by
        intro R hr mr
        apply low R hr
        intro n
        obtain ⟨x,y,l,p,_,r⟩ := mr n
        exact ⟨x,y,l,p,r⟩
      obtain ⟨A,a,u,hu,e⟩ := vanishing_quotient hq m low'
      have ha : A ≠ 0 := by
        intro az
        rw [az,zero_mul] at e
        exact mul_ne_zero (C_ne_zero.mpr hu) hp e
      obtain ⟨N,cap⟩ := one_bound hu
      have atom : Atom Q := by
        refine ⟨hq,?_,?_⟩
        · intro n
          obtain ⟨x,y,l,_,q⟩ := m n
          exact ⟨x,y,l,q⟩
        intro R hr mr
        apply low R hr
        intro n
        obtain ⟨x,y,l,q,r⟩ := mr (max n N)
        refine ⟨x,y,(max_lt_iff.mp l).1,?_,r⟩
        have b := quotient_eval e x y
        rw [q,mul_zero] at b
        exact (mul_eq_zero.mp b).resolve_left (cap _ (max_lt_iff.mp l).2)
      obtain ⟨S,fin,atoms,L,cover⟩ := ih A (a.resolve_left ha) ha
      refine ⟨insert Q S,fin.insert Q,?_,L,?_⟩
      · intro R r
        rcases Set.mem_insert_iff.mp r with rfl|mem
        · exact atom
        · exact atoms _ mem
      intro x y l p
      have v := quotient_eval e x y
      rw [p,mul_zero] at v
      rcases mul_eq_zero.mp v.symm with z|z
      · obtain ⟨R,r,f⟩ := cover x y l z
        exact ⟨R,Set.mem_insert_of_mem _ r,f⟩
      exact ⟨Q,Set.mem_insert _ _,z⟩
    · unfold Many at h
      push Not at h
      obtain ⟨N,n⟩ := h
      exact ⟨∅,Set.finite_empty,by simp,N,fun x y h e => (n x y h e).elim⟩

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Polynomial

private theorem affine_injective {R : Type*} [CommRing R] (a b u : R) (h : a * u = 1) :
    Function.Injective (compRingHom (C a * X + C b)) := by
  let g : Polynomial R := C u * (X - C b)
  have cancel : (C a * X + C b).comp g = X := by
    rw [add_comp, mul_comp, C_comp, X_comp, C_comp]
    unfold g
    rw [← mul_assoc, ← map_mul, h, map_one, one_mul, sub_add_cancel]
  intro P Q hPQ
  rw [coe_compRingHom] at hPQ
  have e := congrArg (fun p : Polynomial R => p.comp g) hPQ
  simpa only [comp_assoc, cancel, comp_X] using e

private theorem substitution (P : Biv) (F G : Polynomial ℚ) (t : ℚ) :
    ((P.map (compRingHom F)).eval G).eval t = val P (F.eval t) (G.eval t) := by
  unfold val
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.map_add,eval_add,hP,hQ]
  | monomial i a =>
    simp only [map_monomial,eval_monomial,eval_mul,eval_pow,eval_C,coe_compRingHom,eval_comp]

/-- Independent positive affine substitutions preserve nonvanishing and
do not increase the degree in the second coordinate. -/
theorem transform (P : Biv) {a b c d : ℚ} (ha : 0 < a) (hc : 0 < c) :
    ∃ Q : Biv, Q.natDegree ≤ P.natDegree ∧ (P ≠ 0 → Q ≠ 0) ∧
      ∀ x y : ℚ, val Q x y = val P (a*x+b) (c*y+d) := by
  let F : Polynomial ℚ := C a * X + C b
  let G : Biv := C (C c) * X + C (C d)
  refine ⟨(P.map (compRingHom F)).comp G, ?_, ?_, ?_⟩
  · have deg : G.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
      · simp
      · simp
    exact natDegree_comp_le.trans
      ((Nat.mul_le_mul natDegree_map_le deg).trans (by rw [mul_one]))
  · intro hP eq
    have inj := affine_injective (C c) (C d) (C c⁻¹) (by rw [← map_mul, mul_inv_cancel₀ hc.ne', map_one])
    have ne := (Polynomial.map_ne_zero_iff (affine_injective a b a⁻¹ (mul_inv_cancel₀ ha.ne'))).mpr hP
    apply ne
    apply inj
    rw [map_zero]
    exact eq
  · intro x y
    change (((P.map (compRingHom F)).comp G).eval (C y)).eval x = _
    rw [eval_comp, substitution]
    simp only [F,G,eval_add,eval_mul,eval_C,eval_X]

/-- Restriction to any rational affine line is a univariate polynomial. -/
theorem along_line (P : Biv) (x y u v : ℚ) :
    ∃ Q : Polynomial ℚ, ∀ t : ℚ, Q.eval t = val P (x+t*u) (y+t*v) := by
  refine ⟨(P.map (compRingHom (C x + X*C u))).eval (C y + X*C v), fun t => ?_⟩
  rw [substitution]
  simp only [eval_add,eval_mul,eval_C,eval_X]

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Polynomial

/-- Unbounded common zeros with an atom force vanishing on its entire tail. -/
theorem hit_tail {P Q : Biv} (atom : Atom P)
    (m : Many (fun x y => val P x y = 0 ∧ val Q x y = 0)) : OnTail P Q := by
  have shared : Many (fun x y => val Q x y = 0 ∧ val P x y = 0) := by
    intro N
    obtain ⟨x,y,l,p,q⟩ := m N
    exact ⟨x,y,l,q,p⟩
  have low : ∀ R : Biv, R ≠ 0 → Many
      (fun x y => val Q x y = 0 ∧ val P x y = 0 ∧ val R x y = 0) →
      P.natDegree ≤ R.natDegree := by
    intro R hr mr
    apply atom.2.2 R hr
    intro N
    obtain ⟨x,y,l,_,p,r⟩ := mr N
    exact ⟨x,y,l,p,r⟩
  obtain ⟨A,_,u,hu,e⟩ := vanishing_quotient atom.1 shared low
  obtain ⟨N,cap⟩ := one_bound hu
  refine ⟨N,fun x y l p => ?_⟩
  have h := quotient_eval e x y
  rw [p,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (cap _ l)

/-- The forward translates of a single zero suffice to put the whole
rational line through that zero on the curve. -/
private theorem full_line {P : Biv} {u v : ℚ} (pos : 0 < u)
    (pr : Preserves P 1 u 1 v) (many : Many (fun x y => val P x y = 0)) :
    ∃ x y : ℚ, ∀ t : ℚ, val P (x+t*u) (y+t*v) = 0 := by
  obtain ⟨N,step⟩ := pr
  obtain ⟨x,y,hx,p⟩ := many N
  have all (n : ℕ) : val P (x+n*u) (y+n*v) = 0 := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      have h := step _ _ (hx.trans_le (le_add_of_nonneg_right (by positivity))) ih
      simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using h
  obtain ⟨Q,line⟩ := along_line P x y u v
  have zero : Q = 0 := by
    by_contra h
    obtain ⟨B,cap⟩ := one_bound h
    obtain ⟨n,hn⟩ := exists_nat_gt B
    exact cap _ hn ((line n).trans (all n))
  exact ⟨x,y,fun t => by rw [← line,zero,eval_zero]⟩

/-- A translation with positive horizontal displacement forces the atom
to agree with an affine graph at all sufficiently large first coordinates. -/
theorem translation {P : Biv} (atom : Atom P) {u v : ℚ} (pos : 0 < u)
    (pr : Preserves P 1 u 1 v) : LinearOn P := by
  obtain ⟨x,y,line⟩ := full_line pos pr atom.2.1
  let a := v/u
  let d := y-a*x
  let Q : Biv := X - C (C a * X + C d)
  have evalQ (s t : ℚ) : val Q s t = t-(a*s+d) := by
    simp only [val,Q,eval_sub,eval_X,eval_C,eval_add,eval_mul]
  have m : Many (fun s t => val P s t = 0 ∧ val Q s t = 0) := by
    intro N
    let t := (N+1-x)/u
    refine ⟨x+t*u,y+t*v,?_,line t,?_⟩
    · rw [show t*u = N+1-x from div_mul_cancel₀ _ pos.ne']
      linarith
    · rw [evalQ,show a*(x+t*u)+d = y+t*(a*u) by unfold d; ring,
        show a*u = v from div_mul_cancel₀ _ pos.ne', sub_self]
  obtain ⟨B,tail⟩ := hit_tail atom m
  refine ⟨a,d,B,fun s t l p => ?_⟩
  exact sub_eq_zero.mp ((evalQ s t).symm.trans (tail s t l p))

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit

/-- A positive coordinatewise affine map identifying two curves on their tails. -/
structure Link (P Q : Biv) (a b c d : ℚ) : Prop where
  first : 0 < a
  second : 0 < c
  eq : ∃ N : ℚ, ∀ x y : ℚ, N < x →
    (val P x y = 0 ↔ val Q (a*x+b) (c*y+d) = 0)

variable {P Q R : Biv} {a b c d e f g h : ℚ}

theorem Link.join (p : Link P Q a b c d) (q : Link Q R e f g h) :
    Link P R (e*a) (e*b+f) (g*c) (g*d+h) := by
  obtain ⟨N,pq⟩ := p.eq
  obtain ⟨M,qr⟩ := q.eq
  refine ⟨mul_pos q.first p.first, mul_pos q.second p.second, max N ((M-b)/a), ?_⟩
  intro x y hx
  obtain ⟨hN,hM⟩ := max_lt_iff.mp hx
  have mid : M < a*x+b := by
    have := (div_lt_iff₀ p.first).mp hM
    linarith
  rw [pq x y hN, qr _ _ mid]
  ring_nf

/-- Applying the inverse of the first map and then the second cancels
the common scales and leaves only the difference of intercepts. -/
private theorem Link.difference (p : Link P Q a b c d) (q : Link P Q a f c h) :
    Preserves Q 1 (f-b) 1 (h-d) := by
  obtain ⟨N,left⟩ := p.eq
  obtain ⟨M,right⟩ := q.eq
  refine ⟨a * max N M + b, ?_⟩
  intro x y hx z
  have pre : max N M < (x-b)/a := by
    rw [lt_div_iff₀ p.first]
    linarith
  obtain ⟨hN,hM⟩ := max_lt_iff.mp pre
  have back := (left _ ((y-d)/c) hN).symm.trans (right _ _ hM)
  rw [mul_div_cancel₀ _ p.first.ne', mul_div_cancel₀ _ p.second.ne',
    sub_add_cancel, sub_add_cancel] at back
  rw [show 1*x+(f-b) = x-b+f by ring, show 1*y+(h-d) = y-d+h by ring]
  exact back.mp z

/-- On a nonlinear atom, the first-coordinate maps of any two positive
affine self-links commute. -/
theorem Link.comm (p : Link P P a b c d) (q : Link P P e f g h)
    (atom : Atom P) (non : ¬ LinearOn P) : a*f+b = e*b+f := by
  have pq := p.join q
  have qp := q.join p
  rw [mul_comm a e, mul_comm c g] at qp
  rcases lt_trichotomy (a*f+b) (e*b+f) with lt | eq | gt
  · exact (non (translation atom (sub_pos.mpr lt) (qp.difference pq))).elim
  · exact eq
  · exact (non (translation atom (sub_pos.mpr gt) (pq.difference qp))).elim

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Function

private def coefficients (h r : ℕ) : ℕ × ℚ :=
  (shortcutOddCount h r,(shortcutStep^[h] r:ℚ)-(3:ℚ)^shortcutOddCount h r/2^h*r)

/-- An h-step progression depends only on the input modulo 2^h. -/
private theorem progression (h n : ℕ) :
    let q := coefficients h (n%2^h)
    (shortcutStep^[h] n:ℚ)=(3:ℚ)^q.1/2^h*(n:ℚ)+q.2 := by
  let r := n%2^h
  let t := n/2^h
  have input : r+2^h*t=n := Nat.mod_add_div n (2^h)
  have next := shortcutIterate_add_two_pow_mul h r t
  rw [input] at next
  have x : (r:ℚ)+2^h*(t:ℚ)=n := by exact_mod_cast input
  have y : (shortcutStep^[h] n:ℚ)=(shortcutStep^[h] r:ℚ)+3^shortcutOddCount h r*(t:ℚ) := by
    exact_mod_cast next
  change (shortcutStep^[h] n:ℚ)=3^shortcutOddCount h r/2^h*(n:ℚ)+
    ((shortcutStep^[h] r:ℚ)-3^shortcutOddCount h r/2^h*(r:ℚ))
  rw [y,←x]
  field_simp
  ring

/-- The affine coefficients between consecutive samples range over a finite
set, determined by the elapsed time and the binary residue at the first sample. -/
theorem sample_steps {s : ℕ → ℕ} {K : ℕ} (x : ℕ) (cap : ∀ i, s (i+1)-s i ≤ K)
    (mi : StrictMono s) :
    ∃ f : ℕ → ℕ × ℚ, (Set.range f).Finite ∧ ∀ i, (shortcutStep^[s (i+1)] x:ℚ)=
      ((3:ℚ)^(f i).1/2^(s (i+1)-s i))*(shortcutStep^[s i] x:ℚ)+(f i).2 := by
  let gap (i : ℕ) := s (i+1)-s i
  let start (i : ℕ) := shortcutStep^[s i] x
  let key (i : ℕ) : Fin (K+1) × Fin (2^K) :=
    (⟨gap i,Nat.lt_succ_of_le (cap i)⟩,⟨start i%2^(gap i),
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (cap i))⟩)
  let form (k : Fin (K+1) × Fin (2^K)) := coefficients k.1.val k.2.val
  refine ⟨form ∘ key,(Set.finite_range form).subset (Set.range_comp_subset_range key form),?_⟩
  intro i
  have endTime : gap i+s i=s (i+1) := Nat.sub_add_cancel (mi.monotone (Nat.le_succ i))
  have endpoint : shortcutStep^[s (i+1)] x = shortcutStep^[gap i] (start i) := by
    rw [←endTime,iterate_add_apply]
  rw [endpoint]
  exact progression (gap i) (start i)

/-- Every value appearing sufficiently late in a finite-range sequence
occurs again beyond every prescribed index. -/
theorem frequent {α : Type} {f : ℕ → α} (fin : (Set.range f).Finite) :
    ∃ J : ℕ, ∀ i ≥ J, ∀ N : ℕ, ∃ j ≥ N, f j = f i := by
  classical
  let := fin.fintype
  have cutoff (x : Set.range f) : ∃ k, ∀ i≥k, f i=x.val →
      ∀ N, ∃ j≥N, f j=x.val := by
    by_cases late : ∀ N, ∃ j≥N, f j=x.val
    · exact ⟨0,fun _ _ _ => late⟩
    · push Not at late
      obtain ⟨k,absent⟩ := late
      exact ⟨k,fun i bound hit => (absent i bound hit).elim⟩
  choose cut recurrence using cutoff
  refine ⟨Finset.univ.sup cut,?_⟩
  intro i bound
  let val : Set.range f := ⟨f i,i,rfl⟩
  exact recurrence val i ((Finset.le_sup (f:=cut) (Finset.mem_univ val)).trans bound) rfl

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit

/-- Arbitrarily long centered returns force the initial integer to be the
rational center, since the cleared difference is divisible by every power of two. -/
theorem center {x : ℕ} {r : ℚ}
    (h : ∀ N : ℕ, ∃ n o z : ℕ, N ≤ n ∧ (2:ℚ)^n*((z:ℚ)-r)=3^o*((x:ℚ)-r)) :
    (x:ℚ)=r := by
  let D : ℤ := (x:ℤ)*r.den-r.num
  obtain ⟨n,o,z,hn,eq⟩ := h D.natAbs
  have cop : IsCoprime ((2:ℤ)^n) (3^o) :=
    IsCoprime.pow_right (IsCoprime.pow_left ⟨-1,1,by norm_num⟩)
  have div : (2:ℤ)^n ∣ D := by
    apply cop.dvd_of_dvd_mul_left
    refine ⟨(z:ℤ)*r.den-r.num,?_⟩
    have e := congrArg (fun t : ℚ => t * r.den) eq.symm
    rw [mul_assoc, mul_assoc (2^n), sub_mul, sub_mul, r.mul_den_eq_num] at e
    unfold D
    exact_mod_cast e
  have zero : D = 0 := by
    by_contra nz
    have bound := Int.natAbs_le_of_dvd_ne_zero div nz
    rw [Int.natAbs_pow] at bound
    exact (Nat.lt_two_pow_self (n:=n)).not_ge (by simpa using bound.trans hn)
  apply mul_right_cancel₀ (show (r.den:ℚ) ≠ 0 by exact_mod_cast r.den_pos.ne')
  rw [r.mul_den_eq_num]
  exact_mod_cast sub_eq_zero.mp zero


end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit

/-- Commuting returns share the fixed point of the first, which forces the
starting integer itself to be fixed by every return. -/
theorem no_commuting {x : ℕ} {R : ℕ → ℕ → ℕ → Prop}
    (returns : ∀ N : ℕ, ∃ n o z : ℕ, N < n ∧ x ≠ z ∧ R n o z)
    (comm : ∀ n o z m p w : ℕ, R n o z → R m p w →
      (3:ℚ)^o/2^n*((w:ℚ)-x)+z = (3:ℚ)^p/2^m*((z:ℚ)-x)+w) : False := by
  obtain ⟨n,o,z,hn,hz,h⟩ := returns 0
  let a := (3:ℚ)^o/2^n
  have ne : 1-a ≠ 0 := by
    intro bad
    have e : (3:ℚ)^o = 2^n := (div_eq_one_iff_eq (by positivity)).mp (sub_eq_zero.mp bad).symm
    have en : (3:ℕ)^o = 2^n := by exact_mod_cast e
    have odd : (3:ℕ)^o%2=1 := (Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow))
    rw [en, Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hn.ne')] at odd
    contradiction
  let r : ℚ := x + ((z:ℚ)-x)/(1-a)
  have base : (1-a)*(r-x) = (z:ℚ)-x := by
    unfold r
    rw [add_sub_cancel_left, mul_div_cancel₀ _ ne]
  have fixed : (x:ℚ) = r := by
    apply center
    intro N
    obtain ⟨m,p,w,hm,_,hw⟩ := returns N
    refine ⟨m,p,w,hm.le,?_⟩
    let b := (3:ℚ)^p/2^m
    have e : a*((w:ℚ)-x)+z = b*((z:ℚ)-x)+w := comm n o z m p w h hw
    have affine : (w:ℚ)-r = b*((x:ℚ)-r) := by
      apply mul_left_cancel₀ ne
      linear_combination (b-1)*base - e
    rw [affine, ← mul_assoc, show 2^m*b=(3:ℚ)^p from mul_div_cancel₀ _ (by positivity)]
  rw [← fixed, sub_self, mul_zero] at base
  exact hz (by exact_mod_cast (sub_eq_zero.mp base.symm).symm)


end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Polynomial
set_option maxHeartbeats 900000

theorem hit_link {P Q : Biv} {a b c d : ℚ} (p : Atom P) (q : Atom Q)
    (ha : 0 < a) (hc : 0 < c)
    (many : Many (fun x y => val P x y = 0 ∧ val Q (a*x+b) (c*y+d) = 0)) :
    Link P Q a b c d := by
  obtain ⟨F,_,_,ef⟩ := transform Q (b:=b) (d:=d) ha hc
  obtain ⟨G,_,_,eg⟩ := transform P (b:=-b/a) (d:=-d/c)
    (div_pos one_pos ha) (div_pos one_pos hc)
  have inv (x y : ℚ) : val G (a*x+b) (c*y+d) = val P x y := by
    rw [eg,show 1/a*(a*x+b)+ -b/a=x by field_simp;ring,
      show 1/c*(c*y+d)+ -d/c=y by field_simp;ring]
  have fwd : OnTail P F := by
    apply hit_tail p
    intro N
    obtain ⟨x,y,l,r,s⟩ := many N
    exact ⟨x,y,l,r,(ef x y).trans s⟩
  have rev : OnTail Q G := by
    apply hit_tail q
    intro N
    obtain ⟨x,y,l,r,s⟩ := many ((N-b)/a)
    have := (div_lt_iff₀ ha).mp l
    exact ⟨a*x+b,c*y+d,by linarith,s,(inv x y).trans r⟩
  obtain ⟨N,f⟩ := fwd
  obtain ⟨M,g⟩ := rev
  refine ⟨ha,hc,max N ((M-b)/a),?_⟩
  intro x y l
  obtain ⟨u,v⟩ := max_lt_iff.mp l
  have := (div_lt_iff₀ ha).mp v
  exact ⟨fun e => (ef x y).symm.trans (f x y u e),
    fun e => (inv x y).symm.trans (g _ _ (by linarith) e)⟩

def Esc (X : ℕ → ℕ) := ∀ N : ℚ, ∃ J : ℕ, ∀ j ≥ J, N < (X j:ℚ)

def Move (P Q : Biv) (x z n : ℕ) :=
    ∃ o : ℕ, ∃ b c d : ℚ, Link P Q (3^o/2^n) b c d ∧ (z:ℚ) = 3^o/2^n*x+b

theorem link_walk {S : ℕ → Biv} {X t : ℕ → ℕ} (mt : StrictMono t)
    {J : ℕ} (walk : ∀ i ≥ J, Move (S i) (S (i+1)) (X i) (X (i+1)) (t (i+1)-t i))
    (i j : ℕ) (a : J ≤ i) (l : i ≤ j) :
    Move (S i) (S j) (X i) (X j) (t j-t i) := by
  induction j,l using Nat.le_induction with
  | base =>
    refine ⟨0,0,1,0,?_,by simp⟩
    simp only [Nat.sub_self,pow_zero,div_one]
    exact ⟨one_pos,one_pos,0,by simp⟩
  | succ j h ih =>
    obtain ⟨o,b,c,d,p,v⟩ := ih
    obtain ⟨w,e,f,g,q,r⟩ := walk j (a.trans h)
    have add : t (j+1)-t i = (t (j+1)-t j)+(t j-t i) := by
      have := mt.monotone h
      have v₁ : t j < t (j+1) := mt (Nat.lt_succ_self j)
      omega
    refine ⟨w+o,(3:ℚ)^w/2^(t (j+1)-t j)*b+e,f*c,f*d+g,?_⟩
    rw [add,pow_add,pow_add,mul_div_mul_comm]
    exact ⟨p.join q,by rw [r,v];ring⟩

theorem eventually_linear {S : ℕ → Biv} {X t : ℕ → ℕ}
    (fin : (Set.range S).Finite) (esc : Esc X) (mt : StrictMono t)
    {J : ℕ} (atom : ∀ i ≥ J, Atom (S i))
    (walk : ∀ i ≥ J, Move (S i) (S (i+1)) (X i) (X (i+1)) (t (i+1)-t i)) :
    ∃ N : ℕ, ∀ i ≥ N, LinearOn (S i) := by
  obtain ⟨K,fr⟩ := frequent fin
  refine ⟨max J K,?_⟩
  intro i l
  obtain ⟨s,v⟩ := max_le_iff.mp l
  by_contra bad
  apply no_commuting (x:=X i) (R:=fun n o z => ∃ b c d : ℚ,
    Link (S i) (S i) (3^o/2^n) b c d ∧ (z:ℚ) = 3^o/2^n*X i+b)
  · intro N
    obtain ⟨B,b⟩ := esc (X i)
    obtain ⟨j,lj,e⟩ := fr i v (B+i+t i+N+1)
    have h := b j (by omega)
    have h' : X i < X j := by exact_mod_cast h
    have tj : j ≤ t j := mt.id_le j
    obtain ⟨o,u,w,d,r,a⟩ := link_walk mt walk i j s (by omega)
    rw [e] at r
    exact ⟨t j-t i,o,X j,by omega,h'.ne,u,w,d,r,a⟩
  · rintro n o z m p w ⟨b,c,d,u,a⟩ ⟨e,f,g,r,h⟩
    have eq := u.comm r (atom i s) bad
    rw [a,h]
    linear_combination eq

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
set_option maxHeartbeats 1400000

/-- Finite timing choices and a finite decomposition force actual
diagonal affine equivalences on all sufficiently late edges. -/
theorem walking {X Y s t : ℕ → ℕ} {K L : ℕ}
    (esc : Esc X) (cs : ∀ i, s (i+1)-s i ≤ K) (ct : ∀ i, t (i+1)-t i ≤ L)
    {f g : ℕ → ℕ × ℚ} (ff : (Set.range f).Finite) (fg : (Set.range g).Finite)
    (ex : ∀ i, (X (i+1):ℚ)=3^(f i).1/2^(s (i+1)-s i)*(X i:ℚ)+(f i).2)
    (ey : ∀ i, (Y (i+1):ℚ)=3^(g i).1/2^(t (i+1)-t i)*(Y i:ℚ)+(g i).2)
    {S : ℕ → Biv} (fin : (Set.range S).Finite)
    (atms : ∀ i, Atom (S i)) {B : ℕ}
    (hit : ∀ i ≥ B, val (S i) (X i) (Y i) = 0) :
    ∃ N : ℕ, ∀ i ≥ N, Move (S i) (S (i+1)) (X i) (X (i+1)) (s (i+1)-s i) := by
  let := fin.fintype
  let := ff.fintype
  let := fg.fintype
  let key (i : ℕ) : Set.range S × Set.range S × Set.range f × Set.range g ×
      Fin (K+1) × Fin (L+1) :=
    (⟨_,i,rfl⟩,⟨_,i+1,rfl⟩,⟨_,i,rfl⟩,⟨_,i,rfl⟩,
      ⟨_,Nat.lt_succ_of_le (cs i)⟩,⟨_,Nat.lt_succ_of_le (ct i)⟩)
  obtain ⟨N,fr⟩ := frequent (Set.toFinite (Set.range key))
  refine ⟨N,?_⟩
  intro i l
  refine ⟨(f i).1,(f i).2,3^(g i).1/2^(t (i+1)-t i),(g i).2,?_,ex i⟩
  apply hit_link (atms i) (atms (i+1)) (by positivity) (by positivity)
  intro M
  obtain ⟨j,u⟩ := esc M
  obtain ⟨k,h,e⟩ := fr i l (j+B)
  simp only [key,Prod.mk.injEq,Fin.mk.injEq] at e
  obtain ⟨p,q,a,b,c,d⟩ := e
  have p : S k = S i := congrArg Subtype.val p
  have q : S (k+1) = S (i+1) := congrArg Subtype.val q
  have a : f k = f i := congrArg Subtype.val a
  have b : g k = g i := congrArg Subtype.val b
  refine ⟨X k,Y k,u k (by omega),?_⟩
  dsimp only
  rw [←p,←q,←a,←b,←c,←d,←ex k,←ey k]
  exact ⟨hit k (by omega),hit (k+1) (by omega)⟩

/-- A finite set of eventually linear curves on two escaping coordinates
gives actual positive-slope affine charts starting at a common index. -/
theorem line_choices {X Y : ℕ → ℕ} (ex : Esc X) (ey : Esc Y)
    {S : ℕ → Biv} (fin : (Set.range S).Finite) {B U : ℕ}
    (hit : ∀ i ≥ B, val (S i) (X i) (Y i) = 0) (lines : ∀ i ≥ U, LinearOn (S i)) :
    ∃ (f : ℕ → ℚ × ℚ) (N : ℕ), (Set.range f).Finite ∧
      ∀ i ≥ N, 0 < (f i).1 ∧ (Y i:ℚ)=(f i).1*X i+(f i).2 := by
  classical
  let := fin.fintype
  have data (P : Set.range S) :
      ∃ (z : ℚ × ℚ) (C : ℕ), ∀ i ≥ C, S i = P.val →
        0 < z.1 ∧ (Y i:ℚ) = z.1*X i+z.2 := by
    by_cases h : LinearOn P.val
    · obtain ⟨a,d,M,p⟩ := h
      obtain ⟨j,t⟩ := ex M
      obtain ⟨k,u⟩ := ey d
      refine ⟨(a,d),B+j+k,?_⟩
      intro i hi e
      have y := p _ (Y i) (t i (by omega)) (by rw [←e];exact hit i (by omega))
      refine ⟨?_,y⟩
      change 0 < a
      by_contra! bad
      have := u i (by omega)
      linarith only [this,y,mul_nonpos_of_nonpos_of_nonneg bad (Nat.cast_nonneg (α:=ℚ) (X i))]
    · exact ⟨(1,0),U,fun i h1 h2 => (h (h2 ▸ lines i h1)).elim⟩
  choose z bound ok using data
  let pick (i : ℕ) : Set.range S := ⟨_,i,rfl⟩
  exact ⟨z ∘ pick, Finset.univ.sup bound,
    (Set.finite_range z).subset (Set.range_comp_subset_range pick z),
    fun i hi => ok (pick i) i ((Finset.le_sup (f:=bound) (Finset.mem_univ (pick i))).trans hi) rfl⟩

/-- A nonzero plane polynomial relation between escaping shortcut orbits
at independently moving cuts of bounded gaps reduces, on a tail, to
a finite list of positive rational affine charts. -/
theorem affine_cover {x y : ℕ} {s t : ℕ → ℕ} {K L : ℕ} {P : Biv}
    (hp : P ≠ 0) (ms : StrictMono s) (mt : StrictMono t)
    (cs : ∀ i, s (i+1)-s i ≤ K) (ct : ∀ i, t (i+1)-t i ≤ L)
    (ex : Esc (fun i => shortcutStep^[s i] x))
    (ey : Esc (fun i => shortcutStep^[t i] y))
    (eq : ∀ i, val P (shortcutStep^[s i] x) (shortcutStep^[t i] y) = 0) :
    ∃ (f : ℕ → ℚ × ℚ) (N : ℕ), (Set.range f).Finite ∧
      ∀ i ≥ N, 0 < (f i).1 ∧ (shortcutStep^[t i] y:ℚ) =
        (f i).1*(shortcutStep^[s i] x:ℚ)+(f i).2 := by
  classical
  let X i := shortcutStep^[s i] x
  let Y i := shortcutStep^[t i] y
  obtain ⟨A,fin,atoms,M,cover⟩ := atom_cover P hp
  obtain ⟨B,b⟩ := ex M
  have sel (i : ℕ) : ∃ Q ∈ A, B ≤ i → val Q (X i) (Y i) = 0 := by
    by_cases late : B ≤ i
    · obtain ⟨Q,r,q⟩ := cover _ _ (b i late) (eq i)
      exact ⟨Q,r,fun _ => q⟩
    obtain ⟨Q,r,_⟩ := cover _ _ (b B le_rfl) (eq B)
    exact ⟨Q,r,fun l => (late l).elim⟩
  choose S mem hit using sel
  have fs : (Set.range S).Finite :=
    fin.subset (by rintro _ ⟨i,rfl⟩;exact mem i)
  have atms (i : ℕ) := atoms (S i) (mem i)
  obtain ⟨f,ff,ef⟩ := sample_steps x cs ms
  obtain ⟨g,fg,eg⟩ := sample_steps y ct mt
  obtain ⟨N,w⟩ := walking ex cs ct ff fg ef eg fs atms hit
  obtain ⟨U,li⟩ := eventually_linear fs ex ms (J:=N) (fun i _ => atms i) w
  exact line_choices ex ey fs hit li

end CollatzConjecture.CurveVisit

namespace CollatzConjecture.CurveVisit
open Polynomial

private theorem eval_coeffs (P : Biv) (F : Polynomial ℚ) (x : ℚ) :
    (P.eval F).eval x = val P x (F.eval x) := by
  unfold val
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [eval_add,hP,hQ]
  | monomial i a => simp only [eval_monomial,eval_mul,eval_pow,eval_C]

/-- Only genuine line factors can account for late observations. -/
theorem affine_factors {x y : ℕ} {s t : ℕ → ℕ} {K L : ℕ} {P : Biv}
    (hp : P ≠ 0) (ms : StrictMono s) (mt : StrictMono t)
    (cs : ∀ i, s (i+1)-s i ≤ K) (ct : ∀ i, t (i+1)-t i ≤ L)
    (ex : Esc (fun i => shortcutStep^[s i] x))
    (ey : Esc (fun i => shortcutStep^[t i] y))
    (eq : ∀ i, val P (shortcutStep^[s i] x) (shortcutStep^[t i] y) = 0) :
    ∃ (f : ℕ → ℚ × ℚ) (N : ℕ), (Set.range f).Finite ∧
      ∀ i ≥ N, 0 < (f i).1 ∧ X - C (C (f i).1 * X + C (f i).2) ∣ P ∧
        (shortcutStep^[t i] y:ℚ) = (f i).1*(shortcutStep^[s i] x:ℚ)+(f i).2 := by
  obtain ⟨f,N,fin,line⟩ := affine_cover hp ms mt cs ct ex ey eq
  obtain ⟨J,recur⟩ := frequent fin
  refine ⟨f,max N J,fin,?_⟩
  intro i hi
  obtain ⟨n,j⟩ := max_le_iff.mp hi
  refine ⟨(line i n).1,?_,(line i n).2⟩
  rw [dvd_iff_isRoot,IsRoot]
  by_contra h
  obtain ⟨M,cap⟩ := one_bound h
  obtain ⟨B,large⟩ := ex M
  obtain ⟨k,l,e⟩ := recur i j (B+N)
  apply cap _ (large k (by omega))
  have w := eq k
  rw [(line k (by omega)).2,e] at w
  rw [eval_coeffs,eval_add,eval_mul,eval_C,eval_X,eval_C]
  exact w

end CollatzConjecture.CurveVisit
