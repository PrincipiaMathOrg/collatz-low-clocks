import Collatz.Ledger.HLScopeRange
import Collatz.Ledger.HLAlternatingPrice

/-!
# The spectral parameter −2 separates both packet alphabets

At non-overlapping pairs of odd gaps, either alphabet gives a recurrence
Zᵢ = aᵢ + 2 bᵢ Zᵢ₊₁ with integral coefficients. Finite range makes all
states rational of odd denominator. The first gap is detected by parity.
Based on Matthew Hart's proposal in the Principia discussion.
-/

namespace CollatzConjecture.HLMinusTwo

open HLScopeFilter HLScopeLift HLScopeRange SignedPulseRestart

private def Regular (u : ℝ) : Prop := ∃ a b : ℤ, (2*(b:ℝ)+1)*u = a

private theorem regular_step {u v : ℝ} (hv : Regular v) (c d : ℤ)
    (eq : u = (c:ℝ) + 2*(d:ℝ)*v) : Regular u := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨(2*b+1)*c+2*d*a,b,?_⟩
  push_cast
  rw [eq]
  linear_combination 2*(d:ℝ)*h

private theorem collision {Z : ℕ → ℝ} (h : (Set.range Z).Finite) :
    ∃ i j : ℕ, i < j ∧ Z i = Z j := by
  have := h.to_subtype
  obtain ⟨i,j,n,r⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨Z k,k,rfl⟩ : Set.range Z))
  have e : Z i = Z j := congrArg Subtype.val r
  rcases lt_or_gt_of_ne n with q|q
  · exact ⟨i,j,q,e⟩
  · exact ⟨j,i,q,e.symm⟩

private theorem regular_zero {Z : ℕ → ℝ} (h : (Set.range Z).Finite)
    (step : ∀ i, ∃ a b : ℤ, Z i = (a:ℝ) + 2*(b:ℝ)*Z (i+1)) :
    Regular (Z 0) := by
  have span (i n : ℕ) : ∃ a b : ℤ, Z i = (a:ℝ) + 2*(b:ℝ)*Z (i+n+1) := by
    induction n with
    | zero => exact step i
    | succ n ih =>
      obtain ⟨a,b,p⟩ := ih
      obtain ⟨c,d,q⟩ := step (i+n+1)
      refine ⟨a+2*b*c,2*b*d,?_⟩
      push_cast
      rw [show i+n.succ=i+n+1 by omega]
      linear_combination p + 2*(b:ℝ)*q
  obtain ⟨i,j,lt,eq⟩ := collision h
  obtain ⟨a,b,p⟩ := span i (j-i-1)
  rw [show i+(j-i-1)+1=j by omega,← eq] at p
  have rat : Regular (Z i) := by
    refine ⟨a,-b,?_⟩
    push_cast
    linear_combination p
  by_cases hi : i=0
  · rwa [hi] at rat
  obtain ⟨c,d,q⟩ := span 0 (i-1)
  rw [show 0+(i-1)+1=i by omega] at q
  exact regular_step rat c d q

private theorem no_collision {u v : ℝ} (hu : Regular u) (hv : Regular v)
    (d : ℤ) (e : 2*u = -1 + 2*(d:ℝ)*v) : False := by
  obtain ⟨a,b,p⟩ := hu
  obtain ⟨c,f,q⟩ := hv
  have bad : 2*a*(2*f+1)+(2*b+1)*(2*f+1) = 2*d*c*(2*b+1) := by
    have l : (2:ℝ)*a*(2*f+1)+(2*b+1)*(2*f+1) = 2*d*c*(2*b+1) := by
      linear_combination (2*(b:ℝ)+1)*(2*(f:ℝ)+1)*e - 2*(2*(f:ℝ)+1)*p +
        2*(d:ℝ)*(2*(b:ℝ)+1)*q
    exact_mod_cast l
  ring_nf at bad
  omega

variable {x e : ℕ → ℕ} {U : ℕ → ℝ}

private def At (e : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ n : ℕ, e (i+2*n) ≤ 2 ∧ e (i+2*n+1) ≤ 2 ∧ 3 ≤ e (i+2*n)+e (i+2*n+1)

private theorem At.next {i : ℕ} (h : At e i) : At e (i+2) := by
  intro n
  rw [show i+2+2*n=i+2*(n+1) by omega]
  exact h (n+1)

private theorem formula (hx : Marks x e)
    (step : ∀ i, (-2:ℝ) * U i = -2 + 2^(e i) * U (i+1))
    {i : ℕ} (t : At e i) :
    (e i = 1 ∧ U i = 2*U (i+2)) ∨
    (e i = 2 ∧ ∃ d : ℤ, U i = -1 + 2*(d:ℝ)*U (i+2)) := by
  have a := step i
  have b := step (i+1)
  have := hx.pos i
  have := hx.pos (i+1)
  have g := t 0
  simp only [mul_zero,add_zero] at g
  rcases (show e i = 1 ∨ e i = 2 by omega) with p|p
  · left
    refine ⟨p,?_⟩
    rw [p] at a
    rw [show e (i+1)=2 by omega] at b
    norm_num at a b
    linarith
  right
  refine ⟨p,?_⟩
  rw [p] at a
  rcases (show e (i+1) = 1 ∨ e (i+1) = 2 by omega) with q|q
  · refine ⟨1,?_⟩
    rw [q] at b
    norm_num at a b ⊢
    linarith
  refine ⟨2,?_⟩
  rw [q] at b
  norm_num at a b ⊢
  linarith

private theorem decode (hx : Marks x e) (fin : (Set.range U).Finite)
    (step : ∀ i, (-2:ℝ) * U i = -2 + 2^(e i) * U (i+1))
    {i j : ℕ} (ti : At e i) (tj : At e j) (eq : U i = U j) : e i = e j := by
  have reg (k : ℕ) (tk : At e k) : Regular (U k) := by
    let Z := fun n : ℕ => U (k+2*n)
    have fr : (Set.range Z).Finite := by
      apply fin.subset
      rintro _ ⟨n,rfl⟩
      exact ⟨k+2*n,rfl⟩
    change Regular (Z 0)
    apply regular_zero fr
    intro n
    have tn : At e (k+2*n) := by
      intro m
      rw [show k+2*n+2*m=k+2*(n+m) by omega]
      exact tk (n+m)
    unfold Z
    rw [show k+2*(n+1)=k+2*n+2 by omega]
    rcases formula hx step tn with ⟨_,p⟩|⟨_,d,p⟩
    · exact ⟨0,1,by simpa using p⟩
    exact ⟨-1,d,by simpa using p⟩
  rcases formula hx step ti with ⟨a,p⟩|⟨a,d,p⟩ <;>
    rcases formula hx step tj with ⟨b,q⟩|⟨b,f,q⟩
  · omega
  · exact (no_collision (reg _ ti.next) (reg _ tj.next) f (p.symm.trans (eq.trans q))).elim
  · exact (no_collision (reg _ tj.next) (reg _ ti.next) d (q.symm.trans (eq.symm.trans p))).elim
  · omega

private theorem move (step : ∀ i, (-2:ℝ) * U i = -2 + 2^(e i) * U (i+1))
    {i j : ℕ} (eq : U i = U j) (g : e i = e j) : U (i+1) = U (j+1) := by
  have h := step i
  rw [g,eq,step j] at h
  exact (mul_left_cancel₀ (by positivity : (2:ℝ)^(e j) ≠ 0) (add_left_cancel h)).symm

theorem highLow_heavy (hx : Marks x e) (hu : HasUnboundedOrbit (x 0)) (g : HighLow e) :
    ¬ Light (-2) e := by
  rintro ⟨_,U,fin,step⟩
  have t (i : ℕ) : At e i := fun n => ⟨(g _).1,(g _).1,(g _).2⟩
  obtain ⟨i,j,lt,eq⟩ := collision fin
  apply lt.ne
  apply distinct hx hu
  intro n
  have same : U (i+n) = U (j+n) := by
    induction n with
    | zero => exact eq
    | succ n ih => exact move step ih (decode hx fin step (t _) (t _) ih)
  exact decode hx fin step (t _) (t _) same

theorem packet_heavy (hx : Marks x e) (hu : HasUnboundedOrbit (x 0)) (g : Packet e) :
    ¬ Light (-2) e := by
  rintro ⟨_,U,fin,step⟩
  have t (i : ℕ) : At e (2*i) := by
    intro n
    rw [← Nat.mul_add]
    have := g (i+n)
    have := hx.pos (2*(i+n))
    have := hx.pos (2*(i+n)+1)
    omega
  have fr : (Set.range (fun n => U (2*n))).Finite := by
    apply fin.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨2*n,rfl⟩
  obtain ⟨i,j,lt,eq⟩ := collision fr
  have same (n : ℕ) : U (2*(i+n)) = U (2*(j+n)) := by
    induction n with
    | zero => exact eq
    | succ n ih =>
      have p := decode hx fin step (t _) (t _) ih
      have q : e (2*(i+n)+1) = e (2*(j+n)+1) := by
        have := g (i+n)
        have := g (j+n)
        omega
      rw [show 2*(i+n.succ)=2*(i+n)+1+1 by omega,
        show 2*(j+n.succ)=2*(j+n)+1+1 by omega]
      exact move step (move step ih p) q
  have bad : 2*i=2*j := by
    apply distinct hx hu
    intro n
    have p := decode hx fin step (t _) (t _) (same (n/2))
    have q := g (i+n/2)
    have r := g (j+n/2)
    rcases Nat.even_or_odd n with ⟨a,ha⟩|⟨a,ha⟩
    · rw [show 2*i+n=2*(i+n/2) by omega,show 2*j+n=2*(j+n/2) by omega]
      exact p
    rw [show 2*i+n=2*(i+n/2)+1 by omega,show 2*j+n=2*(j+n/2)+1 by omega]
    omega
  omega

#print axioms highLow_heavy
#print axioms packet_heavy


/-- Every bounded sequence with gap 1 at even positions is light here. -/
theorem paired (h : Bounded e) (g : ∀ n, e (2*n)=1) : Light (-2) e := by
  let U (i : ℕ) : ℝ := if i%2=0 then 0 else 1
  refine ⟨h,U,?_,?_⟩
  · apply (Set.finite_singleton (1:ℝ)).insert (0:ℝ) |>.subset
    rintro _ ⟨i,rfl⟩
    unfold U
    split <;> simp
  intro i
  unfold U
  by_cases p : i%2=0
  · have eq : e i = 1 := by
      have := g (i/2)
      rwa [show 2*(i/2)=i by omega] at this
    simp [p,show (i+1)%2≠0 by omega,eq]
  simp [p,show (i+1)%2=0 by omega]

variable {m : ℕ} {v b : ℕ → ℕ}

private theorem large (p : Packets m v b) (i : ℕ) : 3 ≤ v i := by
  induction i with
  | zero => have := p.1; omega
  | succ i ih => have := p.2 i; omega

/-- Both initial phases of the original packet stream yield a light odd visit. -/
theorem mark_light_shape (p : Packets m v b) :
    ∃ x e, x 0 = (5*v 0-5)/(1+b 0) ∧ Marks x e ∧ Light (-2) e ∧
    ∃ b : ℕ → ℕ, (∀ i, b i=0 ∨ b i=1) ∧
      (∀ i, e (2*i)=1) ∧ ∀ i, e (2*i+1)=2+b (i+1)-b i := by
  let a (i : ℕ) := (5*v i-5)/(1+b i)
  let x (i : ℕ) := if i%2=0 then a (i/2) else (3*a (i/2)+1)/2
  let e (i : ℕ) := if i%2=0 then 1 else 2+b (i/2+1)-b (i/2)
  have ev (i : ℕ) : x (2*i) = a i ∧ e (2*i) = 1 := by
    simp [x,e,show 2*i/2=i by omega]
  have od (i : ℕ) : x (2*i+1) = (3*a i+1)/2 ∧ e (2*i+1)=2+b (i+1)-b i := by
    simp [x,e,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  have marks : Marks x e := by
    constructor
    · intro i
      have := p.2 (i/2)
      unfold e
      split <;> omega
    intro i
    rcases Nat.even_or_odd i with ⟨n,h⟩|⟨n,h⟩
    · rw [show i=2*n by omega,(ev n).2,(ev n).1,(od n).1]
      have := p.2 n
      have := large p n
      unfold a
      rcases (show b n = 0 ∨ b n = 1 by omega) with z|z <;> rw [z] <;> norm_num <;> omega
    · rw [show i=2*n+1 by omega,(od n).2,(od n).1,
        show 2*n+1+1=2*(n+1) by omega,(ev (n+1)).1]
      have := large p n
      have := p.2 n
      have := p.2 (n+1)
      unfold a
      rcases (show b n = 0 ∨ b n = 1 by omega) with z|z <;>
        rcases (show b (n+1) = 0 ∨ b (n+1) = 1 by omega) with r|r <;>
        rw [z,r] <;> norm_num <;> omega
  have h0 : x 0 = (5*v 0-5)/(1+b 0) := by simp [x,a]
  have bits (i : ℕ) : b i=0 ∨ b i=1 := by have := p.2 i; omega
  refine ⟨x,e,h0,marks,paired ⟨3,fun i => ?_⟩ (fun i => (ev i).2),
    b,bits,fun i => (ev i).2,fun i => (od i).2⟩
  have := p.2 (i/2+1)
  unfold e
  split <;> omega

theorem mark_light (p : Packets m v b) :
    ∃ x e, x 0 = (5*v 0-5)/(1+b 0) ∧ Marks x e ∧ Light (-2) e := by
  obtain ⟨x,e,eq,h,u,_⟩ := mark_light_shape p
  exact ⟨x,e,eq,h,u⟩

theorem visitor_shape (hx : Marks x e) (hu : HasUnboundedOrbit (x 0)) (g : Packet e) :
    ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Light (-2) f ∧
    ∃ b : ℕ → ℕ, (∀ i, b i=0 ∨ b i=1) ∧
      (∀ i, f (2*i)=1) ∧ ∀ i, f (2*i+1)=2+b (i+1)-b i := by
  let v (i : ℕ) := (x (2*i)+5)/2
  let b (i : ℕ) := e (2*i)-1
  have p : Packets (x 0) v b := HLAlternatingPrice.from_gaps hx g
  obtain ⟨y,f,eq,hy,light,shape⟩ := mark_light_shape p
  have unb := (HLAlternatingPrice.visitor p hu (HLScopeCommon.pos_shift hx 0)).1
  refine ⟨y,f,hy,?_,light,shape⟩
  rw [eq]
  rcases (show b 0=0 ∨ b 0=1 by have := p.2 0; omega) with h|h
  · simpa [h] using unb
  have ev : Even (5*v 0-5) := by
    rw [Nat.even_iff]
    have := p.2 0
    have := large p 0
    omega
  have hit : shortcutStep^[0] ((5*v 0-5)/(1+b 0)) =
      shortcutStep^[1] (5*v 0-5) := by simp [shortcutStep,ev,h]
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr
  intro m
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp unb
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp m)

theorem visitor_light (hx : Marks x e) (hu : HasUnboundedOrbit (x 0)) (g : Packet e) :
    ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Light (-2) f := by
  obtain ⟨y,f,h,u,l,_⟩ := visitor_shape hx hu g
  exact ⟨y,f,h,u,l⟩

#print axioms mark_light_shape
#print axioms visitor_shape
#print axioms paired
#print axioms mark_light
#print axioms visitor_light

end CollatzConjecture.HLMinusTwo
