import Collatz.Ledger.HLScopeHoleCode

/-! # Repeated compression of a finite affine itinerary over any field -/

namespace CollatzConjecture.HLScopeHoles

open HLScopeFilter HLPriority HLScopeDichotomy HLTwoDistances
open HLScopeBands (flag)

variable {x e P Q : Seq} {s c d j r : ℕ}
variable {F : Type} [Field F] {a b z : F}

def Response (a b : F) (e : Seq) : Prop :=
  ∃ U : ℕ → F, (Set.range U).Finite ∧ ∀ n,
    (e n=1 → U n=1+a*U (n+1)) ∧ (e n=2 → U n=1+b*U (n+1))

theorem response [CharZero F] (h : HLScopeField.Light (2*z) e) (nz : z ≠ 0) :
    Response (1/z) (2/z) e := by
  obtain ⟨_,U,f,w⟩ := h
  refine ⟨U,f,fun i => ?_⟩
  constructor <;> intro p <;> have t := w i <;> rw [p] at t <;>
    field_simp <;> linear_combination t/2

theorem Response.compress (h : Response a b e) (q : Code e P s r) (ne : a ≠ b) :
    Response (b*a^(s-1)) (b*a^(r-1)) (flag P r) := by
  obtain ⟨U,f,w⟩ := h
  let V (i : ℕ) := ((1-a)*U i-1)/(b-a)
  have flat (i m : ℕ) (le : P i+1+m ≤ P (i+1)) :
      V (P i+1)=a^m*V (P i+1+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have t := (w (P i+1+m)).1 (q.one i _ (by omega) (by omega))
      rw [ih (by omega),← Nat.add_assoc (P i+1) m 1,pow_succ,mul_assoc]
      apply congrArg (a^m * ·)
      unfold V
      rw [t]
      ring
  have k (i g : ℕ) (p : P (i+1)=P i+g) :
      V (P i)=1+b*a^(g-1)*V (P (i+1)) := by
    have t : V (P i)=1+b*V (P i+1) := by
      have : b-a ≠ 0 := sub_ne_zero.mpr ne.symm
      unfold V
      rw [(w _).2 (q.two i)]
      field_simp
      ring
    have l : P i < P (i+1) := q.inc (Nat.lt_succ_self i)
    rw [p] at l
    have v := flat i (g-1) (by rw [p]; omega)
    rw [show P i+1+(g-1)=P (i+1) by rw [p]; omega] at v
    rw [t,v,mul_assoc]
  refine ⟨fun n => V (P n),?_,fun n => ?_⟩
  · apply (f.image (fun y => ((1-a)*y-1)/(b-a))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨P i,rfl⟩,rfl⟩
  unfold flag
  split
  · rename_i v
    exact ⟨by omega,fun _ => k n r v⟩
  rename_i v
  exact ⟨fun _ => k n s ((q.step n).resolve_right v),by omega⟩

theorem first [CharZero F] (h : HLScopeField.Light (2*z) e)
    (q : Code e P s r) (nz : z ≠ 0) :
    Response (2/z^s) (2/z^r) (flag P r) := by
  have b (n : ℕ) (p : 0 < n) : 2/z*(1/z)^(n-1)=2/z^n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [Nat.succ_sub_one,div_pow,one_pow,pow_succ]
    field_simp
  have t := (response h nz).compress q (fun g => by
    have v := (div_left_inj₀ nz).mp g
    norm_num at v)
  rwa [b _ q.pos,b _ (q.pos.trans q.lt)] at t

theorem Hole.twice [CharZero F] (a : Hole e P Q s c d j)
    (h : HLScopeField.Light (2*z) e) (nz : z ≠ 0) (ne : 2/z^s≠2/z^(s+c)) :
    Response (2^d/z^(s*d+c)) (2^(d+j)/z^(s*d+c+s*j)) (flag Q (d+j)) := by
  have v (n : ℕ) (p : 0 < n) : 2/z^(s+c)*(2/z^s)^(n-1)=2^n/z^(s*n+c) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [Nat.succ_sub_one,div_pow,pow_succ (2:F),Nat.mul_succ,pow_add z (s*m+s) c,
      pow_add z (s*m) s,pow_mul,pow_add z s c]
    field_simp
  have b := (first h a.src nz).compress a.sub ne
  rw [v _ a.sub.pos,v _ (a.sub.pos.trans a.sub.lt),
    show s*(d+j)+c=s*d+c+s*j by ring] at b
  exact b

def Branch (Q : Seq) (d n : ℕ) : Prop := Q (n+1)=Q n+d

theorem branch (q : Code e Q d (d+j)) (h : Response a b (flag Q (d+j))) :
    ∃ W : ℕ → F, (Set.range W).Finite ∧
      ∀ i, Branch Q d i ∧ W i=1+a*W (i+1) ∨ ¬ Branch Q d i ∧ W i=1+b*W (i+1) := by
  obtain ⟨W,f,w⟩ := h
  refine ⟨W,f,fun i => ?_⟩
  unfold Branch
  rcases q.step i with p|p
  · have : Q (i+1)≠Q i+(d+j) := by have := q.lt; omega
    exact Or.inl ⟨p,(w i).1 (by simp [flag,this])⟩
  exact Or.inr ⟨by have := q.lt; omega,(w i).2 (by simp [flag,p])⟩

#print axioms Response.compress
#print axioms Hole.twice
#print axioms branch

end CollatzConjecture.HLScopeHoles
