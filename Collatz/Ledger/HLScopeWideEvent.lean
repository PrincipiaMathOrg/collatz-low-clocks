import Collatz.Ledger.HLScopeWideCode

/-! # Compression through variable positive jumps -/

namespace CollatzConjecture.HLScopeWide

open HLScopeFilter HLPriority HLScopeRange
open HLScopeHoles (Response response)
open HLScopeField (Light)

variable {x e P X Q : Seq} {m s C d j : ℕ} {z : ℂ}

theorem Pulse.compress {F : Type} [Field F] {a b : F} (q : Pulse e P)
    (h : Response a b e) (ne : a ≠ b) :
    ∃ V : ℕ → F, (Set.range V).Finite ∧
      ∀ i g : ℕ, P (i+1)=P i+g → V i=1+b*a^(g-1)*V (i+1) := by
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
  refine ⟨fun n => V (P n),?_,k⟩
  · apply (f.image (fun y => ((1-a)*y-1)/(b-a))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨P i,rfl⟩,rfl⟩

theorem Pulse.response (q : Pulse e P) (h : Light (2*z) e) (nz : z≠0) :
    ∃ V : ℕ → ℂ, (Set.range V).Finite ∧
      ∀ i g : ℕ, P (i+1)=P i+g → V i=1+2/z^g*V (i+1) := by
  have b (n : ℕ) (p : 0 < n) : 2/z*(1/z)^(n-1)=2/z^n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [Nat.succ_sub_one,div_pow,one_pow,pow_succ]
    field_simp
  obtain ⟨V,f,t⟩ := q.compress (HLScopeHoles.response h nz) (fun g => by
    have v := (div_left_inj₀ nz).mp g
    norm_num at v)
  refine ⟨V,f,fun i g eq => ?_⟩
  have l : P i < P (i+1) := q.inc (Nat.lt_succ_self i)
  rw [eq] at l
  rw [← b g (by omega)]
  exact t _ _ eq

def extra (X Q : Seq) (i : ℕ) := X (Q (i+1))-X (Q i)
def gap (Q : Seq) (i : ℕ) := Q (i+1)-Q i

theorem Model.repeat_extra (c : Model e P X Q m s C d j) (k i : ℕ) :
    extra X Q (m*k+i)=extra X Q i := by
  unfold extra
  rw [show m*k+i+1=i+1+m*k by omega,Nat.add_comm (m*k) i,c.lap,c.lap]
  omega

theorem Model.gap_eq (c : Model e P X Q m s C d j) (i : ℕ) :
    Q (i+1)=Q i+gap Q i :=
  (Nat.add_sub_of_le (c.inc (Nat.lt_succ_self i)).le).symm

theorem Model.extra_eq (c : Model e P X Q m s C d j) (i : ℕ) :
    X (Q (i+1))=X (Q i)+extra X Q i :=
  (Nat.add_sub_of_le (c.mono (c.inc (Nat.lt_succ_self i)).le)).symm

theorem Model.wide (c : Model e P X Q m s C d j) (i : ℕ) :
    2*s ≤ extra X Q i := by
  have := c.extra_eq i
  have := c.jump i
  omega

theorem Model.small (c : Model e P X Q m s C d j) (i : ℕ) :
    gap Q i ≤ d+j := by
  have t := c.inc.monotone (show i+1 ≤ i+m by have := c.pm; omega)
  have := c.spans i
  have := c.gap_eq i
  omega

def State (s : ℕ) (X Q : Seq) (z : ℂ) (W : ℕ → ℂ) : Prop :=
  ∀ i, W i=1-1/z^extra X Q i + (1/z^extra X Q i)*rate s z^gap Q i*W (i+1)

theorem Model.state (c : Model e P X Q m s C d j) (h : Light (2*z) e) (nz : z≠0) :
    ∃ W : ℕ → ℂ, (Set.range W).Finite ∧ State s X Q z W := by
  obtain ⟨V,f,t⟩ := c.code.response h nz
  let p := rate s z
  have np : p≠0 := div_ne_zero two_ne_zero (pow_ne_zero _ nz)
  let Y (i : ℕ) := (1-(1-p)*V i)/p
  have flat (i k : ℕ) (le : Q i+1+k ≤ Q (i+1)) :
      Y (Q i+1)=p^k*Y (Q i+1+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let a := Q i+1+k
      have st : P (a+1)=P a+s := by
        rw [c.grid,c.grid,c.flat i a (by unfold a; omega) (by unfold a; omega),
          c.flat i (a+1) (by unfold a; omega) (by unfold a; omega)]
        ring
      have v : Y a=p*Y (a+1) := by
        have w : V a = 1+p*V (a+1) := t a _ st
        unfold Y
        rw [w]
        ring
      rw [ih (by omega),← Nat.add_assoc (Q i+1) k 1,pow_succ,mul_assoc]
      exact congrArg (p^k * ·) v
  refine ⟨fun i => Y (Q i),?_,fun i => ?_⟩
  · apply (f.image (fun u => (1-(1-p)*u)/p)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨Q i,rfl⟩,rfl⟩
  have l : Q i < Q (i+1) := c.inc (Nat.lt_succ_self i)
  have r : P (Q i+1)=P (Q i)+(s+extra X Q i) := by
    rw [c.grid,c.grid,c.flat i (Q i+1) (by omega) l,c.extra_eq i]
    ring
  let w := 1/z^extra X Q i
  have q : V (Q i)=1+p*w*V (Q i+1) := by
    rw [t _ _ r,pow_add]
    unfold p w rate
    field_simp
  have v : Y (Q i)=1-w+w*p*Y (Q i+1) := by
    unfold Y
    rw [q]
    field_simp
    ring
  have eq := c.gap_eq i
  have g := flat i (gap Q i-1) (by omega)
  rw [show Q i+1+(gap Q i-1)=Q (i+1) by omega] at g
  change Y (Q i)=1-w+w*p^gap Q i*Y (Q (i+1))
  rw [v,g,show p^gap Q i=p*p^(gap Q i-1) by rw [← pow_succ']; congr 1; omega]
  ring

#print axioms Pulse.compress
#print axioms Model.state

end CollatzConjecture.HLScopeWide
