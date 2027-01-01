import Collatz.Ledger.PowerLateMarkers

/-!
# Reading two different gap words from a finite sequence of affine relations

The induction runs backwards for divisibility. If the last partner is
integral, the edge identity first forces integrality at the preceding
vertex, then forces the correct odd step and all the halvings.
-/

namespace CollatzConjecture.PowerGapClocks
open Function
open PowerLateMarkers (Mark)
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

def Gap (x e y : ℕ) := x%2=1 ∧ 0 < e ∧ 3*x+1=2^e*y ∧ y%2=1

inductive Walk : ℕ → List ℕ → ℕ → Prop
  | nil (x) : Walk x [] x
  | cons {x e y w z} : Gap x e y → Walk y w z → Walk x (e::w) z

def AtLeast (x n y : ℕ) := ∃ k : ℕ, n ≤ k ∧ collatzStep^[k] x=y

structure Frame where
  p : ℕ
  d : ℕ
deriving DecidableEq

def val (C : ℕ) (a : Frame) (x : ℕ) := C*(x-1)+a.p
def Fits (C : ℕ) (a : Frame) (x u : ℕ) := val C a x=2^a.d*u

def Edge (C : ℕ) (a : Frame) (e : ℕ) (b : Frame) :=
  a.d < e+b.d ∧ 3*a.p+2^a.d+2^e*C=4*C+2^e*b.p
instance (C : ℕ) (a : Frame) (e : ℕ) (b : Frame) : Decidable (Edge C a e b) := by
  unfold Edge;infer_instance

inductive Path (C : ℕ) : Frame → List ℕ → Frame → Prop
  | nil (a) : Path C a [] a
  | cons {a e b w c} : Edge C a e b → Path C b w c → Path C a (e::w) c

variable {C e f i j x y z u v r : ℕ} {a b c : Frame} {w t : List ℕ}

theorem AtLeast.cons (g : AtLeast x 1 y) (h : AtLeast y i z) :
    AtLeast x (i+1) z := by
  obtain ⟨p,k,l⟩:=g
  obtain ⟨q,m,n⟩:=h
  exact ⟨q+p,by omega,by rw [iterate_add_apply,l,n]⟩

theorem halves (e v : ℕ) : collatzStep^[e] (2^e*v)=v := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,show 2^e*2*v=2*(2^e*v) by ring,iterate_succ_apply]
    have l (n : ℕ) : collatzStep (2*n)=n := by simp [collatzStep]
    rw [l,ih]

theorem one (p : x%2=1) (g : 3*x+1=2^e*y) : AtLeast x 1 y := by
  refine ⟨e+1,by omega,?_⟩
  have a : collatzStep x=3*x+1 := by simp [collatzStep,Nat.even_iff,p]
  rw [iterate_succ_apply,a,g,halves]

theorem original (l : Walk x w y) : AtLeast x w.length y := by
  induction l with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons e _ ih => exact (one e.1 e.2.2.1).cons ih

theorem identity (l : Gap x e y) (g : Edge C a e b) :
    3*val C a x+2^a.d=2^e*val C b y := by
  obtain ⟨o,_,d,h⟩:=l
  have i : x-1+1=x := by omega
  have j : y-1+1=y := by omega
  have r:=g.2
  have s:=congrArg (C * ·) d
  rw [← i,← j] at s
  unfold val
  linarith only [r,s]

theorem integral (h : a.d < e+b.d) (g : 3*r+2^a.d=2^e*(2^b.d*v)) :
    ∃ u, r=2^a.d*u ∧ AtLeast u 1 v := by
  rw [←mul_assoc,←pow_add] at g
  obtain ⟨f,hf⟩:=Nat.exists_eq_add_of_le (le_of_lt h)
  have p : 0 < f := by omega
  rw [hf,pow_add,mul_assoc] at g
  have v0 : 2^a.d ∣ 3*r :=
    (Nat.dvd_add_iff_left (dvd_refl _ : 2^a.d ∣ 2^a.d)).mpr (by rw [g];exact dvd_mul_right _ _)
  have cop : Nat.Coprime (2^a.d) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨u,c⟩:=cop.dvd_of_dvd_mul_left v0
  refine ⟨u,c,?_⟩
  have q : 3*u+1=2^f*v := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a.d)
    rw [← g,c];ring
  apply one _ q
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ,show 2^m*2*v=2*(2^m*v) by ring] at q
  omega

theorem back (g : Edge C a e b) (l : Gap x e y) (h : Fits C b y v) :
    ∃ u, Fits C a x u ∧ AtLeast u 1 v := by
  have f:=identity l g
  rw [show val C b y=2^b.d*v from h] at f
  exact integral g.1 f

theorem partner (p : Path C a w b) (l : Walk x w y) (h : Fits C b y v) :
    ∃ u, Fits C a x u ∧ AtLeast u w.length v := by
  induction p generalizing x with
  | nil =>
    cases l
    exact ⟨_,h,0,le_rfl,rfl⟩
  | cons g _ ih =>
    cases l with
    | cons r t =>
      obtain ⟨n,j,d⟩:=ih t h
      obtain ⟨m,k,f⟩:=back g r j
      exact ⟨m,k,f.cons d⟩

theorem Path.append (p : Path C a w b) (q : Path C b t c) :
    Path C a (w++t) c := by
  induction p with
  | nil => exact q
  | cons g _ ih => exact .cons g (ih q)

theorem Path.loop (g : Edge C a e a) (n : ℕ) : Path C a (List.replicate n e) a := by
  induction n with
  | zero => exact .nil _
  | succ n ih => rw [List.replicate_succ];exact .cons g ih

theorem mark (x0 : 0 < x) (g : 5 ≤ C) (p : Path C a w ⟨C,0⟩) (l : Walk x w y)
    (u : ℕ) (f : ∀ v, Fits C a x v → v=u) : Mark x u C w.length := by
  obtain ⟨i,k,h⟩:=original l
  have q : 0 < y := h ▸ iterate_collatzStep_pos x0 i
  have e : Fits C ⟨C,0⟩ y (C*y) := by
    simp only [Fits,val,pow_zero,one_mul]
    calc
      _ = C*(y-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel q]
  obtain ⟨v,r,j,d,b⟩:=partner p l e
  exact ⟨i,j,C,k,d,g,le_rfl,by rw [← f v r,b,h]⟩

#print axioms original
#print axioms identity
#print axioms integral
#print axioms partner
#print axioms Path.append
#print axioms Path.loop
#print axioms mark
end CollatzConjecture.PowerGapClocks
