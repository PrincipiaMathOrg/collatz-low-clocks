import Collatz.Ledger.PowerMovingIndex

/-!
# A single earlier parameter for a block of larger ones

Different members of a finite list can have independent seeds, speeds
and output formulas. The clock and period are uniform over all the seeds.
-/

namespace CollatzConjecture.PowerMovingIndex
open PowerUniformRotation (Dense Equal Together)
open Row314CriticalTransfer (Inv)
set_option maxHeartbeats 6000000
set_option maxRecDepth 54000

variable {A B : ℕ → ℕ → Prop} {U : ℕ → ℕ} {p a N J K r : ℕ}

theorem both (f : Dense A) (g : Dense B) : Dense (fun z j => A z j ∧ B z j) := by
  refine ⟨fun e l => ⟨f.1 e.1 l,g.1 e.2 l⟩,fun s j => ?_⟩
  obtain ⟨k,h,r,b,u⟩:=f.2 s j
  obtain ⟨l,m,q,c,v⟩:=g.2 (s+2^j*r) (j+k)
  refine ⟨k+l,max h m,r+2^k*q,PowerWindowDense.within b c,fun n => ?_⟩
  rw [show r+2^k*q+2^(k+l)*n=r+2^k*(q+2^l*n) by rw [pow_add];ring]
  refine ⟨f.1 (u _) (le_max_left ..),?_⟩
  rw [show s+2^j*(r+2^k*(q+2^l*n))=s+2^j*r+2^(j+k)*(q+2^l*n) by rw [pow_add];ring]
  exact g.1 (v n) (le_max_right ..)

def Flexible (U : ℕ → ℕ) := ∀ d, Dense (Equal (fun z => U (3^d*z)) U)
def Band (U : ℕ → ℕ) (p N z J : ℕ) :=
  ∀ i, i<N → Equal (fun y => U (3^(2*p*(i+1))*y)) U z J

theorem band (v : Flexible U) (p N : ℕ) : Dense (Band U p N) := by
  induction N with
  | zero =>
    refine ⟨fun _ _ i a => (Nat.not_lt_zero _ a).elim,fun _ _ => ?_⟩
    exact ⟨0,0,0,by decide,fun _ _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ n ih =>
    have f:=both ih (v (2*p*(n+1)))
    refine ⟨fun g b i l => Equal.longer (g i l) b,fun s j => ?_⟩
    obtain ⟨k,h,r,b,c⟩:=f.2 s j
    refine ⟨k,h,r,b,fun w i l => ?_⟩
    by_cases a : i=n
    · subst i;exact (c w).2
    exact (c w).1 i (by omega)

def Often (K : ℕ) (A : ℕ → Prop) :=
  ∀ H, ∃ r, H≤r ∧ r<H+2^K ∧ ∀ t, A (r+2^K*t)

theorem Often.map {A B : ℕ → Prop} (o : Often K A) (f : ∀ r, A r → B r) : Often K B := by
  intro H
  obtain ⟨r,a,b,g⟩:=o H
  exact ⟨r,a,b,fun t => f _ (g t)⟩

theorem uniform (U : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (M N : ℕ)
    (v : ∀ i, i<M → Flexible (U i)) (pos : ∀ i, i<M → 0<p i) :
    ∃ K J, ∀ a : ℕ → ℕ, (∀ i, i<M → Odd (a i)) →
      Often K (fun r => ∀ i, i<M → Band (U i) (p i) N (scale (p i) (a i) r) J) := by
  obtain ⟨K,J,f⟩:=PowerUniformRotation.together (G:=fun i => Band (U i) (p i) N)
    (d:=p) M (fun i b => band (v i b) (p i) N) pos
  exact ⟨K,J,fun z a H => PowerUniformRotation.after f z a H⟩

def Echo (C : (ℕ → Prop) → ℕ → Prop) (x : ℕ → ℕ) (N r : ℕ) :=
  ∀ i, i<N → x r < x (r+(i+1)) ∧
    ∀ P : ℕ → Prop, Inv P → (C P (x r) ↔ C P (x (r+(i+1))))

def Uses (C : (ℕ → Prop) → ℕ → Prop) (x U : ℕ → ℕ) (p a : ℕ) :=
  StrictMono x ∧ ∀ (P : ℕ → Prop), Inv P → ∀ n m,
    (P (U (scale p a n)) ↔ P (U (scale p a m))) → (C P (x n) ↔ C P (x m))

theorem transfer {C : (ℕ → Prop) → ℕ → Prop} {x : ℕ → ℕ}
    (g : Uses C x U p a) (b : Band U p N (scale p a r) J) : Echo C x N r := by
  intro i l
  refine ⟨g.1 (by omega),fun P e => g.2 P e _ _ ?_⟩
  rw [next p a r (i+1)]
  exact ((b i l).agree e).symm

theorem single (f : Flexible U) (h : 0<p) (N : ℕ) :
    ∃ K J, ∀ a, Odd a → Often K (fun n => Band U p N (scale p a n) J) := by
  obtain ⟨k,j,w⟩:=uniform (fun _ => U) (fun _ => p) 1 N (fun _ _ => f) (fun _ _ => h)
  exact ⟨k,j,fun a o => (w (fun _ => a) (fun _ _ => o)).map (fun _ c => c 0 (by decide))⟩

#print axioms both
#print axioms band
#print axioms uniform
#print axioms transfer
#print axioms single
end CollatzConjecture.PowerMovingIndex
