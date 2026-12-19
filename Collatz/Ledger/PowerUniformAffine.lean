import Collatz.Ledger.PowerUniformList

/-!
# Uniform rotations of affine meetings

The inputs can be unrelated odd numbers. A common shift makes
each of the prescribed multipliers meet its own base.
-/

namespace CollatzConjecture.PowerUniformRotation
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible every)
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def Equal (U V : ℕ → ℕ) (z J : ℕ) :=
  shortcutStep^[J] (U z)=shortcutStep^[J] (V z)

variable {m d J K z : ℕ} {U V : ℕ → ℕ} {p q : Arm} {P : ℕ → Prop}

theorem Equal.longer (a : Equal U V z J) (b : J≤K) : Equal U V z K := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le b
  unfold Equal at *
  rw [add_comm,Function.iterate_add_apply,Function.iterate_add_apply,a]

theorem Equal.agree (a : Equal U V z J) (i : ∀ x, P x ↔ P (shortcutStep x)) : P (U z) ↔ P (V z) := by
  have h (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (i x).trans (ih _)
  unfold Equal at a
  rw [h J (U z),a]
  exact (h J _).symm

theorem affine (a : 0 < m) (c : Compatible p q)
    (f : ∀ z, U (z+1)=val p (m*z)) (g : ∀ z, V (z+1)=val q (m*z)) :
    Dense (Equal U V) := by
  refine ⟨fun h b => h.longer b,fun s j => ?_⟩
  obtain ⟨d,o,w,e⟩:=Nat.exists_eq_two_pow_mul_odd a.ne'
  obtain ⟨k,r,b,t⟩:=every c (j+d) (m*s) o w
  refine ⟨k,k+(j+d),r,b,fun v => ?_⟩
  have h : m*(s+2^j*(r+2^k*v))=m*s+2^(j+d)*o*(r+2^k*v) := by
    rw [e,pow_add];ring
  unfold Equal
  rw [f,g,h]
  exact t v

def Scaled (m d : ℕ) (z : ℕ) := 1+m*(3^d*z)
def Base (m : ℕ) (z : ℕ) := 1+m*z

def Plus (m d : ℕ) := Equal (Scaled m d) (Base m)
def Minus (d : ℕ) := Equal (fun z => 3^d*z-1) (fun z => z-1)

theorem plus (a : 0 < m) (d : ℕ) : Dense (Plus m d) := by
  let x : Arm:=⟨1+m*3^d,3^d,(by decide : Odd (3:ℕ)).pow⟩
  let y : Arm:=⟨1+m,1,by decide⟩
  have c : Compatible x y := by
    refine ⟨0,d,?_⟩
    simp [x,y]
  apply affine a c
  · intro t
    simp only [x,Scaled,val]
    ring
  intro t
  simp only [y,Base,val]
  ring

theorem minus (d : ℕ) : Dense (Minus d) := by
  refine ⟨fun g l => Equal.longer g l,fun s j => ?_⟩
  obtain ⟨k,r,b,f⟩:=PowerWindowDense.cylinder d s j
  exact ⟨k,j+k,r,b,f⟩

/-- Every target in the finite list meets a single earlier value.
The vector of prescribed shifts may be chosen arbitrarily. -/
theorem family (U : ℕ → ℕ) (density : ∀ d, Dense (Equal (fun z => U (3^d*z)) U))
    (D : ℕ → ℕ) (N : ℕ) (p : ℕ) (b : 0<p) :
    ∃ K J, ∀ a : ℕ, Odd a → ∀ H : ℕ,
      ∃ r, H≤r ∧ r<H+2^K ∧ ∀ t i, i<N →
        let z:=a*(3^(2*p))^(r+2^K*t)
        shortcutStep^[J] (U (3^(D i)*z))=shortcutStep^[J] (U z) := by
  obtain ⟨k,j,f⟩:=together (G:=fun i => Equal (fun z => U (3^(D i)*z)) U)
    (d:=fun _ => p) N (fun i _ => density (D i)) (fun _ _ => b)
  refine ⟨k,j,fun a o H => ?_⟩
  exact after f (fun _ => a) (fun _ _ => o) H

#print axioms Equal.agree
#print axioms affine
#print axioms plus
#print axioms minus
#print axioms family
end CollatzConjecture.PowerUniformRotation
