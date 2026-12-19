import Collatz.Ledger.PowerUniformRotation

/-!
# One progression for arbitrarily many independent rotations

The common modulus and merger clock depend on the gates and speeds,
not on the vector of starting values.
-/

namespace CollatzConjecture.PowerUniformRotation
open PowerWindowDense (within)
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def Together (G : ℕ → ℕ → ℕ → Prop) (d : ℕ → ℕ) (N K J : ℕ) :=
  ∀ a : ℕ → ℕ, (∀ i, i<N → Odd (a i)) → ∃ r<2^K, ∀ t i, i<N →
    G i (a i*(3^(2*d i))^(r+2^K*t)) J

variable {G : ℕ → ℕ → ℕ → Prop} {d : ℕ → ℕ} {N K J : ℕ}

theorem together (N : ℕ) (g : ∀ i, i<N → Dense (G i)) (p : ∀ i, i<N → 0<d i) :
    ∃ K J, Together G d N K J := by
  induction N with
  | zero =>
    exact ⟨0,0,fun _ _ => ⟨0,by decide,fun _ _ a => (Nat.not_lt_zero _ a).elim⟩⟩
  | succ N ih =>
    obtain ⟨k,j,f⟩:=ih (fun i h => g i (by omega)) (fun i h => p i (by omega))
    have a:=p N (by omega)
    obtain ⟨l,m,v⟩:=powers (g N (by omega)) (by positivity : 0<d N*2^k)
    refine ⟨k+l,max j m,fun z o => ?_⟩
    obtain ⟨r,b,y⟩:=f z (fun i h => o i (by omega))
    have c : Odd (z N*(3^(2*d N))^r) :=
      (o N (by omega)).mul ((by decide : Odd (3:ℕ)).pow.pow)
    obtain ⟨u,e,w⟩:=v _ c
    refine ⟨r+2^k*u,within b e,fun t i h => ?_⟩
    rw [show r+2^k*u+2^(k+l)*t=r+2^k*(u+2^l*t) by rw [pow_add];ring]
    by_cases q : i=N
    · subst i
      apply (g N (by omega)).1 _ (le_max_right j m)
      rw [pow_add,←mul_assoc,pow_mul (3^(2*d N)) (2^k),←pow_mul 3 (2*d N) (2^k),mul_assoc 2]
      exact w t
    exact (g i h).1 (y _ i (by omega)) (le_max_left ..)

/-- The first successful rotation can start beyond an arbitrary cutoff. -/
theorem after (f : Together G d N K J) (z : ℕ → ℕ)
    (o : ∀ i, i<N → Odd (z i)) (H : ℕ) :
    ∃ r, H≤r ∧ r<H+2^K ∧ ∀ t i, i<N →
      G i (z i*(3^(2*d i))^(r+2^K*t)) J := by
  obtain ⟨r,b,y⟩:=f (fun i => z i*(3^(2*d i))^H)
    (fun i l => (o i l).mul ((by decide : Odd (3:ℕ)).pow.pow))
  refine ⟨H+r,by omega,by omega,fun t i l => ?_⟩
  rw [add_assoc H,pow_add,←mul_assoc]
  exact y t i l

theorem block (G : ℕ → ℕ → Prop) (g : Dense G) {p : ℕ} (l : 0<p) (N : ℕ) :
    ∃ K J, ∀ a : ℕ, Odd a → ∀ H : ℕ,
      ∃ r, H≤r ∧ r<H+2^K ∧ ∀ t i, i<N →
        G (a*(3^(2*p))^(r+2^K*t+i)) J := by
  obtain ⟨K,J,f⟩:=together (G:=fun _ => G) (d:=fun _ => p) N
    (fun _ _ => g) (fun _ _ => l)
  refine ⟨K,J,fun a o H => ?_⟩
  obtain ⟨r,c,b,h⟩:=after f (fun i => a*(3^(2*p))^i)
    (fun _ _ => o.mul ((by decide : Odd (3:ℕ)).pow.pow)) H
  refine ⟨r,c,b,fun t i e => ?_⟩
  rw [add_comm (r+2^K*t) i,pow_add,←mul_assoc]
  exact h t i e

#print axioms together
#print axioms after
#print axioms block
end CollatzConjecture.PowerUniformRotation
