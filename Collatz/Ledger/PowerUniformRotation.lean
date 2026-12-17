import Collatz.Ledger.PowerWindowDense

/-!
# A rotation bound uniform over starting values

Select the exponent and time bounds before the odd starting value.
Only the residue of the successful shift must depend on that value.
-/

namespace CollatzConjecture.PowerUniformRotation
open PowerWindowDense (Mode rotate even_power)
set_option maxHeartbeats 5000000
set_option maxRecDepth 44000

def Dense (G : ℕ → ℕ → Prop) :=
  (∀ {x J L}, G x J → J≤L → G x L) ∧
  ∀ s j : ℕ, ∃ k J r : ℕ, r<2^k ∧ ∀ v, G (s+2^j*(r+2^k*v)+1) J

def Rotates (G : ℕ → ℕ → Prop) (b K J : ℕ) :=
  ∀ a : ℕ, Odd a → ∃ r<2^K, ∀ t, G (a*b^(r+2^K*t)) J

variable {G : ℕ → ℕ → Prop} {n j b d a k r q : ℕ}

private theorem bound (V : ℕ → ℕ → ℕ → Prop) (h : ∀ s, ∃ k J, V s k J) (n : ℕ) :
    ∃ K L, ∀ s<n, ∃ k≤K, ∃ J≤L, V s k J := by
  induction n with
  | zero => exact ⟨0,0,fun _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ n ih =>
    obtain ⟨K,L,f⟩:=ih
    obtain ⟨i,m,w⟩:=h n
    refine ⟨max K i,max L m,fun s a => ?_⟩
    by_cases e : s=n
    · subst s
      exact ⟨i,le_max_right _ _,m,le_max_right _ _,w⟩
    obtain ⟨k,c,J,l,g⟩:=f s (by omega)
    exact ⟨k,c.trans (le_max_left _ _),J,l.trans (le_max_left _ _),g⟩

/-- Compensate for the existing high digits without using negative parameters. -/
theorem carry (q : ℕ) (h : r<n) : ∃ c<n, ∃ l, q+c=r+n*l := by
  have m:=Nat.mod_add_div q n
  have u:=Nat.mod_lt q (by omega : 0<n)
  by_cases p : q%n≤r
  · exact ⟨r-q%n,by omega,q/n,by omega⟩
  exact ⟨r+n-q%n,by omega,q/n+1,by rw [Nat.mul_succ];omega⟩

theorem digits (a j : ℕ) (p : 0<a) :
    ∃ s<2^j, ∃ q, a=s+2^j*q+1 :=
  ⟨(a-1)%2^j,Nat.mod_lt _ (by positivity),(a-1)/2^j,by rw [Nat.mod_add_div];omega⟩

theorem put (m : Mode j b) (e : Odd b) (o : Odd a) {s : ℕ}
    (u : a=s+2^j*q+1) (l : r<2^k) :
    ∃ i<2^k, ∀ t, ∃ v, a*b^(i+2^k*t)=s+2^j*(r+2^k*v)+1 := by
  obtain ⟨c,p,z,g⟩:=carry q l
  obtain ⟨i,h,f⟩:=rotate m e o k c p
  refine ⟨i,h,fun t => ?_⟩
  obtain ⟨w,x⟩:=f t
  refine ⟨z+w,?_⟩
  calc
    _ = s+2^j*((q+c)+2^k*w)+1 := by rw [x,u];ring
    _ = _ := by rw [g];ring

theorem uniform (g : Dense G) (m : Mode j b) (e : Odd b) :
    ∃ K J, Rotates G b K J := by
  let V:=fun s k J : ℕ => ∃ r<2^k, ∀ v, G (s+2^j*(r+2^k*v)+1) J
  obtain ⟨K,L,f⟩:=bound V (fun s => g.2 s j) (2^j)
  refine ⟨K,L,fun a o => ?_⟩
  have y : 0<a := by have := Nat.odd_iff.mp o;omega
  obtain ⟨s,l,q,u⟩:=digits a j y
  obtain ⟨k,p,J,v,r,h,c⟩:=f s l
  obtain ⟨i,a₁,t⟩:=put m e o u h
  refine ⟨i,lt_of_lt_of_le a₁ (Nat.pow_le_pow_right (by decide) p),fun n => ?_⟩
  obtain ⟨z,w⟩:=t (2^(K-k)*n)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le p] at w
  rw [w]
  exact g.1 (c z) v

theorem powers (g : Dense G) (p : 0<d) : ∃ K J, Rotates G (3^(2*d)) K J := by
  obtain ⟨_,m⟩:=even_power p
  exact uniform g m ((by decide : Odd (3:ℕ)).pow)

#print axioms carry
#print axioms put
#print axioms uniform
#print axioms powers
end CollatzConjecture.PowerUniformRotation
