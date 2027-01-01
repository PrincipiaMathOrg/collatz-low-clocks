import Collatz.Ledger.PowerPairedGapSite

/-!
# Arithmetic exclusion at rational controls for S46

A word at p/D can be applied to every positive integer with the
matching binary address. At a negative centre -p/D its inverse
instead applies to every matching ternary address.
-/
namespace CollatzConjecture.PowerPairedControls
open PowerPairedGaps (Data U Reverse)
open PowerCofactorJoins (B)
open PowerPairedLists (Chosen)
open PowerLeftRay (iterate)
set_option maxHeartbeats 5200000
set_option maxRecDepth 64000

variable {D p a b c h k j r t v n K : ℕ} {s : Data}

/-- h shortcut clocks with r odd. -/
def Fwd (D a b h r : ℕ) : Prop := ∀ n v,
    D*n=a+2^h*v → D*shortcutStep^[h] n=b+3^r*v

/-- Recover a positive predecessor. The reference numerator has negative sign. -/
def Rev (D a b h r : ℕ) : Prop := ∀ n v, 0<n →
    D*n+b=3^r*v → ∃ z, 0<z ∧ shortcutStep^[h] z=n ∧ D*z+a=2^h*v

theorem Fwd.zero (D a : ℕ) : Fwd D a a 0 0 := by simp [Fwd]
theorem Rev.zero (D a : ℕ) : Rev D a a 0 0 :=
  fun n _ p t => ⟨n,p,rfl,t⟩

theorem Fwd.append (f : Fwd D a b h r) (g : Fwd D b c k j) :
    Fwd D a c (h+k) (r+j) := by
  intro n v e
  have q := f n (2^k*v) (by rwa [← mul_assoc,← pow_add])
  rw [add_comm h,Function.iterate_add_apply,add_comm r,pow_add,mul_assoc]
  exact g _ _ (by rw [q]; ring)

theorem Rev.append (f : Rev D a b h r) (g : Rev D b c k j) :
    Rev D a c (h+k) (r+j) := by
  intro n v p e
  obtain ⟨x,o,w,d⟩:=g n (3^r*v) p (by rwa [← mul_assoc,← pow_add,add_comm j])
  obtain ⟨y,o',w',d'⟩:=f x (2^k*v) o (by rw [d]; ring)
  exact ⟨y,o',by rw [add_comm h,Function.iterate_add_apply,w',w],
    by rw [d',pow_add,mul_assoc]⟩

theorem Fwd.repeat_word (f : Fwd D a a h r) (l : ℕ) :
    Fwd D a a (h*l) (r*l) := by
  induction l with
  | zero => simpa using Fwd.zero D a
  | succ l ih => rw [Nat.mul_succ,Nat.mul_succ]; exact ih.append f

theorem Rev.repeat_word (f : Rev D a a h r) (l : ℕ) :
    Rev D a a (h*l) (r*l) := by
  induction l with
  | zero => simpa using Rev.zero D a
  | succ l ih => rw [Nat.mul_succ,Nat.mul_succ]; exact ih.append f

theorem Fwd.half (o : D%2=1) (e : a=2*b) : Fwd D a b 1 0 := by
  intro n v g
  have r:=congrArg (· % 2) g
  rw [Nat.mul_mod,o] at r
  have u : n%2=0 := by omega
  rw [Function.iterate_one,shortcutStep,ite_eq_left (Nat.even_iff.mpr u)]
  have j : D*n=2*(D*(n/2)) := by
    rw [mul_left_comm,show 2*(n/2)=n by omega]
  omega

theorem Fwd.odd (o : D%2=1) (e : 3*a+D=2*b) : Fwd D a b 1 1 := by
  intro n v g
  have r:=congrArg (· % 2) g
  rw [Nat.mul_mod,o] at r
  have u : n%2=1 := by omega
  rw [Function.iterate_one,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  have j : 3*(D*n)+D=2*(D*((3*n+1)/2)) := by
    rw [mul_left_comm 2 D,show 2*((3*n+1)/2)=3*n+1 by omega]
    ring
  omega

theorem Rev.half (e : a=2*b) : Rev D a b 1 0 := by
  intro n v p g
  refine ⟨2*n,by omega,?_,?_⟩
  · simp [shortcutStep]
  rw [mul_left_comm]
  omega

theorem Rev.odd (o : D%3≠0) (e : 3*a=2*b+D) : Rev D a b 1 1 := by
  intro n v p g
  have r:=congrArg (· % 3) g
  rw [Nat.add_mod,Nat.mul_mod D n] at r
  have u : n%3=2 := by
    have z : D%3=1 ∨ D%3=2 := by omega
    rcases z with h|h <;> rw [h] at r <;> omega
  let z:=(2*n-1)/3
  have a₀ : 3*z+1=2*n := by unfold z; omega
  refine ⟨z,by omega,?_,?_⟩
  · rw [Function.iterate_one,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have j : 3*(D*z)+D=2*(D*n) := by
    calc
      _ = D*(3*z+1) := by ring
      _ = _ := by rw [a₀]; ring
  omega

/-- The arithmetic word checker is independent of the lift size. -/
def word (neg : Bool) (D : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | p,0 => some (p,0)
  | p,k+1 =>
    if p%2=0 then word neg D (p/2) k
    else if neg && decide (3*p<D) then none
    else (word neg D (if neg then (3*p-D)/2 else (3*p+D)/2) k).map
      (fun z => (z.1,z.2+1))

theorem forward (o : D%2=1) (e : word false D p h=some (a,r)) : Fwd D p a h r := by
  induction h generalizing p r with
  | zero =>
    simp [word] at e
    obtain ⟨rfl,rfl⟩:=e
    exact Fwd.zero _ _
  | succ k ih =>
    by_cases j : p%2=0
    · simp only [word,ite_eq_left j] at e
      simpa only [zero_add,add_comm 1 k] using
        (Fwd.half o (show p=2*(p/2) by omega)).append (ih e)
    simp [word,j] at e
    obtain ⟨v,z,rfl⟩:=e
    simpa only [add_comm 1 k,add_comm 1 v] using
      (Fwd.odd o (show 3*p+D=2*((3*p+D)/2) by omega)).append (ih z)

theorem reverse (o : D%2=1) (u : D%3≠0) (e : word true D p h=some (a,r)) : Rev D p a h r := by
  induction h generalizing p r with
  | zero =>
    simp [word] at e
    obtain ⟨rfl,rfl⟩:=e
    exact Rev.zero _ _
  | succ k ih =>
    by_cases j : p%2=0
    · simp only [word,ite_eq_left j] at e
      simpa only [zero_add,add_comm 1 k] using
        (Rev.half (show p=2*(p/2) by omega)).append (ih e)
    have l : D≤3*p := by
      by_contra! z
      simp [word,j,z] at e
    simp [word,j,not_lt.mpr l] at e
    obtain ⟨v,z,rfl⟩:=e
    simpa only [add_comm 1 k,add_comm 1 v] using
      (Rev.odd u (show 3*p=2*((3*p-D)/2)+D by omega)).append (ih z)

#print axioms Fwd.append
#print axioms Rev.append
#print axioms Fwd.repeat_word
#print axioms Rev.repeat_word
#print axioms forward
#print axioms reverse
end CollatzConjecture.PowerPairedControls
