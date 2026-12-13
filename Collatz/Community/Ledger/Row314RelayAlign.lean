import Collatz.Community.Ledger.Row314RelayTwin

/-!
Bound the two rotations uniformly, by lifting a finite set of residues.
Both output parameters remain within a fixed factor of their input.
-/
namespace CollatzConjecture.Row314RelayAlign
open Row314RelayTwin (rotate)
open Row314RelayPositive (unit_pow)

set_option maxRecDepth 32000
set_option maxHeartbeats 36000000

variable {n x y k j : ℕ}

theorem finite_bound (D : ℕ → ℕ → Prop) (p : ∀ x, x%3≠0 → ∃ j, D x j) (m : ℕ) :
    ∃ k : ℕ, ∀ x, x< m → x%3≠0 → ∃ j, j≤ k ∧ D x j := by
  induction m with
  | zero => exact ⟨0,fun x h => by omega⟩
  | succ m ih =>
    obtain ⟨k,h⟩:=ih
    by_cases a : m%3=0
    · exact ⟨k,fun x e q => h x (by omega) q⟩
    obtain ⟨j,r⟩:=p m a
    refine ⟨k+j,fun x e q => ?_⟩
    by_cases l : x=m
    · subst x
      exact ⟨j,by omega,r⟩
    obtain ⟨t,v,u⟩:=h x (by omega) q
    exact ⟨t,by omega,u⟩

theorem turn (n : ℕ) :
    ∃ k, ∀ x : ℕ, x%3≠0 → ∃ j, j≤ k ∧ ∃ b, 2^j*x=1+3^(n+1)*b := by
  let m:=3^(n+1)
  have a (x : ℕ) (u : x%3≠0) : ∃ j b : ℕ, 2^j*x=1+m*b := by
    obtain ⟨e,h⟩ : ∃ e : ℕ, (2^e*x)%3=1 := by
      by_cases z : x%3=1
      · exact ⟨0,by simpa using z⟩
      exact ⟨1,by simp only [pow_one];omega⟩
    obtain ⟨k,b,g⟩:=rotate (2^e*x) h n
    exact ⟨2*k+e,b,by rw [pow_add,pow_mul,Nat.mul_assoc];exact g⟩
  obtain ⟨k,d⟩:=finite_bound (fun x j => ∃ b, 2^j*x=1+m*b) a m
  refine ⟨k,fun x u => ?_⟩
  have v : 3∣m := by unfold m;rw [pow_succ'];exact dvd_mul_right _ _
  have w : (x%m)%3≠0 := by rwa [Nat.mod_mod_of_dvd _ v]
  obtain ⟨j,g,b,r⟩:=d _ (Nat.mod_lt x (by dsimp [m];positivity)) w
  refine ⟨j,g,b+2^j*(x/m),?_⟩
  change 2^j*x=1+m*(b+2^j*(x/m))
  calc
    _ = 2^j*(x%m+m*(x/m)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [Nat.mul_add,r];ring

def Plus (x j u : ℕ) : Prop := 1+8388608*(2^j*x)=177147*u
def Minus (x j w : ℕ) : Prop := 1+531441*w=4194304*(2^j*x) ∧ w%3≠0

theorem plus :
    ∃ k, ∀ x : ℕ, x%3≠0 → ∃ j, j≤ k ∧ ∃ u, Plus x j u := by
  obtain ⟨k,a⟩:=turn 10
  refine ⟨k,fun x u => ?_⟩
  obtain ⟨j,h,b,r⟩:=a (177146*8388608*x) (by
    rw [Nat.mul_mod,show (177146*8388608:ℕ)%3=1 by decide +kernel,one_mul,Nat.mod_mod]
    exact u)
  rw [Nat.mul_left_comm] at r
  change 177146*8388608*(2^j*x)=1+177147*b at r
  exact ⟨j,h,8388608*(2^j*x)-b,by unfold Plus;omega⟩

theorem minus :
    ∃ k, ∀ x : ℕ, x%3≠0 → ∃ j, j≤ k ∧ ∃ w, Minus x j w := by
  obtain ⟨k,a⟩:=turn 12
  refine ⟨k,fun x u => ?_⟩
  obtain ⟨j,h,b,r⟩:=a (531442*4194304*x) (by
    rw [Nat.mul_mod,show (531442*4194304:ℕ)%3=1 by decide +kernel,one_mul,Nat.mod_mod]
    exact u)
  rw [Nat.mul_left_comm] at r
  change 531442*4194304*(2^j*x)=1+1594323*b at r
  let y:=4194304*(2^j*x)
  have q : y%1594323=1062883 := by
    have m : 531442*y ≡ 531442*1062883 [MOD 1594323] := by
      change 531442*y%1594323=1
      have f : 531442*y=1+1594323*b := by dsimp [y]; rw [←Nat.mul_assoc];exact r
      rw [f];omega
    have e : y ≡ 1062883 [MOD 1594323] :=
      Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 1594323 531442=1 by decide +kernel) m
    exact e
  exact ⟨j,h,y/531441,by unfold Minus;change 1+531441*(y/531441)=y ∧ _;omega⟩

theorem factors (l : j≤ k) (a : Plus x j y ∨ Minus x j y) :
    x≤ y ∧ y+1≤(8388609*2^k)*(x+1) ∧ y%2=1 := by
  have p : x≤2^j*x := Nat.le_mul_of_pos_left _ (by positivity)
  have q : 2^j*x≤2^k*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)
  have w : 0<2^k := by positivity
  rw [Nat.mul_assoc 8388609,Nat.mul_add (2^k),Nat.mul_one]
  rcases a with a|a
  · unfold Plus at a
    omega
  unfold Minus at a
  omega

theorem bounded (D : ℕ → ℕ → ℕ → Prop)
    (sub : ∀ x j y, D x j y → Plus x j y ∨ Minus x j y)
    (a : ∃ k, ∀ x : ℕ, x%3≠0 → ∃ j, j≤ k ∧ ∃ y, D x j y) :
    ∃ k h : ℕ, 0< h ∧ ∃ f : ℕ → ℕ, (∀ x, x+1≤ h*(f x+1)) ∧
      (∀ x, f x+1≤ h*(x+1)) ∧ ∀ x, x%3≠0 → (f x)%2=1 ∧
        ∃ j, j≤ k ∧ D x j (f x) := by
  classical
  obtain ⟨k,a⟩:=a
  let h:=8388609*2^k
  have p : 0< h := by unfold h;positivity
  have b (x : ℕ) : ∃ y, (x+1≤ h*(y+1)) ∧ (y+1≤ h*(x+1)) ∧
      (x%3≠0 → y%2=1 ∧ ∃ j, j≤ k ∧ D x j y) := by
    by_cases e : x%3=0
    · have z:=Nat.le_mul_of_pos_left (x+1) p
      exact ⟨x,z,z,fun no => (no e).elim⟩
    obtain ⟨j,v,y,r⟩:=a x e
    obtain ⟨l,g,m⟩:=factors v (sub _ _ _ r)
    exact ⟨y,(Nat.succ_le_succ l).trans (Nat.le_mul_of_pos_left _ p),g,
      fun _ => ⟨m,j,v,r⟩⟩
  choose f l r w using b
  exact ⟨k,h,p,f,l,r,w⟩

#print axioms finite_bound
#print axioms turn
#print axioms plus
#print axioms minus
#print axioms factors
#print axioms bounded
end CollatzConjecture.Row314RelayAlign
