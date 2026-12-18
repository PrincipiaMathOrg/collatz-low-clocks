import Collatz.Community.Ledger.OriginalPostTowerWordPairs

/-! # Ordinary synchronization of parallel affine rays

An even difference halves in one even step on each arm. For an odd
difference the two opposite parity words EO and OE leave equal slopes and
shrink the difference in two steps. A four-step contact closes difference one.
-/
namespace CollatzConjecture.OriginalParallelRayMeeting

open Function
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

/-- A fixed synchronous contact on a full dyadic subray of the parameter. -/
def Sync (a A b B : ℕ) : Prop :=
  ∃ r c : ℕ, ∀ t : ℕ, T^[r] (a+A*(c+2^r*t))=T^[r] (b+B*(c+2^r*t))

theorem Sync.symm {a A b B : ℕ} (h : Sync a A b B) : Sync b B a A := by
  obtain ⟨r,c,hit⟩:=h
  exact ⟨r,c,fun t=>(hit t).symm⟩

/-- Choose a positive translate of the requested residue, so that the
coefficient in the new parameterization also remains a natural number. -/
private theorem translate (r z c u : ℕ) :
    ∃ t k, c+3^u*t=z+2^r*k := by
  obtain ⟨a,_,phase⟩:=linear_class (p:=2^r) (a:=3^u) (b:=c) (t:=z)
    (by positivity) ((by decide : Nat.Coprime 2 3).pow ..)
  let t:=a+2^r*z
  have ea : t ≡ a [MOD 2^r] := Nat.add_mul_mod_self_left ..
  have same:=(phase t).mpr ea
  have ub : z≤c+3^u*t := calc
    z ≤ 2^r*z := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ t := Nat.le_add_left ..
    _ ≤ 3^u*t := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := Nat.le_add_left ..
  obtain ⟨k,eqn⟩:=(Nat.modEq_iff_dvd' ub).mp same.symm
  exact ⟨t,k,by omega⟩

/-- An odd ternary stride can be imposed before a known contact. -/
theorem Sync.reparam {a A b B : ℕ} (h : Sync a A b B) (c u : ℕ) :
    Sync (a+A*c) (A*3^u) (b+B*c) (B*3^u) := by
  obtain ⟨r,z,hit⟩:=h
  obtain ⟨t,k,base⟩:=translate r z c u
  refine ⟨r,t,fun v=>?_⟩
  have sub : c+3^u*(t+2^r*v)=z+2^r*(k+3^u*v) := by
    rw [Nat.mul_add,←Nat.add_assoc,base];ring
  have input (a A : ℕ) : a+A*c+A*3^u*(t+2^r*v)=a+A*(z+2^r*(k+3^u*v)) := by
    rw [←sub];ring
  rw [input a A,input b B]
  exact hit _

/-- Append a common-clock merger to two specified affine first words. -/
theorem prepend {a A b B k c x U y V : ℕ}
    (first : ∀ t, T^[k] (a+A*(c+2^k*t))=x+U*t)
    (second : ∀ t, T^[k] (b+B*(c+2^k*t))=y+V*t)
    (finish : Sync x U y V) : Sync a A b B := by
  obtain ⟨r,z,hit⟩:=finish
  refine ⟨r+k,c+2^k*z,fun t=>?_⟩
  have sub : c+2^k*z+2^(r+k)*t=c+2^k*(z+2^r*t) := by rw [pow_add];ring
  rw [sub,iterate_add_apply,iterate_add_apply,first,second,hit]

private theorem one : Sync 0 1 1 1 := by
  refine ⟨4,2,fun t=>?_⟩
  simp only [Nat.one_mul,Nat.zero_add]
  rw [Nat.add_left_comm 1 2 (2^4*t),show 2+(1+2^4*t)=3+2^4*t by omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,show T^[4] 2=T^[4] 3 by decide,
    show shortcutSlope 4 2=shortcutSlope 4 3 by decide]

private theorem start_even (d : ℕ) (next : Sync 0 1 d 1) : Sync 0 1 (2*d) 1 := by
  apply prepend (k:=1) (c:=0) (x:=0) (U:=1) (y:=d) (V:=1) _ _ next
  · intro t
    simp only [Nat.one_mul,Nat.zero_add,pow_one,iterate_one,shortcutStep,Nat.even_iff]
    split <;> omega
  · intro t
    simp only [Nat.one_mul,Nat.zero_add,pow_one,iterate_one,shortcutStep,Nat.even_iff]
    split <;> omega

private theorem two_steps (k c : ℕ) : T^[2] (c+4*k)=T^[2] c+shortcutSlope 2 c*k :=
  shortcutIterate_add_pow 2 c k

private theorem mod_one (m : ℕ) (next : Sync 0 1 (3*m+1) 1) : Sync 0 1 (4*m+1) 1 := by
  have child : Sync 1 3 (3*m+2) 3 := by
    convert next.reparam 1 1 using 1
  apply prepend (k:=2) (c:=1) (x:=1) (U:=3) (y:=3*m+2) (V:=3) _ _ child
  · intro t
    simp only [Nat.zero_add,Nat.one_mul]
    change T^[2] (1+4*t)=1+3*t
    rw [two_steps];rfl
  · intro t
    change T^[2] (4*m+1+1*(1+4*t))=3*m+2+3*t
    rw [show 4*m+1+1*(1+4*t)=2+4*(m+t) by ring,two_steps,
      show T^[2] 2=2 by decide,show shortcutSlope 2 2=3 by decide];ring

private theorem mod_three (m : ℕ) (next : Sync 0 1 (3*m+2) 1) : Sync 0 1 (4*m+3) 1 := by
  have child : Sync 2 3 (3*m+4) 3 := by
    convert next.reparam 2 1 using 1
  apply prepend (k:=2) (c:=2) (x:=2) (U:=3) (y:=3*m+4) (V:=3) _ _ child
  · intro t
    simp only [Nat.zero_add,Nat.one_mul]
    change T^[2] (2+4*t)=2+3*t
    rw [two_steps];rfl
  · intro t
    change T^[2] (4*m+3+1*(2+4*t))=3*m+4+3*t
    rw [show 4*m+3+1*(2+4*t)=1+4*(m+t+1) by ring,two_steps,
      show T^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide];ring

theorem difference (d : ℕ) : Sync 0 1 d 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases zero : d=0
    · subst d;exact ⟨0,0,fun _=>rfl⟩
    by_cases single : d=1
    · exact single ▸ one
    by_cases even : d%2=0
    · have e : 2*(d/2)=d := by omega
      exact e ▸ start_even (d/2) (ih (d/2) (by omega))
    by_cases first : d%4=1
    · have e : 4*(d/4)+1=d := by omega
      exact e ▸ mod_one (d/4) (ih _ (by omega))
    · have e : 4*(d/4)+3=d := by omega
      exact e ▸ mod_three (d/4) (ih _ (by omega))

theorem parallel (a b u : ℕ) : Sync a (3^u) b (3^u) := by
  have ordered {x y : ℕ} (le : x≤y) : Sync x (3^u) y (3^u) := by
    have h:=(difference (y-x)).reparam x u
    simpa only [Nat.one_mul,Nat.zero_add,Nat.sub_add_cancel le] using h
  rcases Nat.le_total a b with lo|high
  · exact ordered lo
  · exact (ordered high).symm

#print axioms difference
#print axioms parallel
end CollatzConjecture.OriginalParallelRayMeeting
