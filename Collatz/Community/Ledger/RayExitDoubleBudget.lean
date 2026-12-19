import Collatz.Community.Ledger.RayExitDoubleStep

/-! Use the interval directly on the physical helper. In particular,
this does not depend on importing any fresh pricing assumptions. -/
namespace CollatzConjecture.RayExitDoubleBudget
open Function RayExitDoubleStep
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 12000
set_option maxRecDepth 16000

abbrev M : ℕ := 2^4096*196609

private theorem shrink (g : ℕ) : 3^(5*g)*2^(2*g) ≤ (4:ℕ)^(5*g) := by
  rw [pow_mul,pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) g

private theorem growth {x : ℕ} (hx : 0<x) (l : ℕ) :
    0<shortcutStep^[l] x ∧ shortcutStep^[l] x≤2^l*x := by
  induction l with
  | zero => simpa using hx
  | succ l ih =>
    rw [iterate_succ_apply',pow_succ,show 2^l*2*x=2*(2^l*x) by ring]
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega

private theorem fit {g l c x : ℕ} (gok : l+4119 ≤ 2*g) (large : 4*M≤c)
    (hx : 0<x) (high : x≤9*c) (hit : Small (5*g) (shortcutStep^[l] x)) :
    let y:=shortcutStep^[2*(5*g)+l] x
    0<y ∧ M*y≤c := by
  refine ⟨(growth hx _).1,?_⟩
  rw [iterate_add_apply]
  have scale : 2*M*(2^l*9)≤2^(2*g) := by
    calc
      _ = 2^l*(2*M*9) := by ring
      _ ≤ 2^l*2^4119 := Nat.mul_le_mul_left _ (by decide +kernel)
      _ = 2^(l+4119) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) gok
  let z:=shortcutStep^[l] x
  have cap : 2*M*z≤2^(2*g)*c := by
    calc
      _ ≤ 2*M*(2^l*(9*c)) := Nat.mul_le_mul_left _ ((growth hx l).2.trans (Nat.mul_le_mul_left _ high))
      _ = 2*M*(2^l*9)*c := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ scale
  let y:=shortcutStep^[2*(5*g)] z
  let A:ℕ:=4^(5*g)
  let D:ℕ:=3^(5*g)
  have s : A*y≤D*z+2*A:=hit
  have main : (2*A)*(M*y)≤(2*A)*c := by
    calc
      _ = 2*M*(A*y) := by ring
      _ ≤ 2*M*(D*z+2*A) := Nat.mul_le_mul_left _ s
      _ = D*(2*M*z)+A*(4*M) := by ring
      _ ≤ D*(2^(2*g)*c)+A*c := Nat.add_le_add (Nat.mul_le_mul_left D cap) (Nat.mul_le_mul_left A large)
      _ = D*2^(2*g)*c+A*c := by ring
      _ ≤ A*c+A*c := Nat.add_le_add_right (Nat.mul_le_mul_right _ (shrink g)) _
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left main (by unfold A;positivity)

abbrev query (a u l v : ℕ) := a+2^l*u*v

theorem interval {a u l g : ℕ} (odd : u%2=1) (large : 4*M≤a)
    (gok : l+4119≤2*g) :
    ∃ r, r<4^(5*g) ∧ ∀ v : ℕ,
      let c:=query a u l (r+4^(5*g)*v)
      let k:=2*(5*g)+l
      let y:=shortcutStep^[k] c
      let z:=shortcutStep^[k] (9*c-1)
      0<y ∧ 0<z ∧ M*max y z ≤ c := by
  have pos : 0<a := lt_of_lt_of_le (by decide +kernel : 0<4*M) large
  have h1 (n : ℕ) : shortcutStep^[l] (query a u l n) =
      shortcutStep^[l] a+(shortcutSlope l a*u)*n := by
    unfold query
    rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_assoc]
  have h2 (n : ℕ) : shortcutStep^[l] (9*query a u l n-1) =
      shortcutStep^[l] (9*a-1)+(shortcutSlope l (9*a-1)*(9*u))*n := by
    rw [show 9*query a u l n-1=9*a-1+2^l*((9*u)*n) by
          unfold query
          rw [Nat.mul_add,show 9*(2^l*u*n)=2^l*(9*u*n) by ring];omega,
        shortcutIterate_add_pow,←Nat.mul_assoc]
  obtain ⟨r,hr,h⟩:=refine_pair (shortcutStep^[l] a) (shortcutSlope l a*u)
    (shortcutStep^[l] (9*a-1)) (shortcutSlope l (9*a-1)*(9*u))
    (by rw [Nat.mul_mod,RayExitDoubleStep.slope,odd]) (by rw [Nat.mul_mod,RayExitDoubleStep.slope,Nat.mul_mod 9,odd]) (5*g)
  refine ⟨r,hr,?_⟩
  intro v
  let n:=r+4^(5*g)*v
  let c:=query a u l n
  have le : a≤c := Nat.le_add_right _ _
  have cp:=pos.trans_le le
  have first:=fit (x:=c) gok (large.trans le) cp (by omega) (by unfold c;rw [h1];exact (h v).1)
  have other:=fit (x:=9*c-1) gok (large.trans le) (by omega) (by omega) (by unfold c;rw [h2];exact (h v).2)
  refine ⟨first.1,other.1,?_⟩
  rcases max_choice (shortcutStep^[2*(5*g)+l] c) (shortcutStep^[2*(5*g)+l] (9*c-1)) with e|e
  · change M*(max (shortcutStep^[2*(5*g)+l] c) (shortcutStep^[2*(5*g)+l] (9*c-1))) ≤ c
    rw [e]; exact first.2
  · change M*(max (shortcutStep^[2*(5*g)+l] c) (shortcutStep^[2*(5*g)+l] (9*c-1))) ≤ c
    rw [e]; exact other.2

abbrev helper (v : ℕ) := 31780771939+111577100832*v

/-- Ray 40 at parameter 1+8v. The stride may have any prescribed odd part. -/
theorem physical (a u l g : ℕ) (odd : u%2=1) (large : 4*M≤helper a)
    (gok : l+4124≤2*g) :
    ∃ r, r<4^(5*g) ∧ ∀ z : ℕ,
      let c:=helper (a+2^l*u*(r+4^(5*g)*z))
      let k:=2*(5*g)+(l+5)
      let y:=shortcutStep^[k] c
      let w:=shortcutStep^[k] (9*c-1)
      0<y ∧ 0<w ∧ M*max y w ≤ c := by
  have hodd : (3486784401*u)%2=1 := by rw [Nat.mul_mod,odd]
  obtain ⟨r,hr,h⟩:=interval (l:=l+5) (g:=g) hodd large (by omega)
  refine ⟨r,hr,fun z => ?_⟩
  have eq (n : ℕ) : helper (a+2^l*u*n)=query (helper a) (3486784401*u) (l+5) n := by
    unfold query helper
    rw [pow_add]
    ring
  simp only [eq]
  exact h z

#print axioms physical
#print axioms interval
end CollatzConjecture.RayExitDoubleBudget
