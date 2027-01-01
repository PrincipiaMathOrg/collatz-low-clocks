import Collatz.Community.Ledger.OriginalInverseWeightedPhaseNow

namespace CollatzConjecture.WeightedCentreGradeDigitLiftNow
open OriginalInverseWeightedPhaseNow
set_option maxHeartbeats 5000000

/-- Exact cancellation of a common positive denominator in a phase.
The offset need not be smaller than the denominator. -/
theorem cancel_phase (M L x y c : ℕ) (hm : 0 < M)
    (h : M*x+c ≡ M*y+c [MOD M*L]) : x ≡ y [MOD L] := by
  have hz : (M:ℤ)*x+c ≡ (M:ℤ)*y+c [ZMOD (M:ℤ)*L] := by
    change ((M:ℤ)*x+c)%((M:ℤ)*L)=((M:ℤ)*y+c)%((M:ℤ)*L)
    change (M*x+c)%(M*L)=(M*y+c)%(M*L) at h
    exact_mod_cast h
  have hi : (x:ℤ) ≡ y [ZMOD (L:ℤ)] := by
    rw [Int.modEq_iff_dvd] at hz ⊢
    obtain ⟨z,hz⟩ := hz
    have hM : (M:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ hM
    nlinarith only [hz]
  change x%L=y%L
  change (x:ℤ)%(L:ℤ)=(y:ℤ)%(L:ℤ) at hi
  exact_mod_cast hi

/-- The quotient of a fixed cleared affine phase is periodic
modulo the number of extra ternary digits, on every child. -/
theorem quotient_period (q H w c : ℕ) (x : ℕ → ℕ)
    (hx : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v))
    (j v : ℕ) : x (j+3^H*v) ≡ x j [MOD 3^H] := by
  have hk : w*(2:ℕ)^(66*(3^q*j)) ≡ (3:ℕ)^(q+2)*x j+c [MOD 3^(q+H+2)] := by
    rw [hx,show 66*(3^q*j)=66*3^q*j by ring]
  have hp := weighted_progression (q+H) w _ (3^q*j) v hk
  have he : 66*(3^q*j+3^(q+H)*v)=66*3^q*(j+3^H*v) := by rw [pow_add];ring
  rw [he,←hx] at hp
  have hmod : (3:ℕ)^(q+H+2)=3^(q+2)*3^H := by
    rw [←pow_add]
    congr 1 <;> omega
  rw [hmod] at hp
  exact cancel_phase _ _ _ _ c (by positivity) hp

/-- A positive affine cleared representative on an entire coarse
phase can attain every prescribed quotient residue on a refinement.
H=1 gives the three children; H=2 fixes an input mod-nine phase.
This uses the exact ternary order, not a sample of natural grades. -/
theorem quotient_lift (q H w c : ℕ) (x : ℕ → ℕ)
    (hu : w%3≠0)
    (hx : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v))
    (r : ℕ) :
    ∃ j : ℕ, j<3^H ∧ ∀ v, x (j+3^H*v) ≡ r [MOD 3^H] := by
  let M := (3:ℕ)^(q+2)
  let R := M*r+c
  have hs : w=M*x 0+c := by simpa [M] using (hx 0).symm
  have hc : w ≡ R [MOD M] := by
    rw [hs]
    change (M*x 0+c)%M=(M*r+c)%M
    rw [Nat.add_mod,Nat.add_mod (M*r) c]
    simp
  obtain ⟨j,hj,hjR⟩ := weighted_lift q H w R hu hc
  refine ⟨j,hj,?_⟩
  intro v
  have hprog := weighted_progression (q+H) w R (3^q*j) v (by
    simpa only [mul_assoc] using hjR)
  have he : 66*(3^q*j+3^(q+H)*v)=66*3^q*(j+3^H*v) := by rw [pow_add];ring
  rw [he,←hx] at hprog
  have hp : (3:ℕ)^(q+H+2)=M*3^H := by
    dsimp [M]
    rw [←pow_add]
    congr 1 <;> omega
  rw [hp] at hprog
  exact cancel_phase M (3^H) _ _ c (by positivity) hprog

/-- On the three immediate child phases, the number on which both
arms are units is exactly two for a multiple-of-three difference,
otherwise one. The arithmetic statement is expressed via residues;
quotient_lift supplies surjectivity of the first arm's child digits. -/
theorem live_digit_count (d : Fin 3) :
    (Finset.univ.filter (fun r : Fin 3 => r.val≠0 ∧ (r.val+d.val)%3≠0)).card =
      if d.val=0 then 2 else 1 := by
  fin_cases d <;> decide

#print axioms cancel_phase
#print axioms quotient_period
#print axioms quotient_lift
#print axioms live_digit_count
end CollatzConjecture.WeightedCentreGradeDigitLiftNow
