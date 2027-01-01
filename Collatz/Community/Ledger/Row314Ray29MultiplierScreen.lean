import Collatz.Community.Ledger.CollatzRay29ClockWitness
import Collatz.Community.Ledger.Row314CompletionExponentCriterion

namespace CollatzConjecture.Row314Ray29MultiplierScreen

open CollatzSequentialRay (ray29 event)
open CollatzCompletionExponent (Model)
open CollatzRay29ClockWitness (Schedule beforeEach ray29_first_forty_three)
open Row314RayFirstFailureCriteria (Goals)

set_option exponentiation.threshold 10000

private def width (hs : List ℕ) : ℕ := hs.sum + hs.length

private def mask : List ℕ → ℕ
  | [] => 0
  | h :: hs => 2^h ||| (mask hs <<< (h+1))

private theorem schedule_bit {E : ℕ} (m : Model ray29 E) (hs : List ℕ) (t i : ℕ)
    (sched : Schedule ray29 t hs) (inside : i < width hs) :
    E.testBit (t+i+1) = (mask hs).testBit i := by
  induction hs generalizing t i with
  | nil => simp [width] at inside
  | cons h hs ih =>
    obtain ⟨early, hit, tail⟩ := sched
    rw [mask, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_shiftLeft]
    by_cases lt : i < h
    · have no := early i lt
      have bit := Bool.eq_false_iff.mpr (fun yes => no ((m.2 (t+i)).mp yes))
      simp [bit, show h ≠ i by omega, show ¬i ≥ h+1 by omega]
    · by_cases eq : i = h
      · subst i
        simp [(m.2 (t+h)).mpr hit]
      · have step : h+1 ≤ i := by omega
        have hsub : i-(h+1) < width hs := by
          simp [width] at inside ⊢
          omega
        have r := ih (t+h+1) (i-(h+1)) tail hsub
        have clock : t+h+1+(i-(h+1))+1 = t+i+1 := by omega
        simpa [clock, show h ≠ i by omega, step] using r

private def observed : ℕ := mask beforeEach / 2^257

/-- The 43 certified physical completions determine 9,907 normalized bits. -/
private theorem prefix_eq {E : ℕ} (m : Model ray29 E) :
    (E/2^258) % 2^9907 = observed := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases small : i < 9907
  · rw [show decide (i<9907) = true by simp [small], Bool.true_and]
    change (E / 2^258).testBit i = (mask beforeEach / 2^257).testBit i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have stop : width beforeEach = 10164 := by decide +kernel
    have h := schedule_bit m beforeEach 0 (i+257) ray29_first_forty_three (by omega)
    simpa only [Nat.zero_add, Nat.add_assoc] using h
  · have bound : observed < 2^9907 := by decide +kernel
    have cmp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9907 ≤ i by omega)
    simp [small, Nat.testBit_lt_two_pow (lt_of_lt_of_le bound cmp)]

private def negInverse (a M : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let r := negInverse a M k
    (r*(a*r+2)) % M

private def residue : ℕ := negInverse observed (2^9907) 14

private theorem drop_mod {M x a b : ℕ} (zero : a%M=0) : (x+a*b)%M=x%M := by
  rw [Nat.add_mod, Nat.mul_mod, zero]
  simp

/-- Every binary-power multiplier of the actual normalized ray exponent is large. -/
theorem lower {E n k : ℕ} (m : Model ray29 E) (positive : 0<n)
    (power : n*(E/2^258)+1=2^k) : 2^9906 ≤ n := by
  let A := E / 2^258
  change n*A+1=2^k at power
  have congr : A % 2^9907 = observed := prefix_eq m
  have plarge : 2^9906 ≤ observed := by decide +kernel
  have large : 2^9906 ≤ A := plarge.trans (congr ▸ Nat.mod_le A (2^9907))
  have Ale : A ≤ n*A := by simpa using Nat.mul_le_mul_right A (show 1≤n by omega)
  have exp : 9907 ≤ k := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤9906 by omega)
    omega
  have zero : (n*A+1) % 2^9907 = 0 := by
    rw [power]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 exp)
  have z : (n*observed+1) % 2^9907 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, congr] at zero
    simpa only [Nat.add_mod (n*observed) 1, Nat.mul_mod n observed,
      Nat.mod_eq_of_lt (show observed < 2^9907 by decide +kernel)] using zero
  have inverse : (observed*residue+1) % 2^9907 = 0 := by decide +kernel
  have ringeq : n+(n*observed+1)*residue = residue+(observed*residue+1)*n := by ring
  have equ := congrArg (fun x : ℕ => x % 2^9907) ringeq
  change (n+(n*observed+1)*residue)%2^9907 = (residue+(observed*residue+1)*n)%2^9907 at equ
  rw [drop_mod z, drop_mod inverse] at equ
  have cutoff : 2^9906 ≤ residue % 2^9907 := by decide +kernel
  exact cutoff.trans (equ ▸ Nat.mod_le n (2^9907))

/-- A smaller multiplier supplied at every candidate first failure gives both original goals. -/
theorem goals_of_small (supply : ∀ E, Model ray29 E →
    ∃ n j : ℕ, 0<n ∧ n<2^9906 ∧ n*(E/2^258)+1=4^j) : Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E,m⟩
  obtain ⟨n,j,pos,small,eq⟩ := supply E m
  have two : n*(E/2^258)+1=2^(2*j) := by simpa only [pow_mul, show (2:ℕ)^2 = 4 by decide] using eq
  exact (Nat.not_lt_of_ge (lower m pos two)) small

#print axioms lower
#print axioms goals_of_small
end CollatzConjecture.Row314Ray29MultiplierScreen
