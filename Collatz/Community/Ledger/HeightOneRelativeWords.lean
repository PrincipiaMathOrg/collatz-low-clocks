import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace CollatzConjecture.HeightOneRelativeWords

/-- A finite parity word that forces the two normalized signed affine forms to meet.
The arguments are the exponent of three in the slope ratio and the signed offset. -/
inductive Solves : ℕ → ℤ → Prop where
  | done : Solves 0 0
  | half {k c} : Solves k c → Solves k (2*c)
  | drop {k c} : Solves k c → Solves (k+1) (2*c+3^k)
  | raise {c t : ℤ} : 2*t=3*c+1 → Solves 1 t → Solves 0 c
  | kick {k : ℕ} {t : ℤ} : 2*t=1-3^(k+1) → Solves (k+1) t → Solves (k+1) 0
  | exchange {c : ℤ} : Solves 0 c → Solves 0 (-c)

private theorem one_pos (d : ℕ) (hd : 0<d) :
    ∃ u : ℕ, 2*u<d ∧ (Solves 0 u → Solves 1 d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases e : d%2=0
    · obtain ⟨u,hu,move⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨u,by omega,?_⟩
      intro hit
      have h := Solves.half (move hit)
      convert h using 1 <;> omega
    · refine ⟨d/2,by omega,?_⟩
      intro hit
      have h := Solves.drop (k:=0) hit
      norm_num at h
      convert h using 1 <;> omega

private theorem zero_nat (n : ℕ) : Solves 0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n=0
    · subst n; exact Solves.done
    by_cases e : n%2=0
    · have h := Solves.half (ih (n/2) (by omega))
      convert h using 1 <;> omega
    · let d := (3*n+1)/2
      have eqd : 2*d=3*n+1 := by dsimp [d]; omega
      obtain ⟨u,hu,move⟩ := one_pos d (by omega)
      exact Solves.raise (t:=(d:ℤ)) (by omega) (move (ih u (by omega)))

private theorem zero_all (c : ℤ) : Solves 0 c := by
  by_cases h : 0≤c
  · have z:=zero_nat c.toNat
    simpa [Int.toNat_of_nonneg h] using z
  · have z:=Solves.exchange (zero_nat (-c).toNat)
    simpa [Int.toNat_of_nonneg (show 0≤-c by omega)] using z

private theorem odd_three (k : ℕ) : (3^k : ℤ)%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod]; simp [ih]

private theorem nonzero_high (k : ℕ) (low : ∀ t : ℤ, Solves k t) :
    ∀ c : ℤ, c≠0 → Solves (k+1) c := by
  intro c hc
  induction h : c.natAbs using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases e : c%2=0
    · have nz : c/2≠0 := by omega
      have lt : (c/2).natAbs<n := by omega
      have z := Solves.half (ih (c/2).natAbs lt (c/2) nz rfl)
      convert z using 1 <;> omega
    · let u := (c-(3:ℤ)^k)/2
      have z := Solves.drop (low u)
      have odd := odd_three k
      convert z using 1 <;> dsimp [u] <;> omega

/-- Every signed offset and every integral power-of-three slope ratio admits a
finite ordinary merger extension. The constructors record the chosen word. -/
theorem total (k : ℕ) (c : ℤ) : Solves k c := by
  induction k generalizing c with
  | zero => exact zero_all c
  | succ k ih =>
    by_cases hy : c=0
    · subst c
      let u : ℤ := (1-3^(k+1))/2
      have o := odd_three (k+1)
      have gt : (1:ℤ)<3^(k+1) := by exact one_lt_pow₀ (by decide) (by omega)
      have eqn : 2*u = 1-3^(k+1) := by dsimp [u]; omega
      exact Solves.kick eqn (nonzero_high k ih u (by omega))
    · exact nonzero_high k ih c hy

#print axioms total
end CollatzConjecture.HeightOneRelativeWords
