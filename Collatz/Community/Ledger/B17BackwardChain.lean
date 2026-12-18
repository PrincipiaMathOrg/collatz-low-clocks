import Mathlib

/-! B17 arm2 affine form and `f = 0` backward-chain length
(delegate lean-abc6401a6778; source n-a45e081b1b).

(1) Arm2 is the `9x - 1` conjugate of arm1: intercept
`A = 1442098` and slope `M = 4478976 = 2^11 * 3^7` map to
`9A - 1 = 12978881` and `9M = 40310784`, for every residue
class parameter `r`.
(2) For `u >= 1`, iterating `x = (2x - 1) / 3` while
`x % 3 = 2` terminates after exactly `v3(u + 1)` steps
(`(u + 1).factorization 3`), with
`3^d * (x_d + 1) = 2^d * (u + 1)`.
No coverage or discharge claim is made. -/

namespace CollatzConjecture.B17BackwardChain

theorem arm2_affine (A M r : ℤ) :
    9 * (A + M * r) - 1 = (9 * A - 1) + (9 * M) * r := by ring

theorem arm2_form (r : ℤ) :
    9 * (1442098 + 4478976 * r) - 1 = 12978881 + 40310784 * r := by ring

theorem slope_factor : (4478976 : ℕ) = 2 ^ 11 * 3 ^ 7 := by norm_num

/-- One `f = 0` backward step.  Exact division when `x % 3 = 2`. -/
def backStep (x : ℕ) : ℕ := (2 * x - 1) / 3

theorem backStep_add_one {x : ℕ} (hx : x % 3 = 2) :
    3 * (backStep x + 1) = 2 * (x + 1) := by
  unfold backStep
  omega

theorem backStep_lt {x : ℕ} (hx : x % 3 = 2) : backStep x < x := by
  unfold backStep
  omega

/-- Iterated identity along a valid backward chain. -/
theorem iterate_identity (u : ℕ) :
    ∀ d : ℕ, (∀ i : ℕ, i < d → (backStep^[i] u) % 3 = 2) →
      3 ^ d * ((backStep^[d] u) + 1) = 2 ^ d * (u + 1) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hvalid
    have hprev := ih (fun i hi => hvalid i (Nat.lt_succ_of_lt hi))
    have hstep := backStep_add_one (hvalid d (Nat.lt_succ_self d))
    rw [Function.iterate_succ_apply']
    calc 3 ^ (d + 1) * (backStep (backStep^[d] u) + 1)
        = 3 ^ d * (3 * (backStep (backStep^[d] u) + 1)) := by ring
      _ = 3 ^ d * (2 * (backStep^[d] u + 1)) := by rw [hstep]
      _ = 2 * (3 ^ d * (backStep^[d] u + 1)) := by ring
      _ = 2 * (2 ^ d * (u + 1)) := by rw [hprev]
      _ = 2 ^ (d + 1) * (u + 1) := by ring

/-- Existence of the exact backward-chain length: the chain
runs while the residue is `2 mod 3` and then stops. -/
theorem exists_chain_length : ∀ u : ℕ, 1 ≤ u →
    ∃ d : ℕ, (∀ i : ℕ, i < d → (backStep^[i] u) % 3 = 2)
      ∧ (backStep^[d] u) % 3 ≠ 2
      ∧ 3 ^ d * ((backStep^[d] u) + 1) = 2 ^ d * (u + 1) := by
  have key : ∀ N u : ℕ, u ≤ N → 1 ≤ u →
      ∃ d : ℕ, (∀ i : ℕ, i < d → (backStep^[i] u) % 3 = 2)
        ∧ (backStep^[d] u) % 3 ≠ 2
        ∧ 3 ^ d * ((backStep^[d] u) + 1) = 2 ^ d * (u + 1) := by
    intro N
    induction N with
    | zero => intro u huN hu; omega
    | succ N ih =>
      intro u huN hu
      by_cases hmod : u % 3 = 2
      · have hlt : backStep u < u := backStep_lt hmod
        have hpos : 1 ≤ backStep u := by
          have h := backStep_add_one hmod
          omega
        obtain ⟨d, hvalid, hstop, hid⟩ := ih (backStep u) (by omega) hpos
        refine ⟨d + 1, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simpa using hmod
          | succ i =>
            have hi' : i < d := Nat.succ_lt_succ_iff.mp hi
            have h := hvalid i hi'
            rw [Function.iterate_succ_apply]
            exact h
        · rw [Function.iterate_succ_apply]
          exact hstop
        · have hvalid' : ∀ i : ℕ, i < d + 1 → (backStep^[i] u) % 3 = 2 := by
            intro i hi
            cases i with
            | zero => simpa using hmod
            | succ i =>
              have hi' : i < d := Nat.succ_lt_succ_iff.mp hi
              have h := hvalid i hi'
              rw [Function.iterate_succ_apply]
              exact h
          exact iterate_identity u (d + 1) hvalid'
      · exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), by simpa using hmod,
          by simp⟩
  intro u hu
  exact key u u le_rfl hu

/-- The chain length is exactly `v3(u + 1)`. -/
theorem chain_length_eq_factorization {u d : ℕ} (hu : 1 ≤ u)
    (hvalid : ∀ i : ℕ, i < d → (backStep^[i] u) % 3 = 2)
    (hstop : (backStep^[d] u) % 3 ≠ 2) :
    d = (u + 1).factorization 3 := by
  have hid := iterate_identity u d hvalid
  have hnotdvd : ¬ 3 ∣ (backStep^[d] u) + 1 := by
    intro h
    apply hstop
    omega
  have hle : d ≤ (u + 1).factorization 3 := by
    rw [← Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)]
    have hdvd : 3 ^ d ∣ 2 ^ d * (u + 1) := ⟨(backStep^[d] u) + 1, hid.symm⟩
    have hcop : Nat.Coprime (3 ^ d) (2 ^ d) :=
      Nat.Coprime.pow_right d (Nat.Coprime.pow_left d (by norm_num))
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hlt : (u + 1).factorization 3 < d + 1 := by
    by_contra hge
    push_neg at hge
    rw [← Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (by omega)] at hge
    obtain ⟨t, ht⟩ := hge
    apply hnotdvd
    have hcancel : 3 ^ d * ((backStep^[d] u) + 1) = 3 ^ d * (2 ^ d * 3 * t) := by
      rw [hid, ht]
      ring
    have heq : (backStep^[d] u) + 1 = 2 ^ d * 3 * t :=
      Nat.mul_left_cancel (pow_pos (by norm_num) d) hcancel
    exact ⟨2 ^ d * t, by rw [heq]; ring⟩
  omega

/-- Full statement: exact length `v3(u + 1)`, valid steps,
stopping residue, and the affine identity. -/
theorem backward_chain_exact (u : ℕ) (hu : 1 ≤ u) :
    let d := (u + 1).factorization 3
    (∀ i : ℕ, i < d → (backStep^[i] u) % 3 = 2)
      ∧ (backStep^[d] u) % 3 ≠ 2
      ∧ 3 ^ d * ((backStep^[d] u) + 1) = 2 ^ d * (u + 1) := by
  obtain ⟨d, hvalid, hstop, hid⟩ := exists_chain_length u hu
  have hd : d = (u + 1).factorization 3 :=
    chain_length_eq_factorization hu hvalid hstop
  subst hd
  exact ⟨hvalid, hstop, hid⟩

#print axioms arm2_form
#print axioms iterate_identity
#print axioms exists_chain_length
#print axioms chain_length_eq_factorization
#print axioms backward_chain_exact

end CollatzConjecture.B17BackwardChain
