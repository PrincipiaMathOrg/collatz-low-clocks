import Mathlib

/-!
The exact saved five-request cycle admits a decreasing input-dependent measure.
This concerns those five selected parameter maps only. It proves neither payment
of the other requests in their words nor coverage of a Collatz family.
-/

namespace CollatzConjecture.AlternativeFiveEdgeValuation

def potential (t : ℕ) : ℕ :=
  19806896908990479 + 36028797018786821 * t

noncomputable def measure (t : ℕ) : ℕ := multiplicity 3 (potential t)

private theorem potential_pos (t : ℕ) : 0 < potential t := by
  unfold potential
  omega

theorem return_measure (t u : ℕ)
    (h : 177147 * u = 19806896908990479 + 36028797018963968 * t) :
    measure u + 11 = measure t := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ident : 177147 * potential u = 36028797018963968 * potential t := by
    unfold potential
    nlinarith [h]
  have hleft : multiplicity 3 177147 = 11 := by
    change multiplicity 3 (3 ^ 11) = 11
    rw [Nat.multiplicity_pow, Nat.multiplicity_self (by decide : 1 < (3 : ℕ))]
  have hright : multiplicity 3 36028797018963968 = 0 :=
    multiplicity_eq_zero_of_not_dvd (by norm_num)
  have left := Nat.multiplicity_mul (p := 3) (a := 177147) (b := potential u)
    (by decide) (Nat.ne_of_gt (potential_pos u))
  have right := Nat.multiplicity_mul (p := 3) (a := 36028797018963968) (b := potential t)
    (by decide) (Nat.ne_of_gt (potential_pos t))
  calc
    measure u + 11 = 11 + measure u := Nat.add_comm _ _
    _ = multiplicity 3 177147 + multiplicity 3 (potential u) :=
      congrArg (fun v => v + measure u) hleft.symm
    _ = multiplicity 3 (177147 * potential u) := left.symm
    _ = multiplicity 3 (36028797018963968 * potential t) := congrArg (multiplicity 3) ident
    _ = multiplicity 3 36028797018963968 + multiplicity 3 (potential t) := right
    _ = 0 + measure t := congrArg (fun v => v + measure t) hright
    _ = measure t := Nat.zero_add _

theorem five_requests_measure (t0 t1 t2 t3 t4 t5 : ℕ)
    (h4330 : 9 * t1 = 18012 + 32768 * t0)
    (h35506 : 9 * t2 = 510 + 2048 * t1)
    (h8834 : 27 * t3 = 1365 + 2048 * t2)
    (h4351 : 3 * t4 = 108 + 256 * t3)
    (h8406 : 27 * t5 = 943 + 1024 * t4) :
    measure t5 + 11 = measure t0 := by
  have composed : 177147 * t5 = 19806896908990479 + 36028797018963968 * t0 := by
    linear_combination
      1099511627776 * h4330 + 4831838208 * h35506 +
      21233664 * h8834 + 2239488 * h4351 + 6561 * h8406
  exact return_measure t0 t5 composed

theorem repetition_bound (x : ℕ → ℕ) (k : ℕ)
    (h : ∀ j : ℕ, j < k →
      177147 * x (j + 1) = 19806896908990479 + 36028797018963968 * x j) :
    measure (x k) + 11 * k = measure (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prior := ih (fun j hj => h j (by omega))
    have last := return_measure (x k) (x (k + 1)) (h k (by omega))
    omega

theorem no_infinite_repetition :
    ¬∃ x : ℕ → ℕ, ∀ j : ℕ,
      177147 * x (j + 1) = 19806896908990479 + 36028797018963968 * x j := by
  rintro ⟨x, h⟩
  have bound := repetition_bound x (measure (x 0) + 1) (fun j _ => h j)
  omega

#print axioms return_measure
#print axioms five_requests_measure
#print axioms repetition_bound
#print axioms no_infinite_repetition

end CollatzConjecture.AlternativeFiveEdgeValuation
