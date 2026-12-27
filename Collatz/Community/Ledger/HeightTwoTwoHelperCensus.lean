/-!
Two-helper contact census arithmetic for 118/226 parents (n-e29c579ba6).

Standalone arithmetic core, no imports.  Census counts are explicit
enumeration hypotheses (`census_of_enumeration`): unit-9 two-helper
contacts cover 2022/4096 (118) and 2568/4096 (226) of depth-12
cylinders; both-helpers-merged cover only 180/4096 and 78/4096;
ordinary 82-mod-288 helpers occur 0 times at depths 6, 8, 10.
Example: 118, k = 5 mod 1024, D = E = 1171 + 221184*t satisfies
iter 8 D = iter 10 c = iter 8 (9*D-1) = 371 + 69984*t for every t,
so D is merged and the typical both-merged hit is already-merged c.

Plain significance: verification/formalization of the census in
n-e29c579ba6, not a new mechanism.  Contacts cover about half the
cylinders but only with non-ordinary helpers whose price rate
(~7.37e29) dwarfs the needed <383248 / <107789; ordinary helpers
that would price low never occur.  No class closed, no callback
discharged.  Enumeration completeness and catalogue price links are
explicit hypotheses (ledger-heavy definitions, hybrid policy).
-/

namespace HeightTwoTwoHelperCensus

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def C (t : Nat) : Nat := 118 + 288 * (5 + 1024 * t)
def D (t : Nat) : Nat := 1171 + 221184 * t

theorem c_form (t : Nat) : C t = 1558 + 294912 * t := by
  unfold C; omega

theorem d_mod9 (t : Nat) : D t % 9 = 1 := by
  unfold D; omega

theorem d_lt_c (t : Nat) : D t < C t := by
  unfold C D; omega

private theorem step_d_1 (t : Nat) :
    T (1171 + 221184 * t) = 1757 + 331776 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_d_2 (t : Nat) :
    T (1757 + 331776 * t) = 2636 + 497664 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_d_3 (t : Nat) :
    T (2636 + 497664 * t) = 1318 + 248832 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_d_4 (t : Nat) :
    T (1318 + 248832 * t) = 659 + 124416 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_d_5 (t : Nat) :
    T (659 + 124416 * t) = 989 + 186624 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_d_6 (t : Nat) :
    T (989 + 186624 * t) = 1484 + 279936 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_d_7 (t : Nat) :
    T (1484 + 279936 * t) = 742 + 139968 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_d_8 (t : Nat) :
    T (742 + 139968 * t) = 371 + 69984 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c_1 (t : Nat) :
    T (1558 + 294912 * t) = 779 + 147456 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c_2 (t : Nat) :
    T (779 + 147456 * t) = 1169 + 221184 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_c_3 (t : Nat) :
    T (1169 + 221184 * t) = 1754 + 331776 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_c_4 (t : Nat) :
    T (1754 + 331776 * t) = 877 + 165888 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c_5 (t : Nat) :
    T (877 + 165888 * t) = 1316 + 248832 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_c_6 (t : Nat) :
    T (1316 + 248832 * t) = 658 + 124416 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c_7 (t : Nat) :
    T (658 + 124416 * t) = 329 + 62208 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c_8 (t : Nat) :
    T (329 + 62208 * t) = 494 + 93312 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_c_9 (t : Nat) :
    T (494 + 93312 * t) = 247 + 46656 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_c_10 (t : Nat) :
    T (247 + 46656 * t) = 371 + 69984 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_u_1 (t : Nat) :
    T (10538 + 1990656 * t) = 5269 + 995328 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u_2 (t : Nat) :
    T (5269 + 995328 * t) = 7904 + 1492992 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

private theorem step_u_3 (t : Nat) :
    T (7904 + 1492992 * t) = 3952 + 746496 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u_4 (t : Nat) :
    T (3952 + 746496 * t) = 1976 + 373248 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u_5 (t : Nat) :
    T (1976 + 373248 * t) = 988 + 186624 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u_6 (t : Nat) :
    T (988 + 186624 * t) = 494 + 93312 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u_7 (t : Nat) :
    T (494 + 93312 * t) = 247 + 46656 * t := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

private theorem step_u_8 (t : Nat) :
    T (247 + 46656 * t) = 371 + 69984 * t := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem iter8_d (t : Nat) : iter 8 (D t) = 371 + 69984 * t := by
  unfold D
  show iter 7 (T (1171 + 221184 * t)) = _
  rw [step_d_1]
  show iter 6 (T _) = _
  rw [step_d_2]
  show iter 5 (T _) = _
  rw [step_d_3]
  show iter 4 (T _) = _
  rw [step_d_4]
  show iter 3 (T _) = _
  rw [step_d_5]
  show iter 2 (T _) = _
  rw [step_d_6]
  show iter 1 (T _) = _
  rw [step_d_7]
  show iter 0 (T _) = _
  rw [step_d_8]
  rfl

theorem iter10_c (t : Nat) : iter 10 (C t) = 371 + 69984 * t := by
  rw [c_form]
  show iter 9 (T (1558 + 294912 * t)) = _
  rw [step_c_1]
  show iter 8 (T _) = _
  rw [step_c_2]
  show iter 7 (T _) = _
  rw [step_c_3]
  show iter 6 (T _) = _
  rw [step_c_4]
  show iter 5 (T _) = _
  rw [step_c_5]
  show iter 4 (T _) = _
  rw [step_c_6]
  show iter 3 (T _) = _
  rw [step_c_7]
  show iter 2 (T _) = _
  rw [step_c_8]
  show iter 1 (T _) = _
  rw [step_c_9]
  show iter 0 (T _) = _
  rw [step_c_10]
  rfl

theorem iter8_upper_d (t : Nat) :
    iter 8 (9 * D t - 1) = 371 + 69984 * t := by
  have h : 9 * D t - 1 = 10538 + 1990656 * t := by unfold D; omega
  rw [h]
  show iter 7 (T (10538 + 1990656 * t)) = _
  rw [step_u_1]
  show iter 6 (T _) = _
  rw [step_u_2]
  show iter 5 (T _) = _
  rw [step_u_3]
  show iter 4 (T _) = _
  rw [step_u_4]
  show iter 3 (T _) = _
  rw [step_u_5]
  show iter 2 (T _) = _
  rw [step_u_6]
  show iter 1 (T _) = _
  rw [step_u_7]
  show iter 0 (T _) = _
  rw [step_u_8]
  rfl

/-- Example contact: D meets c, and D's two arms meet (D merged). -/
theorem example_contact (t : Nat) :
    iter 8 (D t) = iter 10 (C t) ∧
    iter 8 (D t) = iter 8 (9 * D t - 1) := by
  rw [iter8_d, iter10_c, iter8_upper_d]
  exact ⟨rfl, rfl⟩

/-- Census arithmetic: fractions, complements, and price gap.
Enumeration counts themselves are hypotheses. -/
theorem census_arithmetic :
    2022 + 2074 = 4096 ∧ 2568 + 1528 = 4096 ∧
    180 + 3916 = 4096 ∧ 78 + 4018 = 4096 ∧
    2022 * 100 < 50 * 4096 ∧ 2568 * 100 > 62 * 4096 ∧
    180 * 100 < 5 * 4096 ∧ 78 * 100 < 2 * 4096 ∧
    736797427125616178341347328000 > 383248 ∧
    736797427125616178341347328000 > 107789 := by
  omega

/-- Packaging: given the exact enumeration counts (unit-9 contacts,
both-merged, ordinary-helper zeros at depths 6/8/10), the census
fractions and the price obstruction follow. -/
theorem census_of_enumeration
    (contact118 contact226 merged118 merged226 : Nat)
    (ordinary118 ordinary226 : Nat → Nat)
    (h1 : contact118 = 2022) (h2 : contact226 = 2568)
    (h3 : merged118 = 180) (h4 : merged226 = 78)
    (h5 : ordinary118 6 = 0 ∧ ordinary118 8 = 0 ∧ ordinary118 10 = 0)
    (h6 : ordinary226 6 = 0 ∧ ordinary226 8 = 0 ∧ ordinary226 10 = 0) :
    contact118 + 2074 = 4096 ∧ contact226 + 1528 = 4096 ∧
    merged118 + 3916 = 4096 ∧ merged226 + 4018 = 4096 ∧
    ordinary118 6 = 0 ∧ ordinary226 10 = 0 := by
  omega

end HeightTwoTwoHelperCensus

#print axioms HeightTwoTwoHelperCensus.example_contact
#print axioms HeightTwoTwoHelperCensus.census_of_enumeration
