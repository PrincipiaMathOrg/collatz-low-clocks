import Collatz.Basic

/-!
# Funded affine gates at the oorWitness buyer have the form B-144

Buyer `B j = 154+144*j`, sparse tariff `M = 1769481`, and
`V S c = c` if `S c`, else `M*c`. Here `S` is any helper set with
`S c → c % 144 = 10` (the exact `S` of n-16d1a16fa2 is kept abstract).

* `funded_point`: for `j > 0` and `9*j ≤ c`, `V S c < B j` forces
  `S c`, `c < B j` and `c % 144 = 10`.
* `funded_gate`: an affine gate `c = p+q*j` with `9 ≤ q` that is funded for
  every `j ≥ J` has `p = 10` and `q = 144`, so `c = B j - 144`. Also `S c` for
  every `j ≥ J` with `j > 0`. The slope bound used is `q ≤ 144`, from
  `c < B` at `j = J+155`. Only `9 ≤ q` is assumed; `q%9=0` and `p%9=1` are not needed.
* `not_funded_of_miss`: if `10+144*j ∉ S` for arbitrarily large `j`, no
  affine gate with `9 ≤ q` is funded for all large `j`.
* `leaves_not_gate`: the initial leaves `(5,4)`, `(31,144)` and `(11,48)` are
  not gates (`9 ≤ q ∧ q%9=0 ∧ p%9=1`). `(10,144)` is one.
-/

namespace CollatzConjecture.OorWitnessFundedGate

/-- The sparse tariff at the oorWitness buyer. -/
abbrev M : ℕ := 1769481

open Classical in
/-- Helpers in `S` pay their size, all others pay `M` times it. -/
noncomputable def V (S : ℕ → Prop) (c : ℕ) : ℕ := if S c then c else M*c

/-- Affine gate shape `c = p+q*j`. -/
def IsGate (p q : ℕ) : Prop := 9 ≤ q ∧ q%9=0 ∧ p%9=1

/-- Funded affine gate: `V S (p+q*j) < 154+144*j` for every `j ≥ J`. -/
def Funded (S : ℕ → Prop) (p q : ℕ) : Prop :=
  ∃ J, ∀ j, J ≤ j → V S (p+q*j) < 154+144*j

theorem funded_point {S : ℕ → Prop} (hS : ∀ c, S c → c%144=10) {c j : ℕ}
    (hc : 9*j ≤ c) (hj : 0 < j) (fund : V S c < 154+144*j) :
    S c ∧ c < 154+144*j ∧ c%144=10 := by
  unfold V at fund
  by_cases h : S c
  · rw [if_pos h] at fund
    exact ⟨h, fund, hS c h⟩
  · rw [if_neg h] at fund
    change 1769481*c < 154+144*j at fund
    have big : 1769481*(9*j) ≤ 1769481*c := Nat.mul_le_mul_left _ hc
    exfalso
    omega

theorem funded_gate {S : ℕ → Prop} (hS : ∀ c, S c → c%144=10) {p q J : ℕ}
    (hq : 9 ≤ q) (fund : ∀ j, J ≤ j → V S (p+q*j) < 154+144*j) :
    p = 10 ∧ q = 144 ∧ ∀ j, J ≤ j → 0 < j → S (p+q*j) := by
  have pt : ∀ j, J ≤ j → 0 < j →
      S (p+q*j) ∧ p+q*j < 154+144*j ∧ (p+q*j)%144=10 := fun j hJ hj =>
    funded_point hS ((Nat.mul_le_mul_right j hq).trans (Nat.le_add_left _ _)) hj (fund j hJ)
  have q_le : q ≤ 144 := by
    by_contra h
    obtain ⟨_, big, _⟩ := pt (J+155) (by omega) (by omega)
    have slope : 145*(J+155) ≤ q*(J+155) := Nat.mul_le_mul_right _ (by omega)
    omega
  have q_mod : q%144=0 := by
    obtain ⟨_, _, a⟩ := pt (J+1) (by omega) (by omega)
    obtain ⟨_, _, b⟩ := pt (J+1+1) (by omega) (by omega)
    have e : q*(J+1+1) = q*(J+1) + q := Nat.mul_succ q (J+1)
    rw [e] at b
    omega
  have q_eq : q = 144 := by omega
  subst q_eq
  obtain ⟨_, a1, a2⟩ := pt (J+1) (by omega) (by omega)
  exact ⟨by omega, rfl, fun j hJ hj => (pt j hJ hj).1⟩

/-- The funded gate is the helper `B-144`. -/
theorem funded_gate_eq {S : ℕ → Prop} (hS : ∀ c, S c → c%144=10) {p q J : ℕ}
    (hq : 9 ≤ q) (fund : ∀ j, J ≤ j → V S (p+q*j) < 154+144*j) (j : ℕ) :
    (p+q*j)+144 = 154+144*j := by
  obtain ⟨rfl, rfl, _⟩ := funded_gate hS hq fund
  omega

theorem not_funded_of_miss {S : ℕ → Prop} (hS : ∀ c, S c → c%144=10)
    (miss : ∀ J, ∃ j, J ≤ j ∧ 0 < j ∧ ¬ S (10+144*j)) {p q : ℕ} (hq : 9 ≤ q) :
    ¬ Funded S p q := by
  rintro ⟨J, fund⟩
  obtain ⟨rfl, rfl, onRay⟩ := funded_gate hS hq fund
  obtain ⟨j, hJ, hj, out⟩ := miss J
  exact out (onRay j hJ hj)

theorem leaves_not_gate : ¬ IsGate 5 4 ∧ ¬ IsGate 31 144 ∧ ¬ IsGate 11 48 := by
  unfold IsGate; decide

theorem b144_gate : IsGate 10 144 := by
  unfold IsGate; decide

#print axioms funded_point
#print axioms funded_gate
#print axioms funded_gate_eq
#print axioms not_funded_of_miss
#print axioms leaves_not_gate
end CollatzConjecture.OorWitnessFundedGate
