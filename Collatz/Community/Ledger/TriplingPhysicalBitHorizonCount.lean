import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

namespace CollatzConjecture.TriplingPhysicalBitHorizonCount
open TriplingPhysicalBitHorizonWords

/-- A compatible linear congruence has just one class at its reduced modulus,
including when its coefficient and the modulus have common factors. -/
theorem one_class {A C t m x₀ : ℕ} (hm : 0 < m) (base : A+C*x₀ ≡ t [MOD m]) (x : ℕ) :
    A+C*x ≡ t [MOD m] ↔ x ≡ x₀ [MOD m / Nat.gcd m C] := by
  constructor
  · intro hit
    exact (Nat.ModEq.add_left_cancel' A (hit.trans base.symm)).cancel_left_div_gcd hm
  · intro phase
    let g := Nat.gcd m C
    have mh : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m C)
    have ch : g*(C/g)=C := Nat.mul_div_cancel' (Nat.gcd_dvd_right m C)
    have h := (phase.mul_left (C/g)).mul_left' g
    change g*((C/g)*x) ≡ g*((C/g)*x₀) [MOD g*(m/g)] at h
    rw [mh,←Nat.mul_assoc,←Nat.mul_assoc,ch] at h
    exact (h.add_left A).trans base

/-- Any word passing the physical price test must spend at least 5/8 of its
steps on odd inputs. This rational relaxation provides the uniform tail. -/
theorem fraction_gate {o m : ℕ} (gain : 2^m ≤ 3^o) : 5*m ≤ 8*o := by
  by_contra! bad
  have lo := Nat.pow_le_pow_right (by decide : 0 < 3) bad.le
  have scaled := Nat.pow_le_pow_left gain 8
  rw [←pow_mul,←pow_mul] at scaled
  have chain : (2^8:ℕ)^m ≤ (3^5)^m := by
    rw [←pow_mul,←pow_mul, mul_comm 8 m]
    rw [mul_comm o 8] at scaled
    exact scaled.trans lo
  have mm : 0 < m := by omega
  exact (Nat.not_lt_of_ge chain) (Nat.pow_lt_pow_left (by decide : (3:ℕ)^5 < 2^8) mm.ne')

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def mass (ww : List (List Bool)) : ℕ := (ww.map (fun w => 2^(odds w))).sum

theorem mass_cons (ws : List (List Bool)) :
    mass (ws.map (false :: ·))=mass ws ∧ mass (ws.map (true :: ·))=2*mass ws := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    unfold mass at *
    simp only [List.map_cons,List.sum_cons,odds,pow_succ] at *
    constructor
    · rw [ih.1]
    · rw [ih.2]
      ring

theorem mass_all (m : ℕ) : mass (words m) = 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := mass_cons (words m)
    have eqn : mass (words (m+1)) = mass ((words m).map (false :: ·)) +
        mass ((words m).map (true :: ·)) := by simp only [words,mass,List.map_append,List.sum_append]
    rw [eqn,h.1,h.2,ih,pow_succ]
    ring

private theorem weight_count (ws : List (List Bool)) (m : ℕ) :
    2^((5*m+7)/8) * (ws.filter (fun w => decide (2^m ≤ 3^(odds w)))).length ≤ mass ws := by
  induction ws with
  | nil => simp [mass]
  | cons w ws ih =>
    by_cases hit : 2^m ≤ 3^(odds w)
    · have frac := fraction_gate hit
      have low : 2^((5*m+7)/8) ≤ 2^odds w := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [List.filter_cons,hit,decide_true,ite_true,List.length_cons,Nat.mul_add,Nat.mul_one,mass,List.map_cons,List.sum_cons]
      change _ ≤ _ + mass ws
      omega
    · have drop : ((w::ws).filter (fun x => decide (2^m ≤ 3^(odds x)))) =
          ws.filter (fun x => decide (2^m ≤ 3^(odds x))) := by simp [hit]
      rw [drop]
      change _ ≤ 2^(odds w) + mass ws
      exact ih.trans (Nat.le_add_left ..)

/-- Integer bound on the number of possible words for every binary horizon. -/
theorem potential_count (m : ℕ) :
    2^((5*m+7)/8) * ((words m).filter (fun w => decide (2^m ≤ 3^(odds w)))).length ≤ 3^m := by
  rw [←mass_all]
  exact weight_count .. 

theorem numerical_constants : (60:ℕ)^8 < 39^8*2^5 ∧ (40:ℕ)^50 > 3*39^50 ∧
    (39:ℕ)^50 < 2^49*20^50 := by decide +kernel

#print axioms one_class
#print axioms fraction_gate
#print axioms potential_count
#print axioms numerical_constants
end CollatzConjecture.TriplingPhysicalBitHorizonCount
