import Collatz.Community.Ledger.ThreeRowDenseMergers
import Collatz.Community.Ledger.FloorMergerClockBound
import Collatz.Community.Ledger.AllGradeFloorPayment

namespace CollatzConjecture.EveryGradeFloorRays

open Function
open private ordered_merger unit_iterate from Collatz.Community.Ledger.ThreeRowDenseMergers
open private labels_of_meeting from Collatz.Community.Ledger.AllGradeFloorPayment

/-- Every dyadic refinement of a positive cofactor ray with ternary-unit offset
contains a deeper ray of ordinary equal-clock floor mergers, at any grade. -/
theorem dense (g d A b : ℕ) (hg : 0 < g) (hA : Odd A) (hb : 0 < b) (hu : ¬ 3 ∣ b) :
    ∃ e r t : ℕ, g ≤ t ∧ ∀ n : ℕ,
      let u := 2^d*A*(2^e*n+r)+b
      shortcutStep^[t] u = shortcutStep^[t] (3^g*u-1) := by
  let i := shortcutOddCount d b
  let j := shortcutOddCount d (3^g*b-1)
  let a := shortcutStep^[d] b
  let c := shortcutStep^[d] (3^g*b-1)
  have upper_pos : 0 < 3^g*b := by positivity
  have upper_unit : ¬ 3 ∣ 3^g*b-1 := by
    have div : 3 ∣ 3^g*b := dvd_mul_of_dvd_left (dvd_pow_self _ hg.ne') _
    rw [Nat.dvd_iff_mod_eq_zero] at div ⊢
    omega
  have ha : ¬ 3 ∣ a := unit_iterate hu d
  have hc : ¬ 3 ∣ c := unit_iterate upper_unit d
  have lower (m : ℕ) : shortcutStep^[d] (2^d*A*m+b) = 3^i*A*m+a := by
    rw [Nat.mul_assoc, Nat.add_comm, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    dsimp [i,a]
    ring
  have upper (m : ℕ) : shortcutStep^[d] (3^g*(2^d*A*m+b)-1) = 3^(j+g)*A*m+c := by
    have eqn : 3^g*(2^d*A*m+b)-1 = (3^g*b-1) + 2^d*(3^g*A*m) := by
      rw [show 3^g*(2^d*A*m+b) = 2^d*(3^g*A*m)+3^g*b by ring]
      omega
    rw [eqn, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, pow_add]
    dsimp [j,c]
    ring
  have pair : ∃ e r t : ℕ, ∀ n : ℕ,
      let m := 2^e*n+r
      shortcutStep^[t] (3^i*A*m+a) = shortcutStep^[t] (3^(j+g)*A*m+c) := by
    by_cases h : i ≤ j+g
    · exact ordered_merger A a c i (j+g) hA h hc
    · obtain ⟨e,r,t,hr⟩ := ordered_merger A c a (j+g) i hA (by omega) ha
      exact ⟨e,r,t,fun n => (hr n).symm⟩
  obtain ⟨e,r,t,h⟩ := pair
  have merged (n : ℕ) :
      let u := 2^d*A*(2^e*n+r)+b
      shortcutStep^[t+d] u = shortcutStep^[t+d] (3^g*u-1) := by
    dsimp only
    rw [iterate_add_apply, iterate_add_apply, lower, upper]
    exact h n
  have clock : g ≤ t+d := by
    have Apos : 0 < A := by obtain ⟨x,hx⟩ := hA; omega
    apply FloorMergerClockBound.grade_le_clock g (t+d) (2^d*A*r+b) (2^d*A*2^e)
      (by positivity) (by positivity)
    intro n
    simpa only [show 2^d*A*r+b+2^d*A*2^e*n = 2^d*A*(2^e*n+r)+b by ring]
      using merged n
  exact ⟨e,r,t+d,clock,merged⟩

/-- At any positive grade, every dyadic neighborhood in either ternary-unit
class contains a positive arithmetic ray of floor payments. -/
theorem unit_neighborhood (g d r z : ℕ) (hg : 0 < g) (hz : z = 1 ∨ z = 2) :
    ∃ b e c t : ℕ, g ≤ t ∧ ∀ n : ℕ,
      let u := 2^d*3*(2^e*n+c)+b
      0 < u ∧ u%2^d = r%2^d ∧ u%3 = z ∧
        shortcutStep^[t] u = shortcutStep^[t] (3^g*u-1) ∧
        ∀ P : ℕ → Prop, (∀ x, 0 < x → (P x ↔ P (shortcutStep x))) →
          (P (3^g*u-1) ↔ P u) := by
  have cop : (2^d).Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left d
  let b := Nat.chineseRemainder cop r z
  have hdyadic : b.val % 2^d = r % 2^d := b.property.1
  have hmod : b.val % 3 = z := (show b.val%3 = z%3 from b.property.2).trans
    (Nat.mod_eq_of_lt (by omega))
  have hb : 0 < b.val := by omega
  have hu : ¬ 3 ∣ b.val := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  obtain ⟨e,c,t,ht,hm⟩ := dense g d 3 b.val hg (by decide) hb hu
  refine ⟨b.val,e,c,t,ht,fun n => ?_⟩
  dsimp only
  refine ⟨by positivity, ?_, ?_, hm n, labels_of_meeting (hm n)⟩
  · simpa only [Nat.mul_assoc, Nat.mul_add_mod_self_left] using hdyadic
  · rw [Nat.mul_comm (2^d) 3]
    simpa only [Nat.mul_assoc, Nat.mul_add_mod_self_left] using hmod

end CollatzConjecture.EveryGradeFloorRays

#print axioms CollatzConjecture.EveryGradeFloorRays.dense
#print axioms CollatzConjecture.EveryGradeFloorRays.unit_neighborhood
