import Collatz.Community.Ledger.OriginalPositiveCenterTransport

/-! # Integer orbits at the leaves of the positive-center certificate

The admitted starts below the two cutoffs are 1, 10 and 19. From 1
the first odd step reaches 2, which bounds the multiplicative gain on
the remaining route. From 19 the unique visit to 44 occurs after two
steps, before the orbit reaches 10.
-/
namespace CollatzConjecture.OriginalPositiveCenterReverse

open Function
open TriplingPhysicalBitHorizonWords (Route odds odds_le itinerary route_iff)
open private one_small ten_small from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
local notation "T" => shortcutStep

private theorem one_price {w : List Bool} {n : ℕ} (path : Route w 1 n) :
    2*3^(odds w) ≤ 3*2^w.length := by
  have small := (itinerary path).1 ▸ one_small w.length
  cases w with
  | nil => decide
  | cons b rest =>
    cases b with
    | false =>
      obtain ⟨x, impossible, _⟩ := path
      omega
    | true =>
      obtain ⟨x, entrance, tail⟩ := path
      have hx : x = 2 := by omega
      subst x
      have balance := (route_iff ..).mp tail
      have bound := Nat.mul_le_mul_left (2^rest.length) small
      simp only [odds, List.length_cons, pow_succ]
      omega

private theorem nineteen_orbit (j : ℕ) :
    T^[j] 19 ≤ 44 ∧ (T^[j] 19 = 44 → j = 2) := by
  by_cases early : j < 9
  · interval_cases j <;> decide +kernel
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 9 ≤ j by omega)
  rw [show j = k+9 by omega, iterate_add_apply, show T^[9] 19 = 10 by decide]
  have small := ten_small k
  omega

/-- Every reachable integral leaf identifies its source center and pays
the required bound on the ordinary word's multiplicative gain. -/
theorem orbit_cost (s a : Bool) : LeafCost s a := by
  intro n spent v w leaf pos admitted bound path
  have terminal := (itinerary path).1
  cases s with
  | false =>
    change v < 3 at bound
    have hv : v = 1 := by omega
    subst v
    have small := terminal ▸ one_small w.length
    have room : spent+1 ≤ degree a := by
      cases a <;> simp [Leaf, degree] at leaf ⊢ <;> omega
    refine ⟨rfl, ?_⟩
    change 2*3^(odds w+spent) ≤ 2^w.length*3^(degree a)
    calc
      _ = (2*3^(odds w))*3^spent := by rw [pow_add]; ring
      _ ≤ (3*2^w.length)*3^spent := Nat.mul_le_mul_right _ (one_price path)
      _ = 2^w.length*3^(spent+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)
  | true =>
    change v < 21 at bound
    have large : 44 ≤ n := by cases a <;> simp [Leaf] at leaf <;> omega
    have hv : v = 19 := by
      rcases (show v = 1 ∨ v = 10 ∨ v = 19 by omega) with rfl | rfl | stay
      · have small := terminal ▸ one_small w.length
        omega
      · have small := terminal ▸ ten_small w.length
        omega
      · exact stay
    subst v
    have orbit := nineteen_orbit w.length
    rw [terminal] at orbit
    have endpt : n = 44 := by omega
    have len := orbit.2 endpt
    have count := (odds_le w).trans_eq len
    have data : a = false ∧ spent = 20 := by cases a <;> simp_all [Leaf]
    obtain ⟨rfl, rfl⟩ := data
    refine ⟨rfl, ?_⟩
    change 4*3^(odds w+20) ≤ 2^w.length*3^22
    rw [len]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms orbit_cost
end CollatzConjecture.OriginalPositiveCenterReverse
