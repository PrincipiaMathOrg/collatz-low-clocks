import Collatz.Community.Ledger.Row314Ray29Ordinary
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.BasinDensityBridge

namespace CollatzConjecture.Row314Ray29FirstEntrySplice

open Function Row314Ray29Ordinary

/-- The odd count is measured from the physical buyer, including its first 24 steps. -/
theorem splice (t i k : ℕ) (hi : 24 ≤ i) :
    shortcutStep^[i] (ray29 (t + 2^(i-24)*k)) =
      shortcutStep^[i] (ray29 t) + 3^(11 + shortcutOddCount i (ray29 t))*k := by
  have hp : (2:ℕ)^i = 2^24 * 2^(i-24) := by
    calc
      (2:ℕ)^i = 2^(24 + (i-24)) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
      _ = _ := pow_add _ _ _
  have hstride : (2972033482752:ℕ) = 2^24 * 3^11 := by decide
  have haddr : ray29 (t+2^(i-24)*k) = ray29 t + 2^i*(3^11*k) := by
    unfold ray29
    rw [hstride, hp]
    ring
  rw [haddr, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, pow_add]
  ac_rfl

private theorem rooted_along (h n : ℕ) :
    ReachesOne n ↔ ReachesOne (shortcutStep^[h] n) := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate h n
  rw [← hj]
  exact (reachesOne_iff_iterate j n).symm

/-- Any endpoint produced within the rooted original prefix also reaches one. -/
theorem rooted_below {m t i k y z : ℕ}
    (prior : ∀ j < m, ReachesOne (ray29 j)) (hi : 24 ≤ i)
    (entry : shortcutStep^[i] (ray29 t) = y)
    (address : z = y + 3^(11 + shortcutOddCount i (ray29 t))*k)
    (earlier : t + 2^(i-24)*k < m) : ReachesOne z := by
  have endpoint := (rooted_along i _).mp (prior _ earlier)
  rwa [splice t i k hi, entry, ← address] at endpoint

/-- Every nonreaching value at the splice address gives a lower bound, even without
    a supplied contact with the failed buyer. -/
theorem nonreaching_bound {m t i k y z : ℕ}
    (prior : ∀ j < m, ReachesOne (ray29 j)) (hi : 24 ≤ i)
    (entry : shortcutStep^[i] (ray29 t) = y)
    (address : z = y + 3^(11 + shortcutOddCount i (ray29 t))*k)
    (bad : ¬ ReachesOne z) : m ≤ t + 2^(i-24)*k := by
  exact Nat.le_of_not_gt (fun earlier => bad (rooted_below prior hi entry address earlier))

/-- A point meeting the failed buyer at two shortcut clocks forces the spliced index up to m. -/
theorem first_failed_bound {m t i k y z : ℕ}
    (prior : ∀ j < m, ReachesOne (ray29 j)) (failed : ¬ ReachesOne (ray29 m))
    (hi : 24 ≤ i) (entry : shortcutStep^[i] (ray29 t) = y)
    (address : z = y + 3^(11 + shortcutOddCount i (ray29 t))*k)
    (contact : ∃ a b : ℕ, shortcutStep^[a] z = shortcutStep^[b] (ray29 m)) :
    m ≤ t + 2^(i-24)*k := by
  apply Nat.le_of_not_gt
  intro earlier
  obtain ⟨a,b,meet⟩ := contact
  have hz := rooted_below prior hi entry address earlier
  have end_z := (rooted_along a z).mp hz
  rw [meet] at end_z
  exact failed ((rooted_along b (ray29 m)).mpr end_z)

/-- The same conclusion accepts a contact at arbitrary ordinary, unaccelerated clocks. -/
theorem ordinary_component_bound {m t i k y z : ℕ}
    (prior : ∀ j < m, ReachesOne (ray29 j)) (failed : ¬ ReachesOne (ray29 m))
    (hi : 24 ≤ i) (entry : shortcutStep^[i] (ray29 t) = y)
    (address : z = y + 3^(11 + shortcutOddCount i (ray29 t))*k)
    (contact : ∃ a b : ℕ, collatzStep^[a] z = collatzStep^[b] (ray29 m)) :
    m ≤ t + 2^(i-24)*k := by
  apply nonreaching_bound prior hi entry address
  intro hz
  obtain ⟨a,b,meet⟩ := contact
  have at_end := (reachesOne_iff_iterate a z).mpr hz
  rw [meet] at at_end
  exact failed ((reachesOne_iff_iterate b (ray29 m)).mp at_end)

#print axioms splice
#print axioms rooted_below
#print axioms nonreaching_bound
#print axioms first_failed_bound
#print axioms ordinary_component_bound

end CollatzConjecture.Row314Ray29FirstEntrySplice
