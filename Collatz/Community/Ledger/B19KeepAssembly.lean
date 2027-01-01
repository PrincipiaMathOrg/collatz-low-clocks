import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue assembly (stage 6 draft, do not submit
until foot/low/joint/small shards land)

Generic conversion: a Bool `all` gcd-failure check over any
finite gate list (with Nat constant/slope projections) and the
ten non-survivor founders in Nat form implies the Int dvd
hypothesis of stage 4 `ten_no_hit_of_catalogue_fail`, hence no
gate in the mapped Int catalogue is hit by any of the ten
founder forms. Each landed shard supplies its `shard_all_fail`;
the final file instantiates this over the concatenation of the
shard gate lists (small shard via `Prod.fst`/`Prod.snd`).

Not proved: catalogue completeness as a Keep superset,
occurrence completeness, exclusion, MarkedRows i=18.
-/

namespace CollatzConjecture.B19KeepAssembly

open CollatzConjecture.B19OccurrenceForms

def foundersNat : List (ℕ × ℕ) :=
  [(1862122546, 2293235712),
    (2156762674, 146767085568),
    (165573144370, 220150628352),
    (35359476274, 55037657088),
    (4889883991474, 21134460321792),
    (10314107873074, 10567230160896),
    (4254517810, 18345885696),
    (5235984946, 6115295232),
    (597281236786, 1174136684544),
    (100305042994, 165112971264)]

theorem foundersNat_map :
    nonSurvivorFounders
      = foundersNat.map (fun AM => ((AM.1 : ℤ), (AM.2 : ℤ))) := rfl

/-- Nat bridge: unequal residues mod `Nat.gcd M d` imply
the Int gcd does not divide `c - A`. -/
theorem not_dvd_of_nat_mod_ne {A M c d : ℕ}
    (h : c % Nat.gcd M d ≠ A % Nat.gcd M d) :
    ¬ (Int.gcd (M : ℤ) (d : ℤ) : ℤ) ∣ (c : ℤ) - A := by
  intro hdvd
  apply h
  have hg : Int.gcd (M : ℤ) (d : ℤ) = Nat.gcd M d := by
    simp [Int.gcd]
  rw [hg] at hdvd
  have hmod : (c : ℤ) % (Nat.gcd M d : ℤ)
      = (A : ℤ) % (Nat.gcd M d : ℤ) := by
    have hme : (c : ℤ) ≡ (A : ℤ)
        [ZMOD (Nat.gcd M d : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hneg : (Nat.gcd M d : ℤ) ∣ (A : ℤ) - c := by
        have := dvd_neg.mpr hdvd
        rwa [neg_sub] at this
      exact hneg
    exact hme
  omega

/-- Bool shard check to Int dvd failure, for any gate type
with Nat constant/slope projections. -/
theorem dvd_fail_of_all_fail {α : Type} {gates : List α}
    {c d : α → ℕ}
    (hall : gates.all (fun g => foundersNat.all (fun AM =>
      decide (c g % Nat.gcd AM.2 (d g)
        ≠ AM.1 % Nat.gcd AM.2 (d g)))) = true)
    {AM : ℤ × ℤ} (hAM : AM ∈ nonSurvivorFounders)
    {g : α} (hg : g ∈ gates) :
    ¬ (Int.gcd AM.2 (d g : ℤ) : ℤ) ∣ (c g : ℤ) - AM.1 := by
  rw [foundersNat_map] at hAM
  obtain ⟨AMn, hAMn, rfl⟩ := List.mem_map.mp hAM
  have h1 := List.all_eq_true.mp hall g hg
  have h2 := List.all_eq_true.mp h1 AMn hAMn
  have h3 : c g % Nat.gcd AMn.2 (d g)
      ≠ AMn.1 % Nat.gcd AMn.2 (d g) := of_decide_eq_true h2
  exact not_dvd_of_nat_mod_ne h3

/-- Ten-incidence zero-hit over the mapped Int catalogue of
any gate list passing the Bool shard check. -/
theorem ten_no_hit_of_all_fail {α : Type} {gates : List α}
    {c d : α → ℕ}
    (hall : gates.all (fun g => foundersNat.all (fun AM =>
      decide (c g % Nat.gcd AM.2 (d g)
        ≠ AM.1 % Nat.gcd AM.2 (d g)))) = true) :
    ∀ AM ∈ nonSurvivorFounders,
      ∀ p ∈ gates.map (fun g => ((c g : ℤ), (d g : ℤ))),
        ∀ u v : ℤ, AM.1 + AM.2 * u ≠ p.1 + p.2 * v := by
  apply ten_no_hit_of_catalogue_fail
  intro AM hAM p hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
  exact dvd_fail_of_all_fail hall hAM hg

end CollatzConjecture.B19KeepAssembly
