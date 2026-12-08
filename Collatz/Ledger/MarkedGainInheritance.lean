import Collatz.Ledger.ShortcutEndpointCommonHit
import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.ExitLandingCount
import Collatz.Ledger.RawExitAncestorCount

/-! # Eventual inheritance of bounded-score paths to a moving target -/

namespace CollatzConjecture

open Finset Function

private theorem exists_common_anchor_of_bounded_sources (f : ℕ → ℕ) (n A : ℕ) :
    ∃ J : ℕ, ∀ u ≤ A, (∃ t s : ℕ, f^[s] u = f^[t] n) → ∃ r : ℕ, f^[r] u = f^[J] n := by
  classical
  let meets (u t : ℕ) : Prop := ∃ s : ℕ, f^[s] u = f^[t] n
  let clock (u : ℕ) := if h : ∃ t, meets u t then Nat.find h else 0
  let J := (range (A+1)).sup clock
  refine ⟨J, ?_⟩
  intro u hu hhit
  have hmeets : ∃ t, meets u t := hhit
  have hc : clock u ≤ J := le_sup (f := clock) (mem_range.mpr (by omega))
  have hm : meets u (clock u) := by
    dsimp only [clock]
    rw [dite_eq_left hmeets]
    exact Nat.find_spec hmeets
  obtain ⟨r, hr⟩ := hm
  refine ⟨r+(J-clock u), ?_⟩
  rw [Nat.add_comm r, iterate_add_apply, hr, ← iterate_add_apply, Nat.sub_add_cancel hc]

/-- All starts in a fixed physical cutoff that ever meet the shortcut ray
reach one common finite anchor on it. -/
theorem exists_shortcut_common_anchor_of_bounded_sources (n A : ℕ) :
    ∃ J : ℕ, ∀ u ≤ A, (∃ t s : ℕ, shortcutStep^[s] u = shortcutStep^[t] n) →
      ∃ r : ℕ, shortcutStep^[r] u = shortcutStep^[J] n :=
  exists_common_anchor_of_bounded_sources shortcutStep n A

/-- A common suffix preserves exactly the ratio of endpoint scores of its two
incoming histories. The identity is written without division. -/
theorem shortcutEndpointScore_cross_mul_after_common_hit {u n r J : ℕ}
    (hhit : shortcutStep^[r] u = shortcutStep^[J] n) (L : ℕ) :
    shortcutEndpointScore (r+L) u * shortcutEndpointScore J n =
      shortcutEndpointScore (J+L) n * shortcutEndpointScore r u := by
  rw [shortcutEndpointScore_add, shortcutEndpointScore_add, hhit]
  have hu := shortcutEndpointScore_add r 0 u
  have hn := shortcutEndpointScore_add J 0 n
  rw [Nat.add_zero, hhit] at hu
  rw [Nat.add_zero] at hn
  rw [hu, hn]
  ring

/-- On an unbounded ray, all sufficiently late incoming histories with score
at most a fixed cutoff are continuations of paths into one finite anchor.
Their relative clock, odd count and gain are inherited exactly. -/
theorem exists_shortcut_high_gain_inherited_anchor {n : ℕ} (hn : HasUnboundedOrbit n) (A : ℕ) :
    ∃ J : ℕ, ∀ t ≥ J, ∀ u s : ℕ,
      shortcutStep^[s] u = shortcutStep^[t] n → shortcutEndpointScore s u ≤ (A : ℝ) →
      ∃ r : ℕ, shortcutStep^[r] u = shortcutStep^[J] n ∧
        s = r+(t-J) ∧
        shortcutOddCount s u + shortcutOddCount J n =
          shortcutOddCount t n + shortcutOddCount r u ∧
        shortcutEndpointScore s u * shortcutEndpointScore J n =
          shortcutEndpointScore t n * shortcutEndpointScore r u := by
  obtain ⟨J, hJ⟩ := exists_shortcut_common_anchor_of_bounded_sources n A
  refine ⟨J, ?_⟩
  intro t ht u s hhit hscore
  have hscore₀ : shortcutEndpointScore 0 u = (u : ℝ) := by
    simp [shortcutEndpointScore, shortcutOddCount]
  have huR : (u : ℝ) ≤ A := by
    rw [← hscore₀]
    exact (shortcutEndpointScore_mono u (Nat.zero_le s)).trans hscore
  have hu : u ≤ A := by exact_mod_cast huR
  obtain ⟨r, hr⟩ := hJ u hu ⟨t, s, hhit⟩
  obtain ⟨hclock, hodd⟩ := shortcutWitnessLags_eq hn hhit hr
  have htclock : J+(t-J) = t := Nat.add_sub_of_le ht
  have hs : s = r+(t-J) := by omega
  refine ⟨r, hr, hs, by omega, ?_⟩
  have htransport := shortcutEndpointScore_cross_mul_after_common_hit hr (t-J)
  rwa [← hs, htclock] at htransport

/-- Beyond one anchor time depending on the ray and the low cutoff, new odd
ancestors must come from failed low landings. This holds at every source
cutoff and includes arrivals of any clock. -/
theorem exists_rawOdd_new_ancestors_le_failed_firstOddLanding (n A : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ t ≥ j, ∀ X : ℕ,
      oddPredecessorFraction (collatzStep^[t] n) X -
        oddPredecessorFraction (collatzStep^[j] n) X ≤
          positiveStartsFraction (fun u => Odd u ∧ firstOddLanding A u = none) X := by
  obtain ⟨J, hJ⟩ := exists_common_anchor_of_bounded_sources collatzStep n A
  refine ⟨J, ?_⟩
  intro j hj t ht X
  let P (u : ℕ) := Odd u ∧ reachesTarget (collatzStep^[t] n) u
  let Q (u : ℕ) := reachesTarget (collatzStep^[j] n) u
  have hforward {u r a b : ℕ} (hr : collatzStep^[r] u = collatzStep^[a] n) (hab : a ≤ b) :
      reachesTarget (collatzStep^[b] n) u := by
    refine ⟨(b-a)+r, ?_⟩
    rw [iterate_add_apply, hr, ← iterate_add_apply, Nat.sub_add_cancel hab]
  have hold : (fun u => Odd u ∧ Q u) = (fun u => P u ∧ Q u) := by
    funext u
    apply propext
    constructor
    · rintro ⟨ho, r, hr⟩
      exact ⟨⟨ho, hforward hr ht⟩, r, hr⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  have hfresh (u : ℕ) (hu : P u ∧ ¬Q u) : Odd u ∧ firstOddLanding A u = none := by
    refine ⟨hu.1.1, ?_⟩
    cases hland : firstOddLanding A u with
    | none => rfl
    | some b =>
      exfalso
      obtain ⟨hb, _, i, hi⟩ := firstOddLanding_some_spec hland
      obtain ⟨s, hs⟩ := hu.1.2
      have hbmeet : ∃ v r : ℕ, collatzStep^[r] b = collatzStep^[v] n := by
        rcases le_total i s with his | hsi
        · refine ⟨t, s-i, ?_⟩
          rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel his, hs]
        · refine ⟨(i-s)+t, 0, ?_⟩
          simp only [iterate_zero_apply]
          rw [iterate_add_apply, ← hs, ← iterate_add_apply, Nat.sub_add_cancel hsi, hi]
      obtain ⟨r, hr⟩ := hJ b hb hbmeet
      have hreach : collatzStep^[r+i] u = collatzStep^[J] n := by
        rw [iterate_add_apply, hi, hr]
      exact hu.2 (hforward hreach hj)
  have hbound := positiveStartsFraction_mono hfresh X
  have hsplit := positiveStartsFraction_inter_add_inter_not P Q X
  change positiveStartsFraction P X - positiveStartsFraction (fun u => Odd u ∧ Q u) X ≤ _
  rw [hold]
  linarith only [hsplit, hbound]

#print axioms exists_shortcut_common_anchor_of_bounded_sources
#print axioms shortcutEndpointScore_cross_mul_after_common_hit
#print axioms exists_shortcut_high_gain_inherited_anchor
#print axioms exists_rawOdd_new_ancestors_le_failed_firstOddLanding

end CollatzConjecture
