import Mathlib
import Collatz.Community.Ledger.B19CatalogueZeroHit

/-!
# Joint B19 occurrence forms (stage 4)

Source: delegate `lean-3441c5cdd640`; stages 1-3 landed
(`B19Survivor` 16e0c888, `B19MeetCriterion` af2621d1,
`B19CatalogueZeroHit` d4bb3390). Exact rows from the
hostile replay n-13821c4555: for each of the 11 direct
primitive occurrences (node, ordinal), the B19 form at
`t = t0 + ts * u` equals the buyer form at the primitive
parameter `u0 + us * u`, and the founder form `A + M * u`
satisfies `A = 82 + 288 * h`, `M = 288 * hs`. The ten
non-survivor founder pairs are pinned as explicit data,
with the conditional zero-hit assembly: if every gate in
an explicit catalogue fails the stage-2 gcd test against
each of the ten founders, no gate is hit by any of them.
This is the concrete target the catalogue reflection
shards must discharge (11618 gates, sharded under the
900s check cap).

Not proved: completeness of the 11 occurrences (reverse
enumeration over 4865 nodes, no via arrival), that the
Keep catalogue has 11618 gates, the ten zero-hits on the
actual catalogue, sole-survivor uniqueness, the
exclusion, or MarkedRows i=18. Mirror:
`audit/verify_lean_f_b19_occurrences.py` ALL PASS.
No axioms beyond the standard ones.
-/

namespace CollatzConjecture.B19OccurrenceForms

open CollatzConjecture.B19MeetCriterion
open CollatzConjecture.B19CatalogueZeroHit

/-- B19/buyer identities for the 11 occurrences, in node
order 143, 837, 1050, 1495, 2526, 3207, 4041, 4244,
4319, 4575, 4683. -/
theorem occurrence_identities :
    (∀ u : ℕ, 53767954 + 301989888 * (47948 + 59049 * u) = 4262383378 + 4353564672 * (3325 + 4096 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (210859 + 14348907 * u) = 70127117074 + 132239526912 * (481 + 32768 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (44410 + 59049 * u) = 268721938 + 1088391168 * (12322 + 16384 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (4215 + 6561 * u) = 732802834 + 967458816 * (1315 + 2048 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (1011 + 19683 * u) = 305365544722 + 743008370688 * (0 + 8 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (13662 + 59049 * u) = 20797714 + 136048896 * (30326 + 131072 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (378140407 + 387420489 * u) = 325902856978 + 892616806656 * (127932 + 131072 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (507 + 2187 * u) = 304148242 + 322486272 * (474 + 2048 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (624 + 729 * u) = 163475218 + 214990848 * (876 + 1024 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (21897790 + 43046721 * u) = 9181027090 + 99179645184 * (66676 + 131072 * u)) ∧
    (∀ u : ℕ, 53767954 + 301989888 * (2905622 + 4782969 * u) = 103334899474 + 705277476864 * (1244 + 2048 * u)) := by
  exact ⟨fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring,
    fun u => by ring⟩

/-- Founder forms are `82 + 288 * h` with slope a multiple
of 288, for all 11 occurrences in the same node order. -/
theorem founder_forms :
    (1862122546 = 82 + 288 * 6465703 ∧ 2293235712 = 288 * 7962624) ∧
    (2156762674 = 82 + 288 * 7488759 ∧ 146767085568 = 288 * 509607936) ∧
    (165573144370 = 82 + 288 * 574906751 ∧ 220150628352 = 288 * 764411904) ∧
    (35359476274 = 82 + 288 * 122775959 ∧ 55037657088 = 288 * 191102976) ∧
    (3681586 = 82 + 288 * 12783 ∧ 71663616 = 288 * 248832) ∧
    (4889883991474 = 82 + 288 * 16978763859 ∧ 21134460321792 = 288 * 73383542784) ∧
    (10314107873074 = 82 + 288 * 35812874559 ∧ 10567230160896 = 288 * 36691771392) ∧
    (4254517810 = 82 + 288 * 14772631 ∧ 18345885696 = 288 * 63700992) ∧
    (5235984946 = 82 + 288 * 18180503 ∧ 6115295232 = 288 * 21233664) ∧
    (597281236786 = 82 + 288 * 2073893183 ∧ 1174136684544 = 288 * 4076863488) ∧
    (100305042994 = 82 + 288 * 348281399 ∧ 165112971264 = 288 * 573308928) := by
  exact ⟨⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-- The ten non-survivor founder pairs `(A, M)`, in node
order excluding survivor 2526. -/
def nonSurvivorFounders : List (ℤ × ℤ) :=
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

theorem nonSurvivorFounders_length :
    nonSurvivorFounders.length = 10 := rfl

/-- Conditional ten-incidence zero-hit assembly: if every
gate in an explicit catalogue fails the gcd test against
each non-survivor founder, no gate is hit by any of the
ten founder forms. Discharging the hypothesis on the
actual 11618-gate catalogue is the remaining reflection
stage. -/
theorem ten_no_hit_of_catalogue_fail
    {gates : List (ℤ × ℤ)}
    (hfail : ∀ AM ∈ nonSurvivorFounders, ∀ g ∈ gates,
      ¬ (Int.gcd AM.2 g.2 : ℤ) ∣ g.1 - AM.1) :
    ∀ AM ∈ nonSurvivorFounders, ∀ g ∈ gates,
      ∀ u v : ℤ, AM.1 + AM.2 * u ≠ g.1 + g.2 * v := by
  intro AM hAM
  exact catalogue_no_hit (hfail AM hAM)

end CollatzConjecture.B19OccurrenceForms
