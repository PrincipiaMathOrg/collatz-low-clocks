import Collatz.Community.Ledger.SelectorThreeMergers2

/- Crossed 52 percent Mersenne table, arithmetic kernel
   (lean-e357e8803121). Exact covered-class count and CRT
   address realization. NOT established: the ternary and
   binary certificates, Q(c(9s)) filtering at original
   B(9s), cofactor paths. Collatz is not proved;
   remainder released open. -/

namespace MersenneCrossed52Core

theorem count_identity :
    111 * 2 ^ 30 + 132 * (3829 * 32768 + 231) = 135747237660 := by
  norm_num

theorem denominator_identity : 243 * 2 ^ 30 = 260919263232 := by
  norm_num

theorem coverage_above_52 :
    52 * 260919263232 < 100 * 135747237660 := by
  norm_num

theorem coverage_below_521 :
    1000 * 135747237660 < 521 * 260919263232 := by
  norm_num

/-- Every address (r, l, h) is realized by the stated
    cofinal family: t mod 243 = r, s = 729 * t satisfies
    s mod 32768 = l and (s / 32768) mod 32768 = h. -/
theorem crt_address {r l h q : ℕ} (hr : r < 243) (hl : l < 32768)
    (hh : h < 32768) :
    let t := 184683593728 * r + 66318654825 * (l + 32768 * h) +
      260919263232 * q
    t % 243 = r ∧ (729 * t) % 32768 = l ∧
      ((729 * t) / 32768) % 32768 = h := by
  intro t
  have ht : t = r + 243 * (760014789 * r + 272916275 * (l + 32768 * h) +
      1073741824 * q) := by
    simp only [t]
    ring
  have hs : 729 * t = l + 32768 * (h + 32768 *
      (125388 * r + 45026 * l + 1475411968 * h + 177147 * q)) := by
    simp only [t]
    ring
  refine ⟨by omega, by omega, ?_⟩
  have hdiv : (729 * t) / 32768 = h + 32768 *
      (125388 * r + 45026 * l + 1475411968 * h + 177147 * q) := by
    set K := 125388 * r + 45026 * l + 1475411968 * h + 177147 * q with hK
    rw [hs]
    omega
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh]

end MersenneCrossed52Core
