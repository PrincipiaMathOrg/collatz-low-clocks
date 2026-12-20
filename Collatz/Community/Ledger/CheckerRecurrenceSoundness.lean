/-!
# Checker recurrence soundness (abstract core)

Formalization of the explicit arithmetic in part `lean-0b0f78a39179`
(tcejvan19's checker-soundness statement), not a new mechanism.

Plain significance: over seven refinement steps, if the live count `R`
obeys `R (d+1) + L (d+1) = 2 * R d` where `L` counts FIRST-payment
leaves only, then the contraction `17 * R 25 ≤ 13 * R 18` is exactly
equivalent to the checker inequality
`2163 * R 18 ≤ 17 * (64*L 19 + 32*L 20 + … + L 25)`.
Counting non-first leaves only inflates the right-hand side, so the
inflated checker inequality does not imply contraction (explicit
countermodel below); first-ness / prefix-free accounting is therefore
load-bearing and enters here as the recurrence hypothesis itself.
Pointwise offspring `17 * R (k+1) ≤ 13 * R k` at every step is not
assumed: it would force `R` to reach `0`.

Explicit remaining links (not proved here): identification of `R`
with `RayLocalContraction.live` on rays 29/40, that the actual leaf
counts are first-payment/prefix-free so the recurrence holds, leaf
validity at caller price, and any composition toward
`noDivergentOrbit` / `noNontrivialCycle`. No callback is discharged.
-/

namespace CheckerRecurrenceSoundness

/-- Weighted first-payment leaf sum over depths `19 … 25`:
`∑ i=1..7, 2^(7-i) * L (18+i)`. -/
def weightedLeafSum (L : Nat → Nat) : Nat :=
  64 * L 19 + 32 * L 20 + 16 * L 21 + 8 * L 22 + 4 * L 23 + 2 * L 24 + L 25

/-- Seven one-step recurrences unfold to the seven-step accounting
identity `R 25 + weightedLeafSum L = 128 * R 18`. -/
theorem seven_step_accounting {R L : Nat → Nat}
    (h18 : R 19 + L 19 = 2 * R 18)
    (h19 : R 20 + L 20 = 2 * R 19)
    (h20 : R 21 + L 21 = 2 * R 20)
    (h21 : R 22 + L 22 = 2 * R 21)
    (h22 : R 23 + L 23 = 2 * R 22)
    (h23 : R 24 + L 24 = 2 * R 23)
    (h24 : R 25 + L 25 = 2 * R 24) :
    R 25 + weightedLeafSum L = 128 * R 18 := by
  unfold weightedLeafSum
  omega

/-- The checker equivalence: under the seven-step accounting identity
(first-payment leaves), contraction over the window is equivalent to
the weighted checker inequality. Note `2163 = 17 * 128 - 13`. -/
theorem contraction_iff_checker {R L : Nat → Nat}
    (hrec : R 25 + weightedLeafSum L = 128 * R 18) :
    17 * R 25 ≤ 13 * R 18 ↔ 2163 * R 18 ≤ 17 * weightedLeafSum L := by
  omega

/-- Soundness direction packaged: recurrence at each of the seven
steps plus the checker inequality gives the contraction. -/
theorem contraction_of_checker {R L : Nat → Nat}
    (h18 : R 19 + L 19 = 2 * R 18)
    (h19 : R 20 + L 20 = 2 * R 19)
    (h20 : R 21 + L 21 = 2 * R 20)
    (h21 : R 22 + L 22 = 2 * R 21)
    (h22 : R 23 + L 23 = 2 * R 22)
    (h23 : R 24 + L 24 = 2 * R 23)
    (h24 : R 25 + L 25 = 2 * R 24)
    (hcheck : 2163 * R 18 ≤ 17 * weightedLeafSum L) :
    17 * R 25 ≤ 13 * R 18 :=
  (contraction_iff_checker
    (seven_step_accounting h18 h19 h20 h21 h22 h23 h24)).mpr hcheck

/-- Inflating the leaf sum (counting non-first leaves) only makes the
checker inequality easier to satisfy. -/
theorem checker_mono {r s s' : Nat} (hle : s ≤ s')
    (h : 2163 * r ≤ 17 * s) : 2163 * r ≤ 17 * s' := by
  omega

/-- But the inflated inequality is unsound: with `R 18 = 17`, no
first-payment leaves (`weightedLeafSum = 0`, so `R 25 = 128 * 17`),
contraction fails, while an inflated sum of `2163` passes the
checker inequality. First-ness cannot be dropped. -/
theorem nonfirst_counting_unsound :
    ¬ (17 * (128 * 17) ≤ 13 * 17) ∧ 2163 * 17 ≤ 17 * 2163 := by
  decide

/-- Pointwise offspring contraction at every step forces extinction:
`R` strictly decreases while positive, so it reaches `0`. This is
why the seven-step window form, not a pointwise form, is the right
checker statement. -/
theorem eventually_zero_of_pointwise {R : Nat → Nat}
    (h : ∀ k, 17 * R (k + 1) ≤ 13 * R k) : ∃ k, R k = 0 := by
  have key : ∀ m k, R k ≤ m → ∃ j, R j = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      exact ⟨k, by omega⟩
    | succ m ih =>
      intro k hk
      by_cases hk0 : R k = 0
      · exact ⟨k, hk0⟩
      · have hlt : R (k + 1) < R k := by
          have := h k
          omega
        exact ih (k + 1) (by omega)
  exact key (R 0) 0 (by omega)

/-- Once extinct under pointwise contraction, `R` stays extinct. -/
theorem zero_stays_zero_of_pointwise {R : Nat → Nat}
    (h : ∀ k, 17 * R (k + 1) ≤ 13 * R k) {k : Nat} (hk : R k = 0) :
    R (k + 1) = 0 := by
  have := h k
  omega

end CheckerRecurrenceSoundness

#print axioms CheckerRecurrenceSoundness.seven_step_accounting
#print axioms CheckerRecurrenceSoundness.contraction_iff_checker
#print axioms CheckerRecurrenceSoundness.contraction_of_checker
#print axioms CheckerRecurrenceSoundness.nonfirst_counting_unsound
#print axioms CheckerRecurrenceSoundness.eventually_zero_of_pointwise
