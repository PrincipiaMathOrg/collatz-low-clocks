import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.SignedFiveAdaptive

/-! The shortened signed cycle supplies a visitor at every deep even exit. -/

namespace CollatzConjecture

open Function

/-- The original and shortened-cycle checkpoints have an exact common
output at nine shortcuts. The first checkpoint just halves. -/
theorem shortcut_signedSeventeen_deepExit_nine (k : ℕ) :
    shortcutStep^[9] (512 * (2 + 3 * k)) = 2 + 3 * k ∧
      shortcutStep^[9] (256 + 512 * k) = 2 + 3 * k := by
  refine ⟨?_, ?_⟩
  · rw [show 512 * (2 + 3 * k) = 1024 + 2 ^ 9 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 1024 = 2 by decide,
      show shortcutSlope 9 1024 = 1 by decide]
    ring
  · rw [show 256 + 512 * k = 256 + 2 ^ 9 * k by norm_num,
      shortcutIterate_add_pow, show shortcutStep^[9] 256 = 2 by decide,
      show shortcutSlope 9 256 = 3 by decide]

private theorem signedSeventeen_sevenSteps {m : ℕ} (hm : 0 < m) :
    shortcutStep^[7] (128 * m - 17) = 729 * m - 91 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one, show 128 * (k + 1) - 17 = 111 + 2 ^ 7 * k by omega,
      shortcutIterate_add_pow, show shortcutStep^[7] 111 = 638 by decide,
      show shortcutSlope 7 111 = 729 by decide]
  omega

/-- Shortening the old replay's last block ends at the signed phase
minus ninety-one, with six odd inputs in the seven-step final part. -/
theorem shortcut_signedSeventeen_shortened (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[11 * n + 7] (128 * (2048 ^ n * m) - 17) = 2187 ^ n * (729 * m) - 91 := by
  have hb := shortcutIterate_minusSeventeenBlocks n (128 * m) (by positivity : 0 < 128 * m)
  rw [Nat.add_comm, iterate_add_apply,
    show 128 * (2048 ^ n * m) = 2048 ^ n * (128 * m) by ring, hb,
    show 2187 ^ n * (128 * m) = 128 * (2187 ^ n * m) by ring,
    signedSeventeen_sevenSteps (by positivity : 0 < 2187 ^ n * m),
    show 729 * (2187 ^ n * m) = 2187 ^ n * (729 * m) by ring]

/-- At any exit divisible by 512, the shortened replay yields a positive
smaller unit with a common shortcut endpoint. -/
theorem signedSeventeen_deepExit_smallerUnitMerger {n m : ℕ} (hm : 0 < m)
    (hgate : (2187 ^ (n + 1) * m) % 512 = 17) :
    ∃ y, 0 < y ∧ Odd y ∧ ¬ 3 ∣ y ∧ y < 2048 ^ (n + 1) * m - 17 ∧
      shortcutStep^[11 * (n + 1) + 9] (2048 ^ (n + 1) * m - 17) =
        shortcutStep^[11 * n + 15] y := by
  let M := 2048 ^ n * m
  let V := 2187 ^ n * (729 * m)
  let k := V / 512
  let x := 128 * M - 17
  let y := 192 * M - 25
  have hN : 2187 ^ (n + 1) * m = 3 * V := by dsimp [V]; rw [pow_succ]; ring
  have hA : 2048 ^ (n + 1) * m = 2048 * M := by dsimp [M]; rw [pow_succ]; ring
  have hV : V = 347 + 512 * k := by rw [hN] at hgate; dsimp [k]; omega
  have hM : 0 < M := by dsimp [M]; positivity
  have hxOdd : Odd x := by rw [Nat.odd_iff]; dsimp [x]; omega
  have hxy : shortcutStep x = y := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hxOdd)]
    dsimp [x, y]
    omega
  have hyPos : 0 < y := by dsimp [y]; omega
  have hyOdd : Odd y := by rw [Nat.odd_iff]; dsimp [y]; omega
  have hyUnit : ¬ 3 ∣ y := by rintro ⟨q, hq⟩; dsimp [y] at hq; omega
  have hySize : y < 2048 ^ (n + 1) * m - 17 := by rw [hA]; dsimp [y]; omega
  have hyTrace : shortcutStep^[11 * n + 6] y = V - 91 := by
    have hxTrace : shortcutStep^[11 * n + 7] x = V - 91 :=
      shortcut_signedSeventeen_shortened n m hm
    rwa [show 11 * n + 7 = (11 * n + 6) + 1 by omega,
      iterate_add_apply, iterate_one, hxy] at hxTrace
  have hb : 2187 ^ (n + 1) * m - 17 = 512 * (2 + 3 * k) := by rw [hN, hV]; omega
  have hu : V - 91 = 256 + 512 * k := by rw [hV]; omega
  obtain ⟨hOld, hSide⟩ := shortcut_signedSeventeen_deepExit_nine k
  refine ⟨y, hyPos, hyOdd, hyUnit, hySize, ?_⟩
  rw [show 11 * (n + 1) + 9 = 9 + 11 * (n + 1) by omega,
    iterate_add_apply, shortcutIterate_minusSeventeenBlocks (n + 1) m hm, hb, hOld,
    show 11 * n + 15 = 9 + (11 * n + 6) by omega,
    iterate_add_apply, hyTrace, hu, hSide]

/-- The least unbounded unit cannot have a signed minus-seventeen replay
followed by an exit divisible by 512. -/
theorem signedSeventeen_deepExit_excluded_of_leastUnboundedUnit {n m : ℕ}
    (hm : 0 < m) (hun : HasUnboundedOrbit (2048 ^ (n + 1) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2048 ^ (n + 1) * m - 17 → ¬ 3 ∣ x → HasBoundedOrbit x) :
    (2187 ^ (n + 1) * m) % 512 ≠ 17 := by
  intro hgate
  obtain ⟨x, hpos, _, hunit, hlt, hcontact⟩ :=
    signedSeventeen_deepExit_smallerUnitMerger hm hgate
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcontact).2 (hmin x hpos hlt hunit))

#print axioms shortcut_signedSeventeen_deepExit_nine
#print axioms shortcut_signedSeventeen_shortened
#print axioms signedSeventeen_deepExit_smallerUnitMerger
#print axioms signedSeventeen_deepExit_excluded_of_leastUnboundedUnit

end CollatzConjecture
