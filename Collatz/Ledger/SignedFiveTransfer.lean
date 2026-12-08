import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutRepresentatives

/-! Transport from the positive lift of the signed orbit through `-5`
to a smaller positive start along a pure odd prefix. -/

namespace CollatzConjecture

open Function

private theorem shortcut_signedFive_round (m : ℕ) (hm : 0 < m) :
    shortcutStep^[3] (8 * m - 5) = 9 * m - 5 := by
  have he : 8 * m - 5 = 3 + 2 ^ 3 * (m - 1) := by norm_num; omega
  rw [he, shortcutIterate_add_pow, show shortcutStep^[3] 3 = 4 by decide,
    show shortcutSlope 3 3 = 9 by decide]
  omega

/-- Repeating the shortcut word odd, odd, even implements the signed
`-5` multiplier on positive lifts. -/
theorem shortcut_signedFive_periods (n m : ℕ) (hm : 5 ≤ m) :
    shortcutStep^[3 * n] (2 ^ (3 * n) * m - 5) = 3 ^ (2 * n) * m - 5 := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hclock : 3 * (n + 1) = 3 * n + 3 := by omega
    have hodd : 2 * (n + 1) = 2 * n + 2 := by omega
    have hprod : 2 ^ (3 * (n + 1)) * m = 8 * (2 ^ (3 * n) * m) := by
      rw [hclock, pow_add]
      ring
    rw [hprod, hclock, iterate_add_apply,
      shortcut_signedFive_round _ (by positivity : 0 < 2 ^ (3 * n) * m)]
    rw [show 9 * (2 ^ (3 * n) * m) = 2 ^ (3 * n) * (9 * m) by ring,
      ih (9 * m) (by omega), hodd, pow_add]
    ring_nf

/-- The affine pair used after the signed `-5` periods has the same
shortcut endpoint. The two direct source clocks differ by one. -/
theorem signedFive_affineGate (k : ℕ) :
    shortcutStep^[8] (99 + 512 * k) = 11 + 54 * k ∧
      shortcutStep^[7] (51 + 256 * k) = 11 + 54 * k := by
  constructor
  · rw [show 99 + 512 * k = 99 + 2 ^ 8 * (2 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 99 = 11 by decide,
      show shortcutSlope 8 99 = 27 by decide]
    ring
  · rw [show 51 + 256 * k = 51 + 2 ^ 7 * (2 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[7] 51 = 11 by decide,
      show shortcutSlope 7 51 = 27 by decide]
    ring

/-- Any merger from the terminal pair is enough. The smaller visitor is
positive, odd, and prime to three, regardless of the later merger clocks. -/
theorem signedFive_smallerVisitor_of_merge {n m b y i j : ℕ} (hm : 0 < m)
    (hb : b = 3 ^ (2 * (n + 1)) * (8 * m) - 5)
    (hy : y = 3 ^ (2 * (n + 1)) * (4 * m) - 1)
    (hmerge : shortcutStep^[i] b = shortcutStep^[j] y) :
    ∃ x, 0 < x ∧ Odd x ∧ ¬3 ∣ x ∧ x < 2 ^ (3 * (n + 1)) * (8 * m) - 5 ∧
      shortcutStep^[i + 3 * (n + 1)] (2 ^ (3 * (n + 1)) * (8 * m) - 5) =
        shortcutStep^[j + (2 * n + 1)] x := by
  let x : ℕ := 2 ^ (2 * n + 1) * (12 * m) - 1
  have hxform : x = 12 * (2 ^ (2 * n + 1) * m) - 1 := by dsimp only [x]; ring_nf
  have hxpos : 0 < 2 ^ (2 * n + 1) * m := by positivity
  have haform : 2 ^ (3 * (n + 1)) * (8 * m) = 32 * (2 ^ (3 * n + 1) * m) := by
    rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega, pow_add]
    ring
  have hmono : 2 ^ (2 * n + 1) * m ≤ 2 ^ (3 * n + 1) * m :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hstart : x + 1 = 2 ^ (2 * n + 1) * (12 * m) := by dsimp only [x]; omega
  have hpre : AllOddShortcutPrefix (2 * n + 1) x :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hstart]; exact dvd_mul_right _ _)
  have hsp := shortcutIterate_add_one_of_allOdd hpre
  have hscaled : 3 ^ (2 * n + 1) * (x + 1) =
      2 ^ (2 * n + 1) * (3 ^ (2 * (n + 1)) * (4 * m)) := by
    rw [hstart, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_add]
    ring
  rw [hscaled] at hsp
  have hstep := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ (2 * n + 1)) hsp
  have hxHit : shortcutStep^[2 * n + 1] x = y := by rw [hy]; omega
  have haHit : shortcutStep^[3 * (n + 1)] (2 ^ (3 * (n + 1)) * (8 * m) - 5) = b := by
    rw [hb]
    exact shortcut_signedFive_periods _ _ (by omega)
  refine ⟨x, by omega, ?_, ?_, by rw [haform]; omega, ?_⟩
  · rw [hxform, Nat.odd_iff]
    omega
  · rintro ⟨q, hq⟩
    omega
  · rwa [iterate_add_apply, iterate_add_apply, haHit, hxHit]

/-- A least unbounded start cannot have the indicated period followed by
the explicit affine gate. -/
theorem signedFive_gate_excluded_of_leastUnboundedUnit {n m : ℕ} (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (3 * (n + 1)) * (8 * m) - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * (n + 1)) * (8 * m) - 5 →
      ¬3 ∣ x → HasBoundedOrbit x) :
    3 ^ (2 * (n + 1)) * (8 * m) % 512 ≠ 104 := by
  intro hgate
  let v : ℕ := 3 ^ (2 * (n + 1)) * (8 * m)
  let k := v / 512
  have hV : v = 104 + 512 * k := by change v % 512 = 104 at hgate; dsimp only [k]; omega
  have hb : v - 5 = 99 + 512 * k := by omega
  have hv : v = 2 * (3 ^ (2 * (n + 1)) * (4 * m)) := by dsimp only [v]; ring
  have hy : 3 ^ (2 * (n + 1)) * (4 * m) - 1 = 51 + 256 * k := by omega
  obtain ⟨hold, hnew⟩ := signedFive_affineGate k
  have hmerge : shortcutStep^[8] (v - 5) = shortcutStep^[7] (3 ^ (2 * (n + 1)) * (4 * m) - 1) :=
    by rw [hb, hy, hold, hnew]
  obtain ⟨x, hx, _, hxunit, hlt, he⟩ := signedFive_smallerVisitor_of_merge hm
    (b := v - 5) (y := 3 ^ (2 * (n + 1)) * (4 * m) - 1) rfl rfl hmerge
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint he).2 (hmin x hx hlt hxunit))

#print axioms shortcut_signedFive_periods
#print axioms signedFive_affineGate
#print axioms signedFive_smallerVisitor_of_merge
#print axioms signedFive_gate_excluded_of_leastUnboundedUnit

end CollatzConjecture
