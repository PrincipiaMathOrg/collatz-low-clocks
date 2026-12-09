import Collatz.Ledger.MinimumShortcutScore
import Collatz.Ledger.ShortcutLandingBudgetOddCount

/-! # An odd-count obstruction from timed arrivals at a fixed target -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Classical Topology

/-- A continuation from a forward-critical target contributes at least
`log 2 / log 3` times its shortcut clock to the odd count. -/
theorem shortcut_oddCount_ge_of_hit_forward_critical {n r j m : ℕ}
    (hj : j ≤ m) (hhit : shortcutStep^[j] n = r)
    (hcritical : ∀ t : ℕ, 2 ^ t ≤ 3 ^ shortcutOddCount t r) :
    (shortcutOddCount j n : ℝ) + (Real.log 2 / Real.log 3) * (m - j : ℕ) ≤
      (shortcutOddCount m n : ℝ) := by
  have hp := hcritical (m - j)
  have hpow : (2 : ℝ) ^ (m - j) ≤ (3 : ℝ) ^ shortcutOddCount (m - j) r := by
    exact_mod_cast hp
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  have hα : Real.log 2 / Real.log 3 * (m - j : ℕ) ≤
      (shortcutOddCount (m - j) r : ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).2 (by simpa [mul_comm] using h)
  have hK := shortcutOddCount_add j (m - j) n
  rw [Nat.add_sub_of_le hj, hhit] at hK
  rw [hK, Nat.cast_add]
  exact add_le_add_right hα _

/-- Starts in the physical factor-four shell with the stated arrival
certificate. The nominal arrival time and allowed errors may depend on
the source height. -/
noncomputable def timedOddArrivals (Y r : ℕ) (arrival error : ℝ) : Finset ℕ :=
  (Ioc (Y / 4) Y).filter fun n => Odd n ∧ ∃ j : ℕ, shortcutStep^[j] n = r ∧
    (j : ℝ) ≤ arrival + error ∧ (j : ℝ) / 2 - error ≤ shortcutOddCount j n

/-- The number of odd starts in the factor-four shell with at least the
given fraction of odd inputs at the specified shortcut clock. -/
noncomputable def shortcutOddCountShell (Y m : ℕ) (threshold : ℝ) : Finset ℕ :=
  (Ioc (Y / 4) Y).filter
    (fun n => Odd n ∧ threshold * m ≤ (shortcutOddCount m n : ℝ))

/-- A timed arriving family at an actual target is contained in the
large-odd-count event whenever the clock and error allowances fit. -/
theorem timedOddArrivals_subset_shortcutOddCountShell {Y r m : ℕ} {arrival error p : ℝ}
    (hα : (1 / 2 : ℝ) ≤ Real.log 2 / Real.log 3)
    (hclock : arrival + error ≤ m)
    (hmargin : let α := Real.log 2 / Real.log 3
      (α - 1/2) * (arrival + error) + error ≤ (α - p) * m)
    (hcritical : ∀ t : ℕ, 2 ^ t ≤ 3 ^ shortcutOddCount t r) :
    timedOddArrivals Y r arrival error ⊆ shortcutOddCountShell Y m p := by
  classical
  intro n hn
  obtain ⟨hS, hodd, j, hhit, hj, hk⟩ := mem_filter.mp hn
  have hjm : j ≤ m := by exact_mod_cast hj.trans hclock
  have hadd := shortcut_oddCount_ge_of_hit_forward_critical hjm hhit hcritical
  have hb := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hα)
  rw [Nat.cast_sub hjm] at hadd
  have hfinal : p * (m : ℝ) ≤ shortcutOddCount m n := by
    dsimp only at hmargin
    linarith only [hadd, hb, hk, hmargin]
  exact mem_filter.mpr ⟨hS, hodd, hfinal⟩

/-- A density-zero bound for actual odd counts rules out an escaping orbit
if each fixed odd unit receives positive-density timed arrivals with these
clock and count margins. The arrival floor is an explicit hypothesis. -/
theorem noDivergentOrbit_of_timed_arrivals_and_oddCount_density_zero
    (M : ℕ → ℕ) (arrival error : ℕ → ℝ) (p : ℝ)
    (hα : (1 / 2 : ℝ) ≤ Real.log 2 / Real.log 3)
    (hclock : ∀ᶠ Y in atTop, arrival Y + error Y ≤ M Y)
    (hmargin : ∀ᶠ Y in atTop, let α := Real.log 2 / Real.log 3
      (α - 1/2) * (arrival Y + error Y) + error Y ≤ (α - p) * M Y)
    (hfloor : ∀ r : ℕ, Odd r → ¬ 3 ∣ r → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ Y : ℕ in atTop, c * (Y : ℝ) ≤ (timedOddArrivals Y r (arrival Y) (error Y)).card)
    (hzero : Tendsto (fun Y : ℕ => (shortcutOddCountShell Y (M Y) p).card / (Y : ℝ)) atTop (𝓝 0)) :
    NoDivergentOrbit := by
  intro n hn
  by_contra hu
  have huu : HasUnboundedOrbit n := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hu
  obtain ⟨r, hr, hrunit, hcritical, _⟩ := exists_unit_critical_in_both_directions_of_unbounded hn huu
  obtain ⟨c, hc, hlow⟩ := hfloor r hr hrunit
  have hupper := hzero.eventually_lt_const hc
  have hpos : ∀ᶠ Y : ℕ in atTop, 0 < Y := eventually_gt_atTop 0
  have hbad : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hclock, hmargin, hlow, hupper, hpos] with Y ht hb hl hh hY
    have hcY : (0 : ℝ) < Y := by exact_mod_cast hY
    have hsub := timedOddArrivals_subset_shortcutOddCountShell
      (Y := Y) (r := r) (m := M Y) (p := p) hα ht hb hcritical
    have hcard : ((timedOddArrivals Y r (arrival Y) (error Y)).card : ℝ) ≤
        (shortcutOddCountShell Y (M Y) p).card := by
      exact_mod_cast card_le_card hsub
    exact (not_lt_of_ge ((le_div_iff₀ hcY).2 (hl.trans hcard))) hh
  exact hbad.exists.choose_spec

#print axioms shortcut_oddCount_ge_of_hit_forward_critical
#print axioms timedOddArrivals_subset_shortcutOddCountShell
#print axioms noDivergentOrbit_of_timed_arrivals_and_oddCount_density_zero

end CollatzConjecture
