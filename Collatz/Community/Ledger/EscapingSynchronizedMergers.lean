import Collatz.Community.Ledger.SynchronizedMergerFamilies
import Collatz.Community.Ledger.EscapingComponentShellFrontier

/-! Synchronized marked merger groups inside every actual escaping component. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SynchronizedMerger

open Finset Function
open StationaryShell

theorem component_iterate_iff (root n t : ℕ) :
    InComponent root n ↔ InComponent root (shortcutStep^[t] n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inComponent_step_iff root _)

theorem unit_target_of_component_minimum {root a : ℕ} (ha : 0 < a)
    (hca : InComponent root a)
    (hmin : ∀ m, 0 < m → InComponent root m → a ≤ m) :
    ∃ z, 2 * a ≤ z ∧ z ≤ 3 * a + 1 ∧ z % 3 ≠ 0 ∧ InComponent root z := by
  have hta := (inComponent_step_iff root a).1 hca
  have ham : a ≤ shortcutStep a := hmin _ (shortcut_pos ha) hta
  have ho : ¬Even a := by
    intro he
    rw [shortcutStep, ite_eq_left he] at ham
    omega
  have ht : 2 * shortcutStep a = 3 * a + 1 := by
    rw [shortcutStep, ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  have hd (n : ℕ) : shortcutStep (2 * n) = n := by
    have he : Even (2 * n) := by rw [Nat.even_iff]; omega
    rw [shortcutStep, ite_eq_left he]
    omega
  by_cases hu : a % 3 ≠ 0
  · refine ⟨2 * a, by omega, by omega, by omega, ?_⟩
    apply (inComponent_step_iff root (2 * a)).2
    simpa only [hd] using hca
  · refine ⟨2 * shortcutStep a, by omega, by omega, by omega, ?_⟩
    apply (inComponent_step_iff root (2 * shortcutStep a)).2
    simpa only [hd] using hta

theorem synchronized_escaping_component_mergers : Package := by
  constructor
  · intro z hz hu k
    exact exists_marked_family hz hu k
  · intro root hroot hu
    have hunbounded : HasUnboundedOrbit root := hu
    obtain ⟨c, C, hc, hC, hforce⟩ := escaping_component_quadratic_forcing
    obtain ⟨a, ha, hca, hmin, hpopulation, hcontrast⟩ := hforce root hroot hunbounded
    obtain ⟨z, hza, hztop, hzu, hcz⟩ :=
      unit_target_of_component_minimum (by omega : 0 < a) hca hmin
    refine ⟨a, ha, hca, hmin, z, hza, hztop, hzu, hcz, ?_⟩
    intro k
    obtain ⟨L, S, hf⟩ := exists_marked_family (by omega : 16 ≤ z) hzu k
    refine ⟨L, S, hf, ?_⟩
    intro n hn t
    have hfn := hf.2.2.2.1 n hn
    have hcn : InComponent root n := by
      obtain ⟨i, j, heq⟩ := hcz
      refine ⟨i + (6 * k + L + 4), j, ?_⟩
      rw [iterate_add_apply, hfn.2.1, heq]
    exact hmin _ (shortcut_iterate_pos (by omega : 0 < n) t)
      ((component_iterate_iff root n t).1 hcn)

end CollatzConjecture.SynchronizedMerger


namespace CollatzConjecture.SynchronizedMerger

open Finset Function

theorem marked_family_height_card {z k L : ℕ} {S : Finset ℕ}
    (hf : MarkedFamily z k L S) {n : ℕ} (hn : n ∈ S) :
    n ≤ 2 ^ 166 * 162 ^ 5 * z * S.card ^ 5 := by
  have hD : 0 < 3 ^ k := by positivity
  have hsize := (hf.2.2.2.1 n hn).2.2.2.2.2
  have hB : 2 ^ (L + 4) ≤ 2 ^ 166 :=
    Nat.pow_le_pow_right (by decide) (by have := hf.2.1; omega)
  have hP : 64 ^ k ≤ 3 ^ k * (2 ^ k) ^ 5 := by
    calc
      64 ^ k ≤ (3 * 2 ^ 5) ^ k := Nat.pow_le_pow_left (by decide) k
      _ = 3 ^ k * (2 ^ k) ^ 5 := by
        rw [mul_pow]
        congr 1
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 5 k]
  have hbound : 3 ^ k * n ≤ 3 ^ k * (2 ^ 166 * z * (2 ^ k) ^ 5) := by
    have h1 := Nat.mul_le_mul_right (64 ^ k * z) hB
    have h2 := Nat.mul_le_mul_left (2 ^ 166 * z) hP
    nlinarith only [hsize, h1, h2, Nat.zero_le (3 ^ k * n)]
  have hn' : n ≤ 2 ^ 166 * z * (2 ^ k) ^ 5 := Nat.le_of_mul_le_mul_left hbound hD
  have hcard := Nat.pow_le_pow_left hf.2.2.1 5
  have hcard' := Nat.mul_le_mul_left (2 ^ 166 * z) hcard
  nlinarith only [hn', hcard']

theorem arbitrarily_large_polynomial_groups {z : ℕ} (hz : 16 ≤ z) (hu : z % 3 ≠ 0)
    (B : ℕ) :
    ∃ k L S, B < S.card ∧ MarkedFamily z k L S ∧
      ∀ n ∈ S, n ≤ 2 ^ 166 * 162 ^ 5 * z * S.card ^ 5 := by
  let k := 162 * (B + 1)
  obtain ⟨L, S, hf⟩ := exists_marked_family hz hu k
  refine ⟨k, L, S, ?_, hf, fun n hn => marked_family_height_card hf hn⟩
  have hp : k < 2 ^ k := Nat.lt_two_pow_self
  have hc := hf.2.2.1
  dsimp [k] at hp hc
  omega

end CollatzConjecture.SynchronizedMerger


namespace CollatzConjecture.SynchronizedMerger

open Finset Function

/-- Arbitrarily large groups at polynomial height retain the actual all-future minimum. -/
theorem escaping_polynomial_merger_groups {root : ℕ} (hroot : 0 < root)
    (hu : HasUnboundedOrbit root) :
    ∃ a : ℕ, 16 ≤ a ∧ CommonFuture root a ∧
      (∀ m : ℕ, 0 < m → CommonFuture root m → a ≤ m) ∧
      ∃ z : ℕ, 2 * a ≤ z ∧ z ≤ 3 * a + 1 ∧ z % 3 ≠ 0 ∧ CommonFuture root z ∧
        ∀ B : ℕ, ∃ k L S, B < S.card ∧ MarkedFamily z k L S ∧
          (∀ n ∈ S, n ≤ 2 ^ 166 * 162 ^ 5 * z * S.card ^ 5) ∧
          ∀ n ∈ S, ∀ t : ℕ, a ≤ shortcutStep^[t] n := by
  obtain ⟨a, ha, hca, hmin, z, hza, hztop, hzu, hcz, hgroups⟩ :=
    synchronized_escaping_component_mergers.2 root hroot hu
  refine ⟨a, ha, hca, hmin, z, hza, hztop, hzu, hcz, ?_⟩
  intro B
  let k := 162 * (B + 1)
  obtain ⟨L, S, hf, hfuture⟩ := hgroups k
  refine ⟨k, L, S, ?_, hf, fun n hn => marked_family_height_card hf hn, hfuture⟩
  have hp : k < 2 ^ k := Nat.lt_two_pow_self
  have hc := hf.2.2.1
  dsimp [k] at hp hc
  omega

end CollatzConjecture.SynchronizedMerger

namespace CollatzConjecture.SynchronizedMerger

open Function

theorem ordinary_clock (s n : ℕ) :
    collatzStep^[s + shortcutOddCount s n] n = shortcutStep^[s] n := by
  induction s generalizing n with
  | zero => simp [shortcutOddCount]
  | succ s ih =>
    by_cases he : Even n
    · have hstep : collatzStep n = shortcutStep n := by
        simp only [collatzStep, shortcutStep, ite_eq_left he]
      simp only [shortcutOddCount.eq_2, ite_eq_left he, Nat.add_zero]
      rw [show s + 1 + shortcutOddCount s (shortcutStep n) =
        (s + shortcutOddCount s (shortcutStep n)) + 1 by omega]
      rw [iterate_add_apply, iterate_one, hstep, ih, iterate_succ_apply]
    · have hstep : collatzStep^[2] n = shortcutStep n := by
        have he' : Even (3 * n + 1) := by
          rw [Nat.even_iff] at he ⊢
          omega
        simp only [show 2 = 1 + 1 by decide, iterate_add_apply, iterate_one,
          collatzStep, ite_eq_right he, ite_eq_left he', shortcutStep]
      rw [shortcutOddCount, ite_eq_right he]
      rw [show s + 1 + (shortcutOddCount s (shortcutStep n) + 1) =
        (s + shortcutOddCount s (shortcutStep n)) + 2 by omega]
      rw [iterate_add_apply, hstep, ih, iterate_succ_apply]

theorem marked_family_ordinary_clock {z k L : ℕ} {S : Finset ℕ}
    (hf : MarkedFamily z k L S) {n : ℕ} (hn : n ∈ S) :
    collatzStep^[7 * k + L + 9] n = z := by
  have h := hf.2.2.2.1 n hn
  have hc := ordinary_clock (6 * k + L + 4) n
  rw [h.2.2.1] at hc
  convert hc.trans h.2.1 using 1
  congr 1
  omega

end CollatzConjecture.SynchronizedMerger
