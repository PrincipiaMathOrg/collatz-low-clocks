import Mathlib
import Collatz.Community.Ledger.AffineSync
import Collatz.Community.Ledger.NonConvergentAboveMillion

/-! # Residues of orbit minima mod `2^19`, by a residue tree

`survivors k` is the list of residues `r < 2^k` that no level `j ≤ k` excludes. Level `j` excludes
`r mod 2^j` when `T^j r ≤ r` and `T^j (r + 2^j) < T^j r + 2^j` (`drops`). Then the affine map
`t ↦ T^j (r + 2^j t)` has slope `< 2^j`, so every `m ≡ r mod 2^j` with `m ≥ 2^j` descends at
step `j` (`drop_of_drops`).

* `mem_survivors`: if `m ≥ 2^K` and `m ≤ T^j m` for `1 ≤ j ≤ K`, then `m % 2^K ∈ survivors K`.
* `survivors_length`: `survivors 19` has `14990` of the `524288` residues.
* `nonconvergent_min`: a non-convergent orbit (`¬ReachesOne n`) has a minimum point `m > 10^6`,
  never undercut later in the orbit, with `m % 2^19 ∈ survivors 19`.

The earlier `OrbitMinimumResidue4096` lists the same tree up to `2^12` (`226` survivors). -/

namespace CollatzConjecture.OrbitMinimumResidueTree


open CollatzConjecture DyadicLiftTowerCore

/-- Level `j` excludes the class `r mod 2^j`. -/
def drops (j r : ℕ) : Bool :=
  decide (shortcutStep^[j] r ≤ r ∧ shortcutStep^[j] (r + 2 ^ j) < shortcutStep^[j] r + 2 ^ j)

/-- Residues mod `2^k` not excluded at any level `≤ k`. -/
def survivors : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => ((survivors k).flatMap fun r => [r, r + 2 ^ k]).filter fun r => !drops (k + 1) r

theorem drop_of_drops {j r t : ℕ} (h : drops j r = true) (ht : 1 ≤ t) :
    shortcutStep^[j] (r + 2 ^ j * t) < r + 2 ^ j * t := by
  simp only [drops, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have e1 := shortcutIterate_add_pow j r 1
  rw [mul_one] at e1
  rw [e1] at h1
  rw [shortcutIterate_add_pow]
  have hs : shortcutSlope j r < 2 ^ j := by omega
  have := Nat.mul_lt_mul_of_pos_right hs (by omega : 0 < t)
  omega

theorem mod_succ (m P : ℕ) (hP : 0 < P) :
    m % (2 * P) = m % P ∨ m % (2 * P) = m % P + P := by
  have h1 : m % (2 * P) % P = m % P := by
    rw [mul_comm]; exact Nat.mod_mul_right_mod m P 2
  have h2 : m % (2 * P) < 2 * P := Nat.mod_lt _ (by omega)
  have h3 := Nat.div_add_mod (m % (2 * P)) P
  have h4 : m % (2 * P) / P < 2 := (Nat.div_lt_iff_lt_mul hP).2 (by linarith)
  rw [h1] at h3
  interval_cases hq : m % (2 * P) / P
  · left; omega
  · right; omega

theorem mem_survivors {m K : ℕ} (hm : 2 ^ K ≤ m)
    (hmin : ∀ j, 1 ≤ j → j ≤ K → m ≤ shortcutStep^[j] m) : ∀ k ≤ K, m % 2 ^ k ∈ survivors k := by
  intro k
  induction k with
  | zero => intro _; simp [survivors, Nat.mod_one]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hP : 0 < 2 ^ k := by positivity
    have hpow : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk
    simp only [survivors, List.mem_filter, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨⟨m % 2 ^ k, hprev, ?_⟩, ?_⟩
    · rw [pow_succ, mul_comm]
      exact mod_succ m _ hP
    · rw [Bool.not_eq_true']
      by_contra hd
      rw [Bool.not_eq_false] at hd
      have hdiv := Nat.mod_add_div m (2 ^ (k + 1))
      have ht : 1 ≤ m / 2 ^ (k + 1) := (Nat.one_le_div_iff (by positivity)).2 (by omega)
      have := drop_of_drops hd ht
      rw [hdiv] at this
      exact absurd (hmin (k + 1) (by omega) hk) (not_le.2 this)

set_option maxRecDepth 100000 in
theorem survivors_length : (survivors 19).length = 14990 := by
  decide +kernel

/-- The minimum point of a non-convergent orbit sits in `survivors 19` mod `2^19`. -/
theorem nonconvergent_min {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    ∃ i, 1000000 < shortcutStep^[i] n ∧
      (∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n)) ∧
      shortcutStep^[i] n % 2 ^ 19 ∈ survivors 19 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] n := by
    obtain ⟨x, ⟨i, rfl⟩, hx⟩ := WellFounded.has_min wellFounded_lt
      (Set.range fun j => shortcutStep^[j] n) ⟨n, 0, rfl⟩
    exact ⟨i, fun j => not_lt.1 (hx _ ⟨j, rfl⟩)⟩
  have hmin : ∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n) := fun j => by
    rw [← Function.iterate_add_apply]; exact hi _
  have hgt := NonConvergentAboveMillion.shortcut_gt hn hbad i
  exact ⟨i, hgt, hmin, mem_survivors (by norm_num; omega) (fun j _ _ => hmin j) 19 le_rfl⟩

end CollatzConjecture.OrbitMinimumResidueTree
