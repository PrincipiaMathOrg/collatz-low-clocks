import Collatz.Community.Ledger.TwoCrestOneBuyer

/-! # Residual source cutoff for an earlier helper (n-634aa2d732)

A buyer source `n_B` and a helper source `n_c < n_B` reach a common state `W` at clocks
`P_B = P_c + d` (the helper arrives `d ≥ 0` steps earlier), with both prefixes safe (every value
at least its own source). Put `H_i = Nat.size n_i` and residual horizons `R_i = H_i − P_i`,
truncated at zero (natural subtraction).

* `residual_cutoff`: `R_c − R_B ≤ d − (H_B − H_c)` (all truncated), for `H_c ≤ H_B`.
* `size_add_le`: `2^j n_c ≤ n_B` gives `H_c + j ≤ H_B`.
* `ge_of_halves`: `2^a y ≤ x` gives `y ≤ T^[a] x` (only `T x ≥ ⌊x/2⌋` is used).
* `helper_survives`: if `2^j n_c ≤ n_B`, `d ≤ 2j` and the buyer survives
  (`drops n_B (Nat.size n_B) n_B = false`), then the helper survives.
* `affine_depth_zero`: for affine sources `n_B = 2^d γ z + a`, `n_c = γ z + c` with `d ≥ 2`, the
  transfer holds for every `z ≥ c`. The dyadic boundary case `d = 1` is not treated here. -/

namespace CollatzConjecture.EarlierHelperCutoff

open Function TwoCrestSourceWindow
open TriplingOneFamilySparseRequests (drops)

/-- The truncated residual cutoff. -/
theorem residual_cutoff {HB Hc PB Pc d : ℕ} (hd : PB = Pc + d) (hH : Hc ≤ HB) :
    (Hc - Pc) - (HB - PB) ≤ d - (HB - Hc) := by
  omega

theorem size_add_le {nB nc j : ℕ} (pos : 0 < nc) (h : 2^j * nc ≤ nB) :
    Nat.size nc + j ≤ Nat.size nB := by
  have s0 : 0 < Nat.size nc := Nat.size_pos.mpr pos
  have a : 2^(Nat.size nc - 1) ≤ nc := Nat.lt_size.mp (by omega)
  have b : 2^(Nat.size nc - 1 + j) ≤ nB := by
    calc 2^(Nat.size nc - 1 + j) = 2^j * 2^(Nat.size nc - 1) := by rw [pow_add]; ring
      _ ≤ 2^j * nc := Nat.mul_le_mul_left _ a
      _ ≤ nB := h
  have := Nat.lt_size.mpr b
  omega

theorem half_step {x z : ℕ} (h : 2 * z ≤ x) : z ≤ shortcutStep x := by
  rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
  · rw [step_double]; omega
  · rw [step_odd (by omega)]; omega

theorem ge_of_halves : ∀ a x y, 2^a * y ≤ x → y ≤ shortcutStep^[a] x
  | 0, x, y, h => by simpa using h
  | a+1, x, y, h => by
    rw [iterate_succ_apply]
    exact ge_of_halves a _ y (half_step (by rw [pow_succ] at h; linarith))

/-- **Helper transfer.** A surviving buyer makes the earlier helper survive when
`2^j n_c ≤ n_B` and `d ≤ 2j`. -/
theorem helper_survives {nB nc W PB Pc d j : ℕ} (pos : 0 < nc)
    (hB : shortcutStep^[PB] nB = W) (hc : shortcutStep^[Pc] nc = W) (hd : PB = Pc + d)
    (safeB : ∀ i ≤ PB, nB ≤ shortcutStep^[i] nB) (safeC : ∀ i ≤ Pc, nc ≤ shortcutStep^[i] nc)
    (ratio : 2^j * nc ≤ nB) (hdj : d ≤ 2 * j)
    (live : drops nB (Nat.size nB) nB = false) :
    drops nc (Nat.size nc) nc = false := by
  have nBpos : 0 < nB := lt_of_lt_of_le pos (le_trans (Nat.le_mul_of_pos_left _
    (by positivity)) ratio)
  have lt : nc ≤ nB := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) ratio
  have hs := size_add_le pos ratio
  have liveB := (drops_false_iff nB _ _).mp live
  -- every buyer value within its horizon is at least `n_B`
  have bigB : ∀ i ≤ Nat.size nB, nB ≤ shortcutStep^[i] nB := by
    intro i hi
    have := liveB i hi
    have := TwoCrestOneBuyer.iter_pos nBpos i
    omega
  rw [drops_false_iff]
  rintro i hi ⟨-, low⟩
  by_cases hiP : i ≤ Pc
  · exact absurd (safeC i hiP) (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, i = e + Pc := ⟨i - Pc, by omega⟩
  rw [iterate_add_apply, hc] at low
  have WB : ∀ g, g + PB ≤ Nat.size nB → nB ≤ shortcutStep^[g] W := by
    intro g hg
    rw [← hB, ← iterate_add_apply]
    exact bigB _ hg
  by_cases he : e + PB ≤ Nat.size nB
  · have := WB e he; omega
  -- the extra steps after the buyer's horizon
  obtain ⟨R, hR⟩ : ∃ R, R = Nat.size nB - PB := ⟨_, rfl⟩
  have ZB : nB ≤ shortcutStep^[R] W := by
    by_cases hP : PB ≤ Nat.size nB
    · exact WB R (by omega)
    · have : R = 0 := by omega
      rw [this, iterate_zero_apply, ← hB]
      exact safeB PB le_rfl
  obtain ⟨e', he'⟩ : ∃ e', e = e' + R := ⟨e - R, by omega⟩
  have cut := residual_cutoff (HB := Nat.size nB) (Hc := Nat.size nc) hd (by omega)
  have e'j : e' ≤ j := by omega
  rw [he', iterate_add_apply] at low
  have key : 2^e' * (2^(j - e') * nc) ≤ shortcutStep^[R] W := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' e'j]
    omega
  have := ge_of_halves e' _ _ key
  have : nc ≤ 2^(j - e') * nc := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- **Affine depth zero, `d ≥ 2`.** For `n_B = 2^d γ z + a` and `n_c = γ z + c`, every
`z ≥ c` satisfies the hypotheses `2^j n_c ≤ n_B`, `d ≤ 2j` with `j = d − 1`. -/
theorem affine_depth_zero {γ a c d z : ℕ} (hγ : 0 < γ) (hd : 2 ≤ d) (hz : c ≤ z) :
    2^(d-1) * (γ * z + c) ≤ 2^d * γ * z + a ∧ d ≤ 2 * (d - 1) := by
  refine ⟨?_, by omega⟩
  have e : 2^d = 2 * 2^(d-1) := by rw [← pow_succ']; congr 1; omega
  have : c ≤ γ * z := le_trans hz (Nat.le_mul_of_pos_left _ hγ)
  have : 2^(d-1) * c ≤ 2^(d-1) * (γ * z) := Nat.mul_le_mul_left _ this
  calc 2^(d-1) * (γ * z + c) = 2^(d-1) * (γ * z) + 2^(d-1) * c := by ring
    _ ≤ 2^(d-1) * (γ * z) + 2^(d-1) * (γ * z) := by omega
    _ = 2^d * γ * z := by rw [e]; ring
    _ ≤ 2^d * γ * z + a := Nat.le_add_right _ _

/-- The affine depth-zero transfer: a surviving buyer gives a surviving helper. -/
theorem affine_helper_survives {γ a c d z W PB Pc : ℕ} (hγ : 0 < γ) (hd2 : 2 ≤ d) (hz : c ≤ z)
    (pos : 0 < γ * z + c)
    (hB : shortcutStep^[PB] (2^d * γ * z + a) = W) (hc : shortcutStep^[Pc] (γ * z + c) = W)
    (hd : PB = Pc + d)
    (safeB : ∀ i ≤ PB, 2^d * γ * z + a ≤ shortcutStep^[i] (2^d * γ * z + a))
    (safeC : ∀ i ≤ Pc, γ * z + c ≤ shortcutStep^[i] (γ * z + c))
    (live : drops (2^d * γ * z + a) (Nat.size (2^d * γ * z + a)) (2^d * γ * z + a) = false) :
    drops (γ * z + c) (Nat.size (γ * z + c)) (γ * z + c) = false := by
  obtain ⟨r1, r2⟩ := affine_depth_zero (a := a) hγ hd2 hz
  exact helper_survives pos hB hc hd safeB safeC r1 r2 live

end CollatzConjecture.EarlierHelperCutoff
