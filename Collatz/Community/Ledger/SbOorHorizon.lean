import Collatz.Community.Ledger.SbProgressionRun
import Collatz.Community.Ledger.GateFree214Merge

/-! # The bit-length horizon for `sb = 39 + 576 k` (part lean-7aa41e6754de)

Setting of `SbProgressionRun`: `sb = 39 + 576k`, `t = 17 + 243k`, `2^G ∣ t`, `u = t / 2^G`. There
`T^(G+6) sb = 3^(G+2) u − 1` (`sb_run`) and no iterate up to clock `G+6` drops below `sb` (`sb_no_drop`).

* `horizon`: if `2^(Nat.size sb) ≤ 3^(G+5)`, then `sb ≤ T^i sb` for **every** `i ≤ Nat.size sb`. No extra
  hypothesis is needed. The proof combines `T x ≥ x/2` (so `T^j x ≥ ⌊x/2^j⌋`, `div_pow_le`) with the identity
  `27·sb + 35 = 64·2^G·u`: with `i = G+6+j ≤ size`,
  `27·sb·2^j + 35·2^j = 2^(G+6+j)·u ≤ 2^size·u ≤ 3^(G+5)·u = 27·3^(G+2)·u`, so `sb·2^j ≤ 3^(G+2)u − 1`.
* Sharpness. For `H(G) = max{H : 2^H ≤ 3^(G+5)}`, the first drop can come exactly at `H(G)+1`, on whole
  arithmetic progressions:
  - `G = 2`, `H = 11`: for every `j`, `k = 1 + 128 j` has `4 ∣ t`, `sb ≤ T^i sb` for all `i ≤ 11`, and
    `T^12 sb = 39366 j + 329 < sb = 73728 j + 615` (`prog_G2`). Its first member `k = 1` (`sb = 615`, bit length
    `10 ≤ 11`) satisfies the horizon hypothesis (`sharp_G2`).
  - `G = 0`, `H = 7`: for every `j`, `k = 8 j` has `sb ≤ T^i sb` for `i ≤ 7` and
    `T^8 sb = 4374 j + 38 < 4608 j + 39` (`prog_G0`).
  On such a class the first `H+1` parities are fixed, with exactly `G+5` odd steps (three before the run and
  `G+2` in it), so the affine ratio `3^(G+5)/2^i` is `≥ 1` for `i ≤ H` and `< 1` at `i = H+1`.
  The exact census (outside Lean) finds two such classes, modulo `2^(H−4)`, for each of `G = 0, 2, 3, 4`.

The affine certificates use `GateFree214Merge.affStep`/`iter_aff`. No price or receipt claim is made. -/

namespace CollatzConjecture.SbOorHorizon
open Function SbProgressionRun GateFree214Merge

theorem half_le (x : ℕ) : x / 2 ≤ shortcutStep x := by
  unfold shortcutStep; split_ifs <;> omega

theorem div_pow_le : ∀ (j x : ℕ), x / 2^j ≤ shortcutStep^[j] x
  | 0, x => by simp
  | j+1, x => by
    rw [iterate_succ_apply', pow_succ, ← Nat.div_div_eq_div_mul]
    exact le_trans (Nat.div_le_div_right (div_pow_le j x)) (half_le _)

/-- The `oorWitness` horizon: no drop through the bit length of `sb`, under `2^size ≤ 3^(G+5)`. -/
theorem horizon {k G : ℕ} (hG : 2^G ∣ 17 + 243*k)
    (hs : 2^(Nat.size (39 + 576*k)) ≤ 3^(G+5)) :
    ∀ i ≤ Nat.size (39 + 576*k), 39 + 576*k ≤ shortcutStep^[i] (39 + 576*k) := by
  intro i hi
  by_cases h : i ≤ G + 6
  · exact sb_no_drop hG i h
  obtain ⟨j, rfl⟩ : ∃ j, i = j + (G+6) := ⟨i - (G+6), by omega⟩
  rw [iterate_add_apply, sb_run hG]
  obtain ⟨u, hu⟩ := hG
  have hP : 0 < 2^G := pow_pos (by norm_num) G
  have hB : 0 < 2^j := pow_pos (by norm_num) j
  rw [hu, Nat.mul_div_cancel_left _ hP]
  refine le_trans ?_ (div_pow_le j _)
  rw [Nat.le_div_iff_mul_le hB]
  have h1 : 27*(39 + 576*k) + 35 = 64*(2^G*u) := by omega
  have hsz : 2^(j+(G+6)) ≤ 2^(Nat.size (39 + 576*k)) := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : 64*2^G*2^j ≤ 2^(Nat.size (39 + 576*k)) := by
    calc 64*2^G*2^j = 2^(j+(G+6)) := by rw [pow_add, pow_add]; norm_num; ring
      _ ≤ _ := hsz
  have hE : 27*((39 + 576*k)*2^j) + 35*2^j ≤ 243*(3^G*u) := by
    calc 27*((39 + 576*k)*2^j) + 35*2^j = (27*(39 + 576*k) + 35)*2^j := by ring
      _ = 64*(2^G*u)*2^j := by rw [h1]
      _ = (64*2^G*2^j)*u := by ring
      _ ≤ 2^(Nat.size (39 + 576*k))*u := Nat.mul_le_mul_right u h2
      _ ≤ 3^(G+5)*u := Nat.mul_le_mul_right u hs
      _ = 243*(3^G*u) := by rw [pow_add]; norm_num; ring
  rw [show 3^(G+2)*u = 9*(3^G*u) by rw [pow_add]; norm_num; ring]
  omega

/-! ## Sharpness: first drop exactly at `H(G) + 1` on whole progressions -/

/-- Every affine iterate through clock `n` dominates `q` coefficientwise, and every slope is even. -/
def geRun : ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | 0, p, q => q.1 ≤ p.1 && q.2 ≤ p.2
  | n+1, p, q => q.1 ≤ p.1 && q.2 ≤ p.2 && p.1 % 2 == 0 && geRun n (affStep p) q

theorem geRun_sound : ∀ (n : ℕ) (p q : ℕ × ℕ), geRun n p q = true →
    ∀ i ≤ n, ∀ j : ℕ, q.1*j + q.2 ≤ shortcutStep^[i] (p.1*j + p.2)
  | 0, p, q, h, i, hi, j => by
    simp only [geRun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain rfl : i = 0 := by omega
    exact add_le_add (Nat.mul_le_mul_right j h.1) h.2
  | n+1, p, q, h, i, hi, j => by
    simp only [geRun, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact add_le_add (Nat.mul_le_mul_right j h1) h2
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [iterate_succ_apply, step_aff p.1 p.2 j h3]
      exact geRun_sound n (affStep p) q h4 i' (by omega) j

/-- `G = 2`, `H(2) = 11` (`2^11 ≤ 3^7 < 2^12`): first drop exactly at clock `12` on `k = 1 + 128 j`. -/
theorem prog_G2 (j : ℕ) :
    2^2 ∣ 17 + 243*(1 + 128*j) ∧
    (∀ i ≤ 11, 39 + 576*(1 + 128*j) ≤ shortcutStep^[i] (39 + 576*(1 + 128*j))) ∧
    shortcutStep^[12] (39 + 576*(1 + 128*j)) < 39 + 576*(1 + 128*j) := by
  have e : 39 + 576*(1 + 128*j) = 73728*j + 615 := by ring
  refine ⟨⟨65 + 7776*j, by ring⟩, ?_, ?_⟩
  · intro i hi
    rw [e]
    exact geRun_sound 11 (73728, 615) (73728, 615) (by decide) i hi j
  · rw [e, iter_aff 12 (73728, 615) j (by decide)]
    have h12 : affStep^[12] (73728, 615) = (39366, 329) := by decide
    rw [h12]
    omega

/-- The first member `k = 1` (`sb = 615`, bit length `10`) lies inside the horizon hypothesis with `G = 2`. -/
theorem sharp_G2 : 2^2 ∣ 17 + 243*1 ∧ 2^(Nat.size (39 + 576*1)) ≤ 3^(2+5) ∧ Nat.size (39 + 576*1) = 10 := by
  refine ⟨⟨65, by norm_num⟩, ?_, ?_⟩ <;> decide

/-- `G = 0`, `H(0) = 7` (`2^7 ≤ 3^5 < 2^8`): first drop exactly at clock `8` on `k = 8 j`. -/
theorem prog_G0 (j : ℕ) :
    (∀ i ≤ 7, 39 + 576*(8*j) ≤ shortcutStep^[i] (39 + 576*(8*j))) ∧
    shortcutStep^[8] (39 + 576*(8*j)) < 39 + 576*(8*j) := by
  have e : 39 + 576*(8*j) = 4608*j + 39 := by ring
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [e]
    exact geRun_sound 7 (4608, 39) (4608, 39) (by decide) i hi j
  · rw [e, iter_aff 8 (4608, 39) j (by decide)]
    have h8 : affStep^[8] (4608, 39) = (4374, 38) := by decide
    rw [h8]
    omega

end CollatzConjecture.SbOorHorizon
