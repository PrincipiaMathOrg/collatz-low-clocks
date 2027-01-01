import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.OddMergerObstruction

/-! Endpoint lock for uniform affine helper classes on the M331 owner line (n-ef2736e550, §1).

General core: a uniform meeting `T^i f = T^j g` of affine families, with `i` inside the
affine range of `f`, forces `j` into the affine range of `g`. An odd-slope family is never
affine after a further shortcut step. The two slopes then lock. On `P(s) = 23186861362 +
2^24 3^7 s` restricted to `s = r + 2^d u` with `i ≤ 24 + d`, both arms give
`β 2^i 3^oc = 2^(24+j) 3^(7+oP)`. Hence `Δ = j - i` and `δ = oP - oc` are shared,
`β = 2^(24+Δ) 3^(7+δ)`, and the meeting persists to the maximal clocks. -/

namespace CollatzConjecture.M331EndpointLock
open Function

theorem affine_iter (a m k u : ℕ) :
    shortcutStep^[k] (a + 2 ^ k * m * u) = shortcutStep^[k] a + shortcutSlope k a * m * u := by
  rw [mul_assoc, shortcutIterate_add_pow, mul_assoc]

lemma slope_odd (k a : ℕ) : Odd (shortcutSlope k a) := by
  rw [shortcutSlope_eq_three_pow]; exact Odd.pow (by decide)

/-- An odd-slope affine family is not affine after `k ≥ 1` further shortcut steps. -/
theorem not_affine (a b k C S : ℕ) (hb : Odd b) (hk : 1 ≤ k) :
    ¬ ∀ u, shortcutStep^[k] (a + b * u) = C + S * u := by
  intro h
  have h0 := h 0
  have h1 := h (2 ^ k)
  simp only [mul_zero, add_zero] at h0
  rw [show a + b * 2 ^ k = a + 2 ^ k * b by ring, shortcutIterate_add_pow, h0] at h1
  have e := Nat.add_left_cancel h1
  have hodd : Odd (shortcutSlope k a * b) := (slope_odd k a).mul hb
  rw [e] at hodd
  exact Nat.not_even_iff_odd.mpr hodd ((Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_left S)

/-- Uniform meeting locks the slopes. -/
theorem lock (a m i a' b' j : ℕ) (hb' : 0 < b')
    (h : ∀ u, shortcutStep^[i] (a + 2 ^ i * m * u) = shortcutStep^[j] (a' + b' * u)) :
    ∃ m', b' = 2 ^ j * m' ∧ shortcutSlope i a * m = shortcutSlope j a' * m' := by
  obtain ⟨e, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb'.ne'
  rcases Nat.lt_or_ge e j with hj | hj
  · exfalso
    apply not_affine (shortcutStep^[e] a') (shortcutSlope e a' * q) (j - e)
      (shortcutStep^[i] a) (shortcutSlope i a * m) ((slope_odd e a').mul hq) (by omega)
    intro u
    rw [← affine_iter, ← iterate_add_apply, Nat.sub_add_cancel hj.le, ← h u, affine_iter]
  · refine ⟨2 ^ (e - j) * q, by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj], ?_⟩
    have h1 := h 1
    have h0 := h 0
    rw [show a' + 2 ^ e * q * 1 = a' + 2 ^ j * (2 ^ (e - j) * q) * 1 by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj], affine_iter, affine_iter] at h1
    simp only [mul_zero, add_zero] at h0
    rw [h0] at h1
    simpa using Nat.add_left_cancel h1

/-- Meeting persists: `(i, j)` meeting implies `(i + k, j + k)` meeting. -/
theorem persist {f g : ℕ → ℕ} {i j : ℕ}
    (h : ∀ u, shortcutStep^[i] (f u) = shortcutStep^[j] (g u)) (k u : ℕ) :
    shortcutStep^[i + k] (f u) = shortcutStep^[j + k] (g u) := by
  rw [add_comm i, add_comm j, iterate_add_apply, iterate_add_apply, h]

lemma combine {β c d i j A B e m' : ℕ} (hi : i ≤ 24 + d) (h1 : β * 2 ^ d * c = 2 ^ j * m')
    (h2 : 3 ^ A * (2 ^ (24 + d - i) * 3 ^ e) = 3 ^ B * m') :
    β * c * 2 ^ i * 3 ^ B = 2 ^ (24 + j) * 3 ^ (e + A) := by
  have key : 2 ^ i * 2 ^ (24 + d - i) = 2 ^ d * 2 ^ 24 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) d)
  calc β * c * 2 ^ i * 3 ^ B * 2 ^ d = (β * 2 ^ d * c) * 2 ^ i * 3 ^ B := by ring
    _ = 2 ^ j * 2 ^ i * (3 ^ B * m') := by rw [h1]; ring
    _ = 2 ^ j * (2 ^ i * 2 ^ (24 + d - i)) * 3 ^ A * 3 ^ e := by rw [← h2]; ring
    _ = 2 ^ (24 + j) * 3 ^ (e + A) * 2 ^ d := by rw [key]; ring

/-- The M331 owner line. -/
def P (s : ℕ) : ℕ := 23186861362 + 36691771392 * s

lemma P_split (r d i u : ℕ) (hi : i ≤ 24 + d) :
    P (r + 2 ^ d * u) = P r + 2 ^ i * (2 ^ (24 + d - i) * 3 ^ 7) * u := by
  have : (2 : ℕ) ^ i * 2 ^ (24 + d - i) = 2 ^ 24 * 2 ^ d := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  unfold P
  calc 23186861362 + 36691771392 * (r + 2 ^ d * u)
      = 23186861362 + 36691771392 * r + 2 ^ 24 * 2 ^ d * 3 ^ 7 * u := by ring
    _ = _ := by rw [← this]; ring

lemma step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  show 0 < (if Even x then x / 2 else (3 * x + 1) / 2)
  split
  · rename_i he; obtain ⟨k, hk⟩ := he; omega
  · omega

lemma iter_pos (k : ℕ) {x : ℕ} (hx : 0 < x) : 0 < shortcutStep^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [iterate_succ_apply']; exact step_pos ih

/-- Lower arm: `T^i P(s) = T^j c(s)` on `s = r + 2^d u` with `i ≤ 24 + d`. -/
theorem lower (r d i j α β : ℕ) (hi : i ≤ 24 + d) (hβ : 0 < β)
    (h : ∀ u, shortcutStep^[i] (P (r + 2 ^ d * u)) = shortcutStep^[j] (α + β * (r + 2 ^ d * u))) :
    0 < α + β * r ∧ 2 ^ j ∣ β * 2 ^ d ∧ β * 2 ^ i * 3 ^ shortcutOddCount j (α + β * r) =
      2 ^ (24 + j) * 3 ^ (7 + shortcutOddCount i (P r)) := by
  have hpos : 0 < α + β * r := by
    rcases Nat.eq_zero_or_pos (α + β * r) with h0 | h0
    · have := h 0
      simp only [mul_zero, add_zero, h0, iterate_fixed (show shortcutStep 0 = 0 by decide)] at this
      exact absurd this (iter_pos i (by unfold P; omega)).ne'
    · exact h0
  obtain ⟨m', hb, hs⟩ := lock (P r) (2 ^ (24 + d - i) * 3 ^ 7) i (α + β * r) (β * 2 ^ d) j
    (by positivity) (fun u => by rw [← P_split r d i u hi, h u]; congr 1; ring)
  refine ⟨hpos, ⟨m', hb⟩, ?_⟩
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at hs
  simpa using combine (c := 1) hi (by simpa using hb) hs

end CollatzConjecture.M331EndpointLock
