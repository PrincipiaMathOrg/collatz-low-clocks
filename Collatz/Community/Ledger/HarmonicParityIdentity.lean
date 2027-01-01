import Mathlib

/-!
Harmonic parity identity (lean-cc2e83317925, source n-d576d3d013).
Abstract finite-sum identities with explicit hypotheses.  Nothing here
asserts the census values of P, delta, weights or D_k; those are inputs.
-/

namespace HarmonicParityIdentity

/-- (i) Pointwise branch identity: for `P + Q = 1` and a bit `b`,
`pr * (b - P) = P * Q * (2b - 1)` where `pr = P` if `b = 1`, else `Q`. -/
theorem pr_mul_sub (P Q : ℝ) (hPQ : P + Q = 1) (b : ℕ) (hb : b ≤ 1) :
    (if b = 1 then P else Q) * ((b : ℝ) - P) = P * Q * (2 * (b : ℝ) - 1) := by
  interval_cases b
  · simp
    ring
  · simp
    have hQ : Q = 1 - P := by linarith
    rw [hQ]
    ring

/-- (i) Parity sign: if `b = a xor epar` for bits `a, epar`, then
`2b - 1 = (2a - 1) * (-1) ^ epar` over the reals. -/
theorem two_mul_xor_sub_one (a epar : ℕ) (ha : a ≤ 1) (he : epar ≤ 1) :
    2 * ((a ^^^ epar : ℕ) : ℝ) - 1 = (2 * (a : ℝ) - 1) * (-1 : ℝ) ^ epar := by
  interval_cases a <;> interval_cases epar <;> norm_num

/-- Combined pointwise identity with `b = a xor epar`. -/
theorem pr_mul_sub_xor (P Q : ℝ) (hPQ : P + Q = 1)
    (a epar : ℕ) (ha : a ≤ 1) (he : epar ≤ 1) :
    (if a ^^^ epar = 1 then P else Q) * (((a ^^^ epar : ℕ) : ℝ) - P)
      = P * Q * ((2 * (a : ℝ) - 1) * (-1 : ℝ) ^ epar) := by
  have hb : a ^^^ epar ≤ 1 := by
    interval_cases a <;> interval_cases epar <;> norm_num
  rw [pr_mul_sub P Q hPQ (a ^^^ epar) hb, two_mul_xor_sub_one a epar ha he]

/-- (ii) Branch-sum identity over an arbitrary finite set of `(k, a)` groups.

States `s : ι` carry a layer `k s`, a next-layer index `kp s ≥ 1`, a parity
bit `epar s ≤ 1` and a real weight `wt s`.  With
`h kp = 1 / (kp + delta + P / 2)` and
`D k = ∑ s in layer k, wt s * (-1) ^ epar s * h (kp s)`,
the branch sum over groups `(k, a)` (with `a ≤ 1`) of
`wt s * pr * (b - P) * h (kp s)`, `b = a xor epar s`, equals
`P * Q * ∑ (k, a) in groups, (2a - 1) * D k`.

Instantiations (n-d576d3d013): bad `kn = 0`: groups `{(0,1), (1,0)}`;
bad `kn = 1`: `{(1,1), (2,0)}`; good `kn = 0`: `{(0,0)}`;
good `kn = 1`: `{(0,1), (1,0)}`. -/
theorem branch_sum_eq (ι : Type*) [Fintype ι]
    (P Q delta : ℝ) (hPQ : P + Q = 1)
    (k kp epar : ι → ℕ) (wt : ι → ℝ)
    (hepar : ∀ s, epar s ≤ 1)
    (groups : Finset (ℕ × ℕ)) (hgroups : ∀ g ∈ groups, g.2 ≤ 1) :
    ∑ g ∈ groups, ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
        wt s * ((if g.2 ^^^ epar s = 1 then P else Q)
          * (((g.2 ^^^ epar s : ℕ) : ℝ) - P)
          * (1 / ((kp s : ℝ) + delta + P / 2)))
      = P * Q * ∑ g ∈ groups, (2 * (g.2 : ℝ) - 1) *
          ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
            wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  have key : P * Q * ((2 * (g.2 : ℝ) - 1) *
        ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
          wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2)))
      = ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
          P * Q * ((2 * (g.2 : ℝ) - 1) *
            (wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2)))) := by
    calc P * Q * ((2 * (g.2 : ℝ) - 1) *
            ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
              wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2)))
        = (P * Q * (2 * (g.2 : ℝ) - 1)) *
            ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
              wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2)) := by ring
      _ = ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
            (P * Q * (2 * (g.2 : ℝ) - 1)) *
              (wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2))) := by
          rw [Finset.mul_sum]
      _ = ∑ s ∈ Finset.univ.filter (fun s => k s = g.1),
            P * Q * ((2 * (g.2 : ℝ) - 1) *
              (wt s * (-1 : ℝ) ^ epar s * (1 / ((kp s : ℝ) + delta + P / 2)))) := by
          apply Finset.sum_congr rfl
          intro s _
          ring
  rw [key]
  apply Finset.sum_congr rfl
  intro s _
  rw [pr_mul_sub_xor P Q hPQ g.2 (epar s) (hgroups g hg) (hepar s)]
  ring

/-- (iii) `g2 = 3 + kp - k + b - a ≥ 1` on every listed group, for
`kp ≥ 0` and `b ≥ 0` (integers), with the exact minima of n-d576d3d013:
bad `kn = 0` groups `(0,1), (1,0)` give `g2 ≥ 2`;
bad `kn = 1` groups `(1,1), (2,0)` give `g2 ≥ 1`;
good `kn = 0` group `(0,0)` gives `g2 ≥ 3`;
good `kn = 1` groups `(0,1), (1,0)` give `g2 ≥ 2`.
Hence the `(g2, e2) = (0, 0)` exclusion never applies to `kn = 0, 1`
arrivals in either family. -/
theorem g2_ge_bad_kn0 (kp b : ℤ) (hkp : 0 ≤ kp) (hb : 0 ≤ b)
    (k a : ℤ) (h : (k = 0 ∧ a = 1) ∨ (k = 1 ∧ a = 0)) :
    2 ≤ 3 + kp - k + b - a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem g2_ge_bad_kn1 (kp b : ℤ) (hkp : 0 ≤ kp) (hb : 0 ≤ b)
    (k a : ℤ) (h : (k = 1 ∧ a = 1) ∨ (k = 2 ∧ a = 0)) :
    1 ≤ 3 + kp - k + b - a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem g2_ge_good_kn0 (kp b : ℤ) (hkp : 0 ≤ kp) (hb : 0 ≤ b) :
    3 ≤ 3 + kp - 0 + b - 0 := by linarith

theorem g2_ge_good_kn1 (kp b : ℤ) (hkp : 0 ≤ kp) (hb : 0 ≤ b)
    (k a : ℤ) (h : (k = 0 ∧ a = 1) ∨ (k = 1 ∧ a = 0)) :
    2 ≤ 3 + kp - k + b - a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

end HarmonicParityIdentity
