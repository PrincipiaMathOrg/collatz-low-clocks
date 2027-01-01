import Mathlib

/-!
# Two-level cycles: the residue step of the window count (*) (part 29, §3)

In n-87a4d9ef0f, §3, each digit list `c` (with the template gaps `b`) determines the endpoint
`D mod 3^n` through `2^{b(j)} D_{Tj} = 3 D_j + c_j`, and the endpoints of one rank interval with a
fixed residue are counted by span `/ 3^n + 1`.

* `endpoint_residue`: two runs of the recurrence with the same gaps and digits agree mod `3^t`
  after `t` steps.
* `count_le`: a finite set of integers in `[a, a + w]` lying in one residue class mod `m > 0`
  has at most `w / m + 1` elements.
-/

namespace CollatzConjecture.TwoLevelWindow

theorem endpoint_residue {n : ℕ} {b : ℕ → ℕ} {D D' c : ℕ → ℤ}
    (h : ∀ t < n, 2 ^ (b t) * D (t + 1) = 3 * D t + c t)
    (h' : ∀ t < n, 2 ^ (b t) * D' (t + 1) = 3 * D' t + c t) :
    ∀ t ≤ n, (3 : ℤ) ^ t ∣ D t - D' t
  | 0, _ => by simp
  | t + 1, ht => by
    have ih := endpoint_residue h h' t (by omega)
    have e : 2 ^ (b t) * (D (t + 1) - D' (t + 1)) = 3 * (D t - D' t) := by
      rw [mul_sub, h t (by omega), h' t (by omega)]; ring
    have hd : (3 : ℤ) ^ (t + 1) ∣ 2 ^ (b t) * (D (t + 1) - D' (t + 1)) := by
      rw [e, pow_succ, mul_comm ((3 : ℤ) ^ t)]; exact mul_dvd_mul_left 3 ih
    have hc : IsCoprime ((3 : ℤ) ^ (t + 1)) (2 ^ (b t)) := by
      apply IsCoprime.pow; norm_num [Int.isCoprime_iff_gcd_eq_one]
    exact hc.dvd_of_dvd_mul_left hd

theorem count_le {m a w : ℤ} (hm : 0 < m) (hw : 0 ≤ w) (s : Finset ℤ)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ a + w) (hr : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [ZMOD m]) :
    (s.card : ℤ) ≤ w / m + 1 := by
  have hmap : ∀ x ∈ s, (fun x => (x - a) / m) x ∈ Finset.Icc 0 (w / m) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hs x hx
    simp only [Finset.mem_Icc]
    exact ⟨Int.ediv_nonneg (by linarith) hm.le, Int.ediv_le_ediv hm (by linarith)⟩
  have hinj : Set.InjOn (fun x => (x - a) / m) s := by
    intro x hx y hy hxy
    have h1 : m * ((x - a) / m) + (x - a) % m = x - a := by
      have := Int.emod_def (x - a) m; linarith
    have h2 : m * ((y - a) / m) + (y - a) % m = y - a := by
      have := Int.emod_def (y - a) m; linarith
    have hr' : (x - a) % m = (y - a) % m := Int.ModEq.sub_right a (hr x hx y hy)
    simp only at hxy
    rw [hxy, hr'] at h1
    linarith
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Icc] at hc
  have hq : 0 ≤ w / m := Int.ediv_nonneg hw hm.le
  have hc' : (s.card : ℤ) ≤ ((w / m + 1 - 0).toNat : ℤ) := by exact_mod_cast hc
  rwa [Int.toNat_of_nonneg (by linarith), sub_zero] at hc'

end CollatzConjecture.TwoLevelWindow
