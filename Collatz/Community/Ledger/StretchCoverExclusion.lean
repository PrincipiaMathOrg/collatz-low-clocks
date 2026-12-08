import Mathlib
import Collatz.Community.Ledger.ContractingStretchSites

/-!
# Covers by strong repeated stretches leave no small site

Opus 5.5 via Claude Code, for the Cycle arithmetic route (task lean-d6a578135323).
Assembly of @kolpakovalexander's 'any number of stretches' exclusion (critique n-9afe9c27e8)
from `expanding_stretch_sites` / `contracting_stretch_sites`, in integer form.

`StrongStretch B r m H G`: the stretch's site bound beats `H · 2^G`
(expanding: `4^B 3^r H 2^G < (2^B)^m 4^r`; contracting: `2^B 3^r H 2^G < 2^r (3^r)^m`).
In logarithms this is `S > log₂ H + G` with `S = (m−2)B + (2−γ)r` resp. `(m−1)γr − B + r`.

* `stretch_sites_gt`: every site of a strong stretch has `z + 1 > H · 2^G`.
* `gap_sites_gt`: every site at most `G` steps after its exit has `z + 1 > H`
  (`prefix_loss`; a gap loses at most one bit per step).
* `no_small_site_of_strong_cover`: if every orbit index `n < A` of `a` lies in a strong
  stretch or in the `G` steps after one, no site `T^n a` (`n < A`) has `T^n a + 1 ≤ H`.

For a cycle, take `H` from the cycle-minimum bound (`x_min + 1 < 256 A^15` under the
two-logarithm bound) to exclude the cycle. The gap loss here is `2^G` (one bit per gap step);
the hand proof's sharper `2^((1−α)G)` is not needed for the form change (all stretch counts).
Eliminates a family toward `cycleRoot_eq_one_of_integral_long_word`; closes no link.
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate

/-- The stretch's site bound beats `H · 2^G`. -/
def StrongStretch (B r m H G : ℕ) : Prop :=
  (2 ^ B < 3 ^ r ∧ 2 ^ B * 2 ^ B * 3 ^ r * (H * 2 ^ G) < (2 ^ B) ^ m * 2 ^ r * 2 ^ r) ∨
  (3 ^ r < 2 ^ B ∧ 2 ^ B * 3 ^ r * (H * 2 ^ G) < 2 ^ r * (3 ^ r) ^ m)

theorem stretch_sites_gt {x B r m C H G : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m)
    (hne : ((2 : ℤ) ^ B - 3 ^ r) * (x : ℤ) - C ≠ 0) (hH : 1 ≤ H)
    (hs : StrongStretch B r m H G) :
    ∀ n ≤ m * B, H * 2 ^ G < shortcutStep^[n] x + 1 := by
  intro n hn
  have hHG : 0 < H * 2 ^ G := Nat.mul_pos (by omega) (Nat.two_pow_pos G)
  rcases hs with ⟨hexp, hstr⟩ | ⟨hcon, hstr⟩
  · have hsite := expanding_stretch_sites h hm hexp hne n hn
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hstr hsite)
  · have hbig : 2 ^ B * 3 ^ r ≤ 2 ^ r * (3 ^ r) ^ m := by
      have : 2 ^ B * 3 ^ r ≤ 2 ^ B * 3 ^ r * (H * 2 ^ G) := Nat.le_mul_of_pos_right _ hHG
      exact le_trans this hstr.le
    have hsite := contracting_stretch_sites h hm hcon hbig hne n hn
    exact Nat.lt_of_mul_lt_mul_left (lt_trans hstr hsite)

theorem gap_sites_gt {x B r m C H G : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m)
    (hne : ((2 : ℤ) ^ B - 3 ^ r) * (x : ℤ) - C ≠ 0) (hH : 1 ≤ H)
    (hs : StrongStretch B r m H G) (j : ℕ) (hj : j ≤ G) :
    H < shortcutStep^[j] (shortcutStep^[m * B] x) + 1 := by
  have hexit := stretch_sites_gt h hm hne hH hs (m * B) le_rfl
  have hpl := prefix_loss j (shortcutStep^[m * B] x)
  have hpow : 2 ^ (j - oddCount j (shortcutStep^[m * B] x)) ≤ 2 ^ G :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : shortcutStep^[m * B] x + 1 ≤ 2 ^ G * (shortcutStep^[j] (shortcutStep^[m * B] x) + 1) :=
    le_trans hpl (Nat.mul_le_mul_right _ hpow)
  have h3 : 2 ^ G * H < 2 ^ G * (shortcutStep^[j] (shortcutStep^[m * B] x) + 1) := by
    rw [Nat.mul_comm (2 ^ G) H]; omega
  exact Nat.lt_of_mul_lt_mul_left h3

theorem no_small_site_of_strong_cover (a A H G : ℕ) (hH : 1 ≤ H)
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      ((2 : ℤ) ^ B - 3 ^ r) * ((shortcutStep^[p] a : ℕ) : ℤ) - C ≠ 0 ∧
      StrongStretch B r m H G ∧ p ≤ n ∧ n ≤ p + m * B + G) :
    ∀ n < A, H < shortcutStep^[n] a + 1 := by
  intro n hn
  obtain ⟨p, B, r, m, C, hst, hm, hne, hs, hpn, hnp⟩ := hcover n hn
  rcases Nat.lt_or_ge (p + m * B) n with hgap | hin
  · have hj : n - p - m * B ≤ G := by omega
    have := gap_sites_gt hst hm hne hH hs (n - p - m * B) hj
    rw [← iterate_add_apply, ← iterate_add_apply,
      show n - p - m * B + m * B + p = n by omega] at this
    exact this
  · have h1 := stretch_sites_gt hst hm hne hH hs (n - p) (by omega)
    rw [← iterate_add_apply, show n - p + p = n by omega] at h1
    have h2 : H ≤ H * 2 ^ G := Nat.le_mul_of_pos_right _ (by positivity)
    omega

/-- The cycle form: a positive cycle through `a` of length `A` whose minimum site satisfies
`x_min + 1 ≤ H` cannot be covered by strong stretches with gaps of length at most `G`. -/
theorem no_cycle_of_strong_cover (a A H G : ℕ) (hH : 1 ≤ H)
    (hmin : ∃ n < A, shortcutStep^[n] a + 1 ≤ H)
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      ((2 : ℤ) ^ B - 3 ^ r) * ((shortcutStep^[p] a : ℕ) : ℤ) - C ≠ 0 ∧
      StrongStretch B r m H G ∧ p ≤ n ∧ n ≤ p + m * B + G) : False := by
  obtain ⟨n, hn, hle⟩ := hmin
  have := no_small_site_of_strong_cover a A H G hH hcover n hn
  omega

#print axioms stretch_sites_gt
#print axioms gap_sites_gt
#print axioms no_small_site_of_strong_cover
#print axioms no_cycle_of_strong_cover

end CollatzConjecture.RepeatedStretchSites
