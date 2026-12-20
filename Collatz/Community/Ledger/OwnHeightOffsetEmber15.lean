import Mathlib
import Collatz.Community.Ledger.TwoThetaOffset

/-!
# Own-height offset theorem, restated at `theta = 0`, `kappa = 1`
(delegate lean-c4407b29f149; notes n-7329de4b28, n-9156643764 sec. 2)

The offset theorem of `n-7329de4b28` is
`J_H / W_{H+d_l}(theta) = kappa_H(theta, mu, u) * C_{m,beta,theta} + o(1)`.
For actual sparse-record pairs in the own-height identification
(`n-9156643764` sec. 2): survival is own-height, so `theta = 0` before
forced-letter shifts; for odd strides with ratio `3 ^ m` deadline
monotonicity forces `u ≤ 0`, hence `kappa_H = 1` exactly.  The higher
arm's height advantage (the `+m` ones, the post-merge bonus) is imposed
only after the merge, in the extension count `Eoff`; pre-merge each arm
carries only its own `theta = 0` survival condition.  This file restates
exactly that finite content from the landed definitions
(`OffsetDecomposition.Jset/Fset/Survives`, `OffsetExtension.Eoff/Estd`,
`TwoThetaOffset`), with no new definitions:

* `ownSurvives_of_mem_Jset`: membership in `Jset` is the two arms' own
  `theta = 0` survival conditions, no bonus, no theta.
* `firstMerge_prefix_own_and_bonus`: a surviving first-merge prefix
  satisfies both arms' own survival to `t` (`theta = 0`), and the bonus
  relation `ones a t = m + o'` holds at the merge time `t` itself.
* `j_decomposition_kappa_one`: when `d_h ≤ d_l` (i.e. `u ≤ 0`, the
  `kappa = 1` regime), the `Eoff` extension counts in the landed
  decomposition are exactly the lower-arm counts `Estd`
  (`TwoThetaOffset.twoTheta_Eoff_eq_Estd_of_le`), so the finite
  decomposition reads with no `Eoff` factor at all.

The analytic assembly (`J/W → C` at `kappa = 1`, resp. bounded
phase-dependent `kappa_H`) is landed separately in
`MergingCoefficientAssembly` / `FiniteMergingBridge` with its analytic
inputs (equal-horizon limit, summable domination, vanishing `eps`,
remainder) as explicit hypotheses; nothing analytic is claimed here.
General `theta > 0`, the finite census of record pairs by kappa regime,
`S` cover, `StepOnS`, `Q(B)`, both callbacks and ChartAsk remain open.
-/

namespace CollatzConjecture.OwnHeightOffsetEmber15

open Finset CollatzConjecture.OffsetExtension
  CollatzConjecture.OffsetDecomposition

/-- Own-height (`theta = 0`) form of `Jset` membership: each arm
survives to its own deadline, with no height offset and no bonus. -/
theorem ownSurvives_of_mem_Jset {Ha Hb m a : ℕ} {beta : ℤ}
    (ha : a ∈ Jset Ha Hb m beta) :
    Survives a Ha ∧ Survives (bArm m beta a) Hb := by
  simp only [Jset, Finset.mem_filter, Finset.mem_range] at ha
  exact ⟨ha.2.1, ha.2.2⟩

/-- A surviving first-merge prefix: both arms' own `theta = 0`
survival to the merge time `t`, b-arm ones `o'`, and the post-merge
bonus relation `ones a t = m + o'` at the merge.  No bonus condition
is imposed before `t`. -/
theorem firstMerge_prefix_own_and_bonus {m t o' r : ℕ} {beta : ℤ}
    (hr : r ∈ Fset m beta t o') :
    Survives r t ∧ Survives (bArm m beta r) t ∧
      ones (bArm m beta r) t = o' ∧ ones r t = m + o' := by
  simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr
  obtain ⟨-, hfirst, hones_b, hsurv_r, hsurv_b⟩ := hr
  have hmerge : ones r t = m + ones (bArm m beta r) t := hfirst.1.1
  rw [hones_b] at hmerge
  exact ⟨hsurv_r, hsurv_b, hones_b, hmerge⟩

/-- **Own-height offset decomposition, kappa-one case** (`theta = 0`,
`kappa = 1`): for `d_h ≤ d_l` (deadline offset `u ≤ 0`), the finite
`J` decomposition has lower-arm extension counts `Estd` in place of
`Eoff`; the post-merge bonus condition is implied by lower-arm
survival, so the kappa factor is exactly `1`. -/
theorem j_decomposition_kappa_one (H d_h d_l m : ℕ) (beta : ℤ)
    (hle : d_h ≤ d_l) :
    (Jset (H + d_h) (H + d_l) m beta).card =
      (∑ t ∈ Finset.Iic (H + min d_h d_l),
        ∑ o' ∈ Finset.Iic (H + min d_h d_l),
          (Fset m beta t o').card * Estd (H + d_l - t) t o') +
      (Rset (H + d_h) (H + d_l) m beta).card := by
  rw [CollatzConjecture.TwoThetaOffset.twoTheta_J_decomposition H d_h d_l m beta]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro o' _
  rw [CollatzConjecture.TwoThetaOffset.twoTheta_Eoff_eq_Estd_of_le hle]

#print axioms ownSurvives_of_mem_Jset
#print axioms firstMerge_prefix_own_and_bonus
#print axioms j_decomposition_kappa_one

end CollatzConjecture.OwnHeightOffsetEmber15
