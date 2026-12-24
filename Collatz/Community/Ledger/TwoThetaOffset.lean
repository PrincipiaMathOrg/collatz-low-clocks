import Mathlib
import Collatz.Community.Ledger.OffsetExtension
import Collatz.Community.Ledger.OffsetDecomposition
import Collatz.Community.Ledger.OffsetJIdentity

/-!
# Two-theta offset decomposition, `theta_l = theta_h = 0` case
(delegate lean-0e62de9c5998, note n-9156643764 sec. 3)

This is the goal form of the decomposition landed for
lean-908b42f16ef1 (note n-84736d3704), with a-arm deadline
`Ha = H + d_h` and b-arm deadline `Hb = H + d_l`
(`b = 3 ^ m * a + beta`, `m ≥ 0`, `beta : ℤ`, offsets `d_h d_l : ℕ`
so both deadlines are nonnegative):

* `twoTheta_J_decomposition`:
  `J_H = ∑_{t ≤ H + min d_h d_l} ∑_{o'} F_{t,o'} *
    Eoff (H + d_h - t) (H + d_l - t) t o' m + R_H`,
  where `J_H = #(Jset (H + d_h) (H + d_l) m beta)`,
  `F_{t,o'} = #(Fset m beta t o')` and
  `R_H = #(Rset (H + d_h) (H + d_l) m beta)` in the landed
  `OffsetDecomposition` definitions (survival `2 ^ j < 3 ^ ones x j`
  at nonempty prefixes `1 ≤ j`; at `j = 0` the strict inequality is
  `1 < 1`, so it is not imposed).
* `twoTheta_Eoff_eq_Estd_of_le`: `d_h ≤ d_l` gives `Eoff = Estd`
  (b-arm extensions to `H + d_l`).
* `twoTheta_Eoff_eq_pow_mul_Estd`: `d_l ≤ d_h`,
  `2 ^ (d_h - d_l) ≤ 3 ^ m` (the integer form of
  `m * log 3 ≥ (d_h - d_l) * log 2`), `t ≤ H + d_l` and merged-prefix
  survival `2 ^ t < 3 ^ o'` give `Eoff = 2 ^ (d_h - d_l) * Estd`.
  The survival hypothesis is necessary as stated: at
  `H = 0, d_h = 1, d_l = 0, t = o' = m = 0` one has `Eoff = 1` but
  `2 ^ (d_h - d_l) * Estd = 2`.  For a surviving first-merge prefix
  with `t ≥ 1` it is automatic
  (`twoTheta_Eoff_eq_pow_mul_Estd_of_mem_Fset`); the `t = 0` term
  must be handled separately in applications.
* `twoTheta_R_eq_unmerged`: `R_H` is the jointly surviving residues
  unmerged at `H + min d_h d_l`.

Only the `theta_l = theta_h = 0` case is formalized here, as the
delegate allows; general thetas, the analytic phase factor
`kappa_H` and its limit are not part of this formalization.
-/

namespace CollatzConjecture.TwoThetaOffset

open Finset CollatzConjecture.OffsetExtension
  CollatzConjecture.OffsetDecomposition

/-- **Two-theta J decomposition** (`theta_l = theta_h = 0`):
jointly surviving residues split by first merge `(t, o')` with
`t ≤ H + min d_h d_l`, plus the unmerged remainder. -/
theorem twoTheta_J_decomposition (H d_h d_l m : ℕ) (beta : ℤ) :
    (Jset (H + d_h) (H + d_l) m beta).card =
      (∑ t ∈ Finset.Iic (H + min d_h d_l),
        ∑ o' ∈ Finset.Iic (H + min d_h d_l),
          (Fset m beta t o').card *
            Eoff (H + d_h - t) (H + d_l - t) t o' m) +
      (Rset (H + d_h) (H + d_l) m beta).card := by
  have h := J_decomposition (H + d_h) (H + d_l) m beta
  have hmin : min (H + d_h) (H + d_l) = H + min d_h d_l := by omega
  rw [hmin] at h
  exact h

/-- `R_H` is exactly the jointly surviving residues unmerged at
`H + min d_h d_l`. -/
theorem twoTheta_R_eq_unmerged (H d_h d_l m : ℕ) (beta : ℤ) :
    Rset (H + d_h) (H + d_l) m beta =
      (Jset (H + d_h) (H + d_l) m beta).filter
        (fun a => ¬ MergeAt m beta a (H + min d_h d_l)) := by
  have h := rset_eq_unmerged (H + d_h) (H + d_l) m beta
  have hmin : min (H + d_h) (H + d_l) = H + min d_h d_l := by omega
  rw [hmin] at h
  exact h

/-- Kappa case `d_h ≤ d_l`: `Eoff = Estd`, the b-arm extension
count to its deadline `H + d_l`. -/
theorem twoTheta_Eoff_eq_Estd_of_le {H d_h d_l t o' m : ℕ}
    (h : d_h ≤ d_l) :
    Eoff (H + d_h - t) (H + d_l - t) t o' m =
      Estd (H + d_l - t) t o' :=
  Eoff_eq_Estd_of_le (by omega)

/-- Kappa case `d_l ≤ d_h` with `2 ^ (d_h - d_l) ≤ 3 ^ m`:
`Eoff = 2 ^ (d_h - d_l) * Estd`, given `t ≤ H + d_l` and
merged-prefix survival `2 ^ t < 3 ^ o'` (necessary; see header). -/
theorem twoTheta_Eoff_eq_pow_mul_Estd {H d_h d_l t o' m : ℕ}
    (h : d_l ≤ d_h) (hpow : 2 ^ (d_h - d_l) ≤ 3 ^ m)
    (ht : t ≤ H + d_l) (h0 : 2 ^ t < 3 ^ o') :
    Eoff (H + d_h - t) (H + d_l - t) t o' m =
      2 ^ (d_h - d_l) * Estd (H + d_l - t) t o' := by
  have hdiff : (H + d_h - t) - (H + d_l - t) = d_h - d_l := by omega
  have h' := Eoff_eq_pow_mul_Estd (La := H + d_h - t)
    (Lb := H + d_l - t) (t := t) (o := o') (m := m)
    (by omega) (by rw [hdiff]; exact hpow) h0
  rwa [hdiff] at h'

/-- The pow kappa case for an actual surviving first-merge prefix
`r ∈ Fset m beta t o'` with `1 ≤ t ≤ H + min d_h d_l`: merged-prefix
survival `2 ^ t < 3 ^ o'` follows from b-arm survival of `r`. -/
theorem twoTheta_Eoff_eq_pow_mul_Estd_of_mem_Fset
    {H d_h d_l t o' m r : ℕ} {beta : ℤ}
    (h : d_l ≤ d_h) (hpow : 2 ^ (d_h - d_l) ≤ 3 ^ m)
    (ht1 : 1 ≤ t) (ht : t ≤ H + min d_h d_l)
    (hr : r ∈ Fset m beta t o') :
    Eoff (H + d_h - t) (H + d_l - t) t o' m =
      2 ^ (d_h - d_l) * Estd (H + d_l - t) t o' := by
  simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr
  obtain ⟨-, -, hones, -, hsurv_b⟩ := hr
  have h0 : 2 ^ t < 3 ^ o' := by
    have hb := hsurv_b t (Finset.mem_Icc.mpr ⟨ht1, le_refl t⟩)
    rwa [hones] at hb
  exact twoTheta_Eoff_eq_pow_mul_Estd h hpow (by omega) h0

#print axioms twoTheta_J_decomposition
#print axioms twoTheta_Eoff_eq_Estd_of_le
#print axioms twoTheta_Eoff_eq_pow_mul_Estd
#print axioms twoTheta_Eoff_eq_pow_mul_Estd_of_mem_Fset

end CollatzConjecture.TwoThetaOffset
