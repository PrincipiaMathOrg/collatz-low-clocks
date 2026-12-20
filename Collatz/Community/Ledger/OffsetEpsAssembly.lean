import Mathlib
import Collatz.Community.Ledger.OffsetJAssembly

/-!
# General eps-form concrete offset assembly
(lean-d lane; notes `n-42ecd3a96d`, `n-7329de4b28`)

`OffsetJAssembly` discharges the two landed `OffsetExtension`
regimes, where `Eoff = kappa * Estd` exactly (`eps = 0`,
`kappa = 1` resp. `kappa = 2 ^ (Ha H - Hb H)`).  Outside those
regimes the merging-coefficient assembly is stated with an error
term: `Eoff H p = (kappa H + eps H p) * Estd H p`, with `eps`
bounded and `eps H p → 0` for each fixed first-merge state `p`
(the extension-ratio error of `n-7329de4b28`).  This file is the
concrete instantiation of that general form:

* `epsTerm kappa Ha Hb m H p = EoffTerm / EstdTerm - kappa H`
  (and `0` when `EstdTerm = 0`), with the identity
  `EoffTerm = (kappa H + epsTerm ...) * EstdTerm` whenever
  `EstdTerm ≠ 0` or `EoffTerm = 0` — the exact side condition a
  ratio estimate must discharge; no claim that it holds in general
  is made here;
* `offset_ratio_assembly_eps`: under the pointwise offset form on
  the filtered state set `sset`, `Jset / W - kappa H * C → 0`
  (phase form, `kappa` bounded but not assumed convergent);
* `offset_ratio_limit_eps_of_kappa_tendsto`: if additionally
  `kappa H → c`, then `Jset / W → c * C`;
* `offset_ratio_assembly_epsTerm`: the same phase conclusion with
  `eps` supplied as the concrete ratio `epsTerm`, so a consumer
  only supplies ratio bound/vanishing estimates plus the side
  condition above.

Every analytic input (equal-horizon limit `C`, summable
domination, `eps` bound/vanishing, `kappa` boundedness,
`Rset / W → 0`) remains an explicit hypothesis in the concrete
`Fterm`/`EstdTerm`/`W` terms, as in `OffsetJAssembly`.  The
explicit `0 < m` is inherited from `OffsetJAssembly` (the
`(t, o') = (0, 0)`, `m = 0` exception).  No `S` cover/`StepOnS`/
`Q(B)`/callbacks/ChartAsk claim, and no claim that the ratio
error actually vanishes for the concrete counts.
-/

namespace OffsetEpsAssembly

open Filter Topology
open OffsetJAssembly
open CollatzConjecture.OffsetDecomposition

/-- Concrete extension-ratio error: `Eoff / Estd - kappa`,
defined as `0` where `Estd = 0`. -/
noncomputable def epsTerm (kappa : ℕ → ℝ) (Ha Hb : ℕ → ℕ) (m : ℕ)
    (H : ℕ) (p : ℕ × ℕ) : ℝ :=
  if EstdTerm Hb H p = 0 then 0
  else EoffTerm Ha Hb m H p / EstdTerm Hb H p - kappa H

/-- The offset form for `epsTerm`, under the exact side
condition `EstdTerm ≠ 0 ∨ EoffTerm = 0`. -/
theorem EoffTerm_eq_epsTerm (kappa : ℕ → ℝ) (Ha Hb : ℕ → ℕ)
    (m : ℕ) (H : ℕ) (p : ℕ × ℕ)
    (hside : EstdTerm Hb H p ≠ 0 ∨ EoffTerm Ha Hb m H p = 0) :
    EoffTerm Ha Hb m H p
      = (kappa H + epsTerm kappa Ha Hb m H p) * EstdTerm Hb H p := by
  rcases hside with hne | hzero
  · simp [epsTerm, hne]
  · by_cases hEstd : EstdTerm Hb H p = 0
    · simp [epsTerm, hEstd, hzero]
    · simp [epsTerm, hEstd, hzero]

/-- General eps-form phase assembly for the concrete counts:
`Jset / W - kappa H * C → 0`, `kappa` bounded, not assumed
convergent. -/
theorem offset_ratio_assembly_eps (Ha Hb : ℕ → ℕ) (m : ℕ)
    (beta : ℤ) (W kappa : ℕ → ℝ) (eps : ℕ → ℕ × ℕ → ℝ)
    (C M K : ℝ) (g : ℕ × ℕ → ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hm : 0 < m)
    (hEoff : ∀ H, ∀ p ∈ sset Ha Hb H,
      EoffTerm Ha Hb m H p = (kappa H + eps H p) * EstdTerm Hb H p)
    (ha_sum : Tendsto
      (fun H => ∑' p, Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H p,
      |Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H| ≤ g p)
    (hg : Summable g)
    (heps_bound : ∀ H p, |eps H p| ≤ M)
    (heps_lim : ∀ p, Tendsto (fun H => eps H p) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto
      (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 0)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H
        - kappa H * C)
      atTop (𝓝 0) :=
  FiniteMergingBridge.finite_ratio_assembly
    (sset Ha Hb) (Fterm Ha Hb m beta) (EstdTerm Hb)
    (EoffTerm Ha Hb m) eps kappa
    (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ)) W
    C g M K hM hK
    (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ))
    (fun H => J_eq_sum_sset Ha Hb m beta H hm)
    hEoff
    (fun H p hp => Fterm_mul_EstdTerm_eq_zero_of_notMem Ha Hb m beta H hm hp)
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr

/-- Phase-synchronised eps form: `kappa H → c` upgrades the
phase assembly to `Jset / W → c * C`. -/
theorem offset_ratio_limit_eps_of_kappa_tendsto (Ha Hb : ℕ → ℕ)
    (m : ℕ) (beta : ℤ) (W kappa : ℕ → ℝ)
    (eps : ℕ → ℕ × ℕ → ℝ) (C c M K : ℝ) (g : ℕ × ℕ → ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hm : 0 < m)
    (hEoff : ∀ H, ∀ p ∈ sset Ha Hb H,
      EoffTerm Ha Hb m H p = (kappa H + eps H p) * EstdTerm Hb H p)
    (ha_sum : Tendsto
      (fun H => ∑' p, Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H p,
      |Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H| ≤ g p)
    (hg : Summable g)
    (heps_bound : ∀ H p, |eps H p| ≤ M)
    (heps_lim : ∀ p, Tendsto (fun H => eps H p) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto
      (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 0))
    (hkappa_lim : Tendsto kappa atTop (𝓝 c)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 (c * C)) :=
  FiniteMergingBridge.finite_ratio_limit_of_kappa_tendsto
    (sset Ha Hb) (Fterm Ha Hb m beta) (EstdTerm Hb)
    (EoffTerm Ha Hb m) eps kappa
    (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ)) W
    C c g M K hM hK
    (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ))
    (fun H => J_eq_sum_sset Ha Hb m beta H hm)
    hEoff
    (fun H p hp => Fterm_mul_EstdTerm_eq_zero_of_notMem Ha Hb m beta H hm hp)
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr hkappa_lim

/-- Ratio-supplied phase assembly: `eps` is the concrete
`epsTerm`; the consumer supplies the side condition on `sset`
plus ratio bound/vanishing estimates. -/
theorem offset_ratio_assembly_epsTerm (Ha Hb : ℕ → ℕ) (m : ℕ)
    (beta : ℤ) (W kappa : ℕ → ℝ) (C M K : ℝ) (g : ℕ × ℕ → ℝ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hm : 0 < m)
    (hside : ∀ H, ∀ p ∈ sset Ha Hb H,
      EstdTerm Hb H p ≠ 0 ∨ EoffTerm Ha Hb m H p = 0)
    (ha_sum : Tendsto
      (fun H => ∑' p, Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H p,
      |Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H| ≤ g p)
    (hg : Summable g)
    (heps_bound : ∀ H p, |epsTerm kappa Ha Hb m H p| ≤ M)
    (heps_lim : ∀ p,
      Tendsto (fun H => epsTerm kappa Ha Hb m H p) atTop (𝓝 0))
    (hkappa : ∀ H, |kappa H| ≤ K)
    (hr : Tendsto
      (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 0)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H
        - kappa H * C)
      atTop (𝓝 0) :=
  offset_ratio_assembly_eps Ha Hb m beta W kappa
    (epsTerm kappa Ha Hb m) C M K g hM hK hm
    (fun H p hp => EoffTerm_eq_epsTerm kappa Ha Hb m H p (hside H p hp))
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr

end OffsetEpsAssembly
