import Mathlib
import Collatz.Community.Ledger.OffsetJIdentity
import Collatz.Community.Ledger.FiniteMergingBridge

/-!
# Instantiation bridge: concrete offset J decomposition into the
# merging coefficient assembly
(lean-d lane; notes `n-42ecd3a96d`, `n-7329de4b28`)

`FiniteMergingBridge` connects an abstract finite decomposition to
the ratio assembly, but with abstract `F`, `Eoff`, `Estd`, `J`, `R`.
This file instantiates it with the landed concrete objects:

* `J H = (Jset (Ha H) (Hb H) m beta).card`,
  `R H = (Rset (Ha H) (Hb H) m beta).card`
  (`OffsetDecomposition`, via `OffsetJIdentity.J_decomposition`);
* first-merge states `p = (t, o')` in the filtered finite set
  `s H = (Iic n0 ×ˢ Iic n0).filter (fun p => 2 ^ p.1 < 3 ^ p.2)`,
  `n0 = min (Ha H) (Hb H)`;
* `F H p = (Fset m beta p.1 p.2).card` on `t, o' ≤ n0`, else `0`;
  `Eoff H p = Eoff (Ha H - p.1) (Hb H - p.1) p.1 p.2 m`,
  `Estd H p = Estd (Hb H - p.1) p.1 p.2` (`OffsetExtension`),
  all cast to `ℝ`.

The filter condition `2 ^ t < 3 ^ o'` is exactly the hypothesis
`h0` of the landed `Eoff_eq_pow_mul_Estd`; off the filter the
`Fset` card vanishes (`Fset_card_eq_zero_of_not_pow_lt`: a surviving
first-merge prefix with `o'` b-arm ones forces `2 ^ t < 3 ^ o'`),
so filtering does not change `J_decomposition` and the support
hypothesis of `FiniteMergingBridge` holds.  This needs `0 < m`
(explicit hypothesis throughout): at `(t, o') = (0, 0)`, `m = 0`
the unfiltered term can be nonzero while `2 ^ 0 < 3 ^ 0` fails.

Regimes discharged from landed `OffsetExtension`:
`offset_ratio_limit_regime_one` (`Ha H ≤ Hb H` for all `H`, so
`Eoff = Estd`, `kappa = 1`: `J H / W H → C`) and
`offset_ratio_assembly_regime_two` (`Hb H ≤ Ha H` and
`2 ^ (Ha H - Hb H) ≤ 3 ^ m`, so `Eoff = 2 ^ (Ha H - Hb H) * Estd`:
`J H / W H - 2 ^ (Ha H - Hb H) * C → 0`, the phase form), with the
constant-difference corollary `J H / W H → 2 ^ k * C`.

Every analytic input (equal-horizon limit `C`, summable domination,
`R H / W H → 0`, kappa boundedness in regime two) remains an
explicit hypothesis in the concrete `F`/`Estd`/`W` terms.  No
`S` cover/`StepOnS`/`Q(B)`/callbacks/ChartAsk claim.
-/

namespace OffsetJAssembly

open Filter Topology Finset
open CollatzConjecture.OffsetDecomposition
open CollatzConjecture.OffsetExtension

/-- A surviving first-merge prefix forces `2 ^ t < 3 ^ o'`; hence
`Fset` is empty when that fails. -/
theorem Fset_card_eq_zero_of_not_pow_lt {m : ℕ} {beta : ℤ} {t o' : ℕ}
    (hm : 0 < m) (h : ¬ 2 ^ t < 3 ^ o') :
    (Fset m beta t o').card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  simp only [Fset, Finset.mem_filter, Finset.mem_range] at hr
  obtain ⟨-, hfirst, hones, -, hsurv⟩ := hr
  apply h
  rcases Nat.eq_zero_or_pos t with ht | ht
  · -- `t = 0`: ones are `0`, so `o' = 0` and MergeAt forces `m = 0`,
    -- contradicting `hm`.  (Without `0 < m` this is false at
    -- `(t, o') = (0, 0)`, `m = 0`.)
    subst ht
    have hmerge := hfirst.1.1
    simp [ones_zero] at hmerge hones
    omega
  · have := hsurv t (Finset.mem_Icc.mpr ⟨ht, le_refl t⟩)
    rwa [hones] at this

/-- The filtered first-merge state set at horizon `H`. -/
def sset (Ha Hb : ℕ → ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (min (Ha H) (Hb H)) ×ˢ
    Finset.Iic (min (Ha H) (Hb H))).filter
    (fun p => 2 ^ p.1 < 3 ^ p.2)

/-- Concrete `F` term, zero outside `t, o' ≤ min (Ha H) (Hb H)`. -/
def Fterm (Ha Hb : ℕ → ℕ) (m : ℕ) (beta : ℤ) (H : ℕ) (p : ℕ × ℕ) : ℝ :=
  if p.1 ≤ min (Ha H) (Hb H) ∧ p.2 ≤ min (Ha H) (Hb H)
    then ((Fset m beta p.1 p.2).card : ℝ) else 0

/-- Concrete `Eoff` term. -/
def EoffTerm (Ha Hb : ℕ → ℕ) (m : ℕ) (H : ℕ) (p : ℕ × ℕ) : ℝ :=
  (Eoff (Ha H - p.1) (Hb H - p.1) p.1 p.2 m : ℝ)

/-- Concrete `Estd` term. -/
def EstdTerm (Hb : ℕ → ℕ) (H : ℕ) (p : ℕ × ℕ) : ℝ :=
  (Estd (Hb H - p.1) p.1 p.2 : ℝ)

/-- `J_decomposition` rewritten over the filtered state set, in
`ℝ`, in the exact shape `FiniteMergingBridge` assumes. -/
theorem J_eq_sum_sset (Ha Hb : ℕ → ℕ) (m : ℕ) (beta : ℤ) (H : ℕ)
    (hm : 0 < m) :
    ((Jset (Ha H) (Hb H) m beta).card : ℝ)
      = (∑ p ∈ sset Ha Hb H, Fterm Ha Hb m beta H p * EoffTerm Ha Hb m H p)
        + ((Rset (Ha H) (Hb H) m beta).card : ℝ) := by
  have hJ := J_decomposition (Ha H) (Hb H) m beta
  have hprod : (∑ t ∈ Finset.Iic (min (Ha H) (Hb H)),
        ∑ o' ∈ Finset.Iic (min (Ha H) (Hb H)),
          (Fset m beta t o').card * Eoff (Ha H - t) (Hb H - t) t o' m)
      = ∑ p ∈ Finset.Iic (min (Ha H) (Hb H)) ×ˢ
          Finset.Iic (min (Ha H) (Hb H)),
          (Fset m beta p.1 p.2).card
            * Eoff (Ha H - p.1) (Hb H - p.1) p.1 p.2 m :=
    (Finset.sum_product' _ _ _).symm
  have hfilter : (∑ p ∈ Finset.Iic (min (Ha H) (Hb H)) ×ˢ
          Finset.Iic (min (Ha H) (Hb H)),
          (Fset m beta p.1 p.2).card
            * Eoff (Ha H - p.1) (Hb H - p.1) p.1 p.2 m)
      = ∑ p ∈ sset Ha Hb H,
          (Fset m beta p.1 p.2).card
            * Eoff (Ha H - p.1) (Hb H - p.1) p.1 p.2 m := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro p hpprod hpnot
    by_cases hpow : 2 ^ p.1 < 3 ^ p.2
    · exact absurd (by simp [sset, hpprod, hpow]) hpnot
    · rw [Fset_card_eq_zero_of_not_pow_lt hm hpow, Nat.zero_mul]
  have hnat : (Jset (Ha H) (Hb H) m beta).card
      = (∑ p ∈ sset Ha Hb H,
          (Fset m beta p.1 p.2).card
            * Eoff (Ha H - p.1) (Hb H - p.1) p.1 p.2 m)
        + (Rset (Ha H) (Hb H) m beta).card := by
    rw [hJ, hprod, hfilter]
  rw [hnat]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [sset, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Iic] at hp
  simp [Fterm, EoffTerm, hp.1.1, hp.1.2]

/-- Support: `F * Estd` vanishes outside the filtered state set. -/
theorem Fterm_mul_EstdTerm_eq_zero_of_notMem (Ha Hb : ℕ → ℕ)
    (m : ℕ) (beta : ℤ) (H : ℕ) (hm : 0 < m) {p : ℕ × ℕ}
    (hp : p ∉ sset Ha Hb H) :
    Fterm Ha Hb m beta H p * EstdTerm Hb H p = 0 := by
  by_cases hle : p.1 ≤ min (Ha H) (Hb H) ∧ p.2 ≤ min (Ha H) (Hb H)
  · have hpow : ¬ 2 ^ p.1 < 3 ^ p.2 := by
      intro hpow
      apply hp
      simp [sset, hle.1, hle.2, hpow]
    simp [Fterm, hle, Fset_card_eq_zero_of_not_pow_lt hm hpow]
  · unfold Fterm
    rw [if_neg hle]
    simp

/-- Regime one: `Ha H ≤ Hb H` for all `H` gives `Eoff = Estd`
(landed `Eoff_eq_Estd_of_le`), `kappa = 1`, and
`J H / W H → C` under the explicit analytic hypotheses. -/
theorem offset_ratio_limit_regime_one (Ha Hb : ℕ → ℕ) (m : ℕ)
    (beta : ℤ) (W : ℕ → ℝ) (C : ℝ) (g : ℕ × ℕ → ℝ) (hm : 0 < m)
    (hregime : ∀ H, Ha H ≤ Hb H)
    (ha_sum : Tendsto
      (fun H => ∑' p, Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H p,
      |Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H| ≤ g p)
    (hg : Summable g)
    (hr : Tendsto
      (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 0)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 C) := by
  have h := FiniteMergingBridge.finite_ratio_limit_of_kappa_eq
    (sset Ha Hb) (Fterm Ha Hb m beta) (EstdTerm Hb)
    (EoffTerm Ha Hb m) (fun _ _ => 0)
    (fun _ => 1) (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ)) W
    C 1 g 0 le_rfl
    (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ))
    (fun H => J_eq_sum_sset Ha Hb m beta H hm)
    (by
      intro H p hp
      simp only [sset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Iic] at hp
      have hle : Ha H - p.1 ≤ Hb H - p.1 :=
        Nat.sub_le_sub_right (hregime H) p.1
      simp [EoffTerm, EstdTerm, Eoff_eq_Estd_of_le hle])
    (fun H p hp => Fterm_mul_EstdTerm_eq_zero_of_notMem Ha Hb m beta H hm hp)
    ha_sum ha_bound hg (fun _ _ => by simp)
    (fun _ => tendsto_const_nhds) hr (fun _ => rfl)
  simpa using h

/-- Regime two (phase form): `Hb H ≤ Ha H` and
`2 ^ (Ha H - Hb H) ≤ 3 ^ m` give
`Eoff = 2 ^ (Ha H - Hb H) * Estd` (landed `Eoff_eq_pow_mul_Estd`,
using the filter's `2 ^ t < 3 ^ o'`), and
`J H / W H - 2 ^ (Ha H - Hb H) * C → 0` under the explicit
analytic hypotheses, including boundedness of the phase factor. -/
theorem offset_ratio_assembly_regime_two (Ha Hb : ℕ → ℕ) (m : ℕ)
    (beta : ℤ) (W : ℕ → ℝ) (C K : ℝ) (g : ℕ × ℕ → ℝ) (hK : 0 ≤ K)
    (hm : 0 < m) (hregime : ∀ H, Hb H ≤ Ha H)
    (hpow : ∀ H, 2 ^ (Ha H - Hb H) ≤ 3 ^ m)
    (ha_sum : Tendsto
      (fun H => ∑' p, Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H p,
      |Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H| ≤ g p)
    (hg : Summable g)
    (hkappa : ∀ H, |(2 : ℝ) ^ (Ha H - Hb H)| ≤ K)
    (hr : Tendsto
      (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 0)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H
        - (2 : ℝ) ^ (Ha H - Hb H) * C)
      atTop (𝓝 0) :=
  FiniteMergingBridge.finite_ratio_assembly
    (sset Ha Hb) (Fterm Ha Hb m beta) (EstdTerm Hb)
    (EoffTerm Ha Hb m) (fun _ _ => 0)
    (fun H => (2 : ℝ) ^ (Ha H - Hb H))
    (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ)) W
    C g 0 K le_rfl hK
    (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ))
    (fun H => J_eq_sum_sset Ha Hb m beta H hm)
    (by
      intro H p hp
      simp only [sset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Iic] at hp
      obtain ⟨⟨ht, -⟩, h0⟩ := hp
      have htHb : p.1 ≤ Hb H := le_trans ht (min_le_right _ _)
      have hle : Hb H - p.1 ≤ Ha H - p.1 :=
        Nat.sub_le_sub_right (hregime H) p.1
      have hdiff : (Ha H - p.1) - (Hb H - p.1) = Ha H - Hb H := by
        omega
      have hE := Eoff_eq_pow_mul_Estd (m := m) hle
        (by rw [hdiff]; exact hpow H) h0
      simp [EoffTerm, EstdTerm, hE, hdiff])
    (fun H p hp => Fterm_mul_EstdTerm_eq_zero_of_notMem Ha Hb m beta H hm hp)
    ha_sum ha_bound hg (fun _ _ => by simp)
    (fun _ => tendsto_const_nhds) hkappa hr

/-- Constant-difference regime two: `Ha H - Hb H = k` for all `H`
gives `J H / W H → 2 ^ k * C`. -/
theorem offset_ratio_limit_regime_two_const (Ha Hb : ℕ → ℕ) (m k : ℕ)
    (beta : ℤ) (W : ℕ → ℝ) (C : ℝ) (g : ℕ × ℕ → ℝ) (hm : 0 < m)
    (hregime : ∀ H, Hb H ≤ Ha H)
    (hdiff : ∀ H, Ha H - Hb H = k)
    (hpow : 2 ^ k ≤ 3 ^ m)
    (ha_sum : Tendsto
      (fun H => ∑' p, Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H)
      atTop (𝓝 C))
    (ha_bound : ∀ H p,
      |Fterm Ha Hb m beta H p * EstdTerm Hb H p / W H| ≤ g p)
    (hg : Summable g)
    (hr : Tendsto
      (fun H => ((Rset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 0)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 ((2 : ℝ) ^ k * C)) := by
  have h := offset_ratio_assembly_regime_two Ha Hb m beta W C
    ((2 : ℝ) ^ k) g (by positivity) hm hregime
    (fun H => show 2 ^ (Ha H - Hb H) ≤ 3 ^ m from by
      rw [hdiff H]; exact hpow)
    ha_sum ha_bound hg
    (fun H => show |(2 : ℝ) ^ (Ha H - Hb H)| ≤ (2 : ℝ) ^ k from by
      rw [hdiff H]
      exact le_of_eq (abs_of_nonneg (by positivity)))
    hr
  have h' : Tendsto
      (fun H => (((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H
        - (2 : ℝ) ^ (Ha H - Hb H) * C) + (2 : ℝ) ^ k * C)
      atTop (𝓝 (0 + (2 : ℝ) ^ k * C)) := h.add_const _
  simp only [hdiff, zero_add] at h'
  convert h' using 1
  ext H
  ring

end OffsetJAssembly
