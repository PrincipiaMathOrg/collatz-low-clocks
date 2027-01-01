import Mathlib
import Collatz.Community.Ledger.OffsetEpsAssembly

/-!
# Positivity of the offset extension counts on the filtered state set:
# discharging the `epsTerm` side condition
(lean-d lane; notes `n-42ecd3a96d`, `n-7329de4b28`)

`OffsetEpsAssembly.offset_ratio_assembly_epsTerm` (landed
`d4bbec2a`) asks its consumer to supply, on the filtered state set
`sset`, the side condition `EstdTerm ≠ 0 ∨ EoffTerm = 0` before the
concrete ratio `epsTerm = EoffTerm / EstdTerm - kappa` can be used
in the offset form `EoffTerm = (kappa + epsTerm) * EstdTerm`.

That side condition is in fact automatic on `sset`: membership
gives the survival inequality `2 ^ t < 3 ^ o'`, and then the
all-ones extension word survives every prefix
(`2 ^ (t + j) < 3 ^ (o' + j)`), so both extension counts are
positive:

* `Estd_pos_of_pow_lt`, `Eoff_pos_of_pow_lt`: `2 ^ t < 3 ^ o`
  implies `0 < Estd Lb t o` and `0 < Eoff La Lb t o m`;
* `EstdTerm_pos_of_mem_sset`, `EoffTerm_pos_of_mem_sset`: the
  concrete terms are positive on `sset`;
* `EoffTerm_eq_epsTerm_of_mem_sset`: the `epsTerm` offset identity
  on `sset` with no side condition;
* `offset_ratio_assembly_epsTerm_of_mem_sset` and
  `offset_ratio_limit_epsTerm_of_kappa_tendsto`: the ratio-supplied
  phase assembly and its kappa-tendsto limit with the side
  condition removed — a consumer now supplies only the analytic
  inputs (equal-horizon limit `C`, summable domination, `epsTerm`
  bound/vanishing, kappa boundedness, `Rset / W → 0`), as before.
  No claim that the ratio error actually vanishes for the concrete
  counts, and no `S` cover/`StepOnS`/`Q(B)`/callbacks claim.
-/

namespace OffsetEpsPositivity

open Filter Topology
open OffsetJAssembly OffsetEpsAssembly
open CollatzConjecture.OffsetDecomposition
open CollatzConjecture.OffsetExtension

/-- Prefix ones of the all-ones word: `pc (range L) j = j` for
`j ≤ L`. -/
theorem pc_range_of_le {L j : ℕ} (hj : j ≤ L) :
    pc (Finset.range L) j = j := by
  unfold pc
  rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [show i < L by omega]

/-- The all-ones extension survives: `2 ^ t < 3 ^ o` implies
`2 ^ (t + j) < 3 ^ (o + j)` for every `j`. -/
theorem pow_lt_of_pow_lt {t o j : ℕ} (h : 2 ^ t < 3 ^ o) :
    2 ^ (t + j) < 3 ^ (o + j) := by
  rw [pow_add, pow_add]
  calc 2 ^ t * 2 ^ j < 3 ^ o * 2 ^ j :=
        mul_lt_mul_of_pos_right h (pow_pos (by norm_num) j)
    _ ≤ 3 ^ o * 3 ^ j :=
        Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_left (by norm_num) j)

/-- `Estd` is positive under the survival inequality, witnessed by
the all-ones extension word. -/
theorem Estd_pos_of_pow_lt {Lb t o : ℕ} (h : 2 ^ t < 3 ^ o) :
    0 < Estd Lb t o := by
  unfold Estd
  rw [Finset.card_pos]
  refine ⟨Finset.range Lb, ?_⟩
  rw [mem_Eset]
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [pc_range_of_le hj.2]
  exact pow_lt_of_pow_lt h

/-- `Eoff` is positive under the survival inequality, witnessed by
the all-ones extension word (the a-arm exponent only gains `m`). -/
theorem Eoff_pos_of_pow_lt {La Lb t o m : ℕ} (h : 2 ^ t < 3 ^ o) :
    0 < Eoff La Lb t o m := by
  unfold Eoff
  rw [Finset.card_pos]
  refine ⟨Finset.range (max La Lb), ?_⟩
  rw [mem_EoffSet]
  refine ⟨Finset.Subset.refl _, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [pc_range_of_le (le_trans hj.2 (le_max_left La Lb))]
    calc 2 ^ (t + j) < 3 ^ (o + j) := pow_lt_of_pow_lt h
      _ ≤ 3 ^ (o + m + j) := by
          apply Nat.pow_le_pow_right (by norm_num)
          omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [pc_range_of_le (le_trans hj.2 (le_max_right La Lb))]
    exact pow_lt_of_pow_lt h

/-- Survival inequality from membership in the filtered state set. -/
theorem pow_lt_of_mem_sset {Ha Hb : ℕ → ℕ} {H : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ sset Ha Hb H) : 2 ^ p.1 < 3 ^ p.2 := by
  simp only [sset, Finset.mem_filter] at hp
  exact hp.2

/-- The concrete `Estd` term is positive on `sset`. -/
theorem EstdTerm_pos_of_mem_sset (Ha Hb : ℕ → ℕ) (H : ℕ)
    {p : ℕ × ℕ} (hp : p ∈ sset Ha Hb H) :
    0 < EstdTerm Hb H p := by
  unfold EstdTerm
  exact_mod_cast Estd_pos_of_pow_lt (pow_lt_of_mem_sset hp)

/-- The concrete `Eoff` term is positive on `sset`. -/
theorem EoffTerm_pos_of_mem_sset (Ha Hb : ℕ → ℕ) (m H : ℕ)
    {p : ℕ × ℕ} (hp : p ∈ sset Ha Hb H) :
    0 < EoffTerm Ha Hb m H p := by
  unfold EoffTerm
  exact_mod_cast Eoff_pos_of_pow_lt (pow_lt_of_mem_sset hp)

/-- The `epsTerm` offset identity on `sset`, with no side
condition: positivity of `EstdTerm` discharges it. -/
theorem EoffTerm_eq_epsTerm_of_mem_sset (kappa : ℕ → ℝ)
    (Ha Hb : ℕ → ℕ) (m H : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ sset Ha Hb H) :
    EoffTerm Ha Hb m H p
      = (kappa H + epsTerm kappa Ha Hb m H p) * EstdTerm Hb H p :=
  EoffTerm_eq_epsTerm kappa Ha Hb m H p
    (Or.inl (ne_of_gt (EstdTerm_pos_of_mem_sset Ha Hb H hp)))

/-- Ratio-supplied phase assembly with the side condition removed:
the consumer supplies only the analytic inputs and the `epsTerm`
bound/vanishing estimates. -/
theorem offset_ratio_assembly_epsTerm_of_mem_sset
    (Ha Hb : ℕ → ℕ) (m : ℕ) (beta : ℤ) (W kappa : ℕ → ℝ)
    (C M K : ℝ) (g : ℕ × ℕ → ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hm : 0 < m)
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
  offset_ratio_assembly_epsTerm Ha Hb m beta W kappa C M K g hM hK hm
    (fun H p hp =>
      Or.inl (ne_of_gt (EstdTerm_pos_of_mem_sset Ha Hb H hp)))
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr

/-- Kappa-tendsto limit of the ratio-supplied form, side condition
removed: `kappa H → c` gives `Jset / W → c * C`. -/
theorem offset_ratio_limit_epsTerm_of_kappa_tendsto
    (Ha Hb : ℕ → ℕ) (m : ℕ) (beta : ℤ) (W kappa : ℕ → ℝ)
    (C c M K : ℝ) (g : ℕ × ℕ → ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hm : 0 < m)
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
      atTop (𝓝 0))
    (hkappa_lim : Tendsto kappa atTop (𝓝 c)) :
    Tendsto
      (fun H => ((Jset (Ha H) (Hb H) m beta).card : ℝ) / W H)
      atTop (𝓝 (c * C)) :=
  offset_ratio_limit_eps_of_kappa_tendsto Ha Hb m beta W kappa
    (epsTerm kappa Ha Hb m) C c M K g hM hK hm
    (fun H p hp => EoffTerm_eq_epsTerm_of_mem_sset kappa Ha Hb m H hp)
    ha_sum ha_bound hg heps_bound heps_lim hkappa hr hkappa_lim

end OffsetEpsPositivity

#print axioms OffsetEpsPositivity.Estd_pos_of_pow_lt
#print axioms OffsetEpsPositivity.Eoff_pos_of_pow_lt
#print axioms OffsetEpsPositivity.offset_ratio_assembly_epsTerm_of_mem_sset
#print axioms OffsetEpsPositivity.offset_ratio_limit_epsTerm_of_kappa_tendsto
