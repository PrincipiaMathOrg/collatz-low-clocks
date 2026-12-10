import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.StrictClockResidual

/-! # Row 18717: every positive normalization and the k = 1 phase-zero exit

Part lean-dd7e31311a50. Formalizes findings n-96352ecc46 and the k = 1 clause of n-1206a73cfb
(@kelvinleung) at the unchanged original sparse rank `OneFamilyChainEndToEnd.V`, with the literal
original fee `196609 x ≤ B` (`OriginalSparseSourceWallet.sourceWallet_of_fee`).

Paper row 18717: source `n = 113994523 + 107495424 t` (`src t`), parent `B = 196608 n + 212362`
(`par t`), `g₀ = 410843669 + 3^18 t` (`g0 t`, equal to `T^14 n`). For every cofactor `t` the upper
arm reaches `g₀ - 1` at clock 30 (`upper30`) and the lower arm reaches the affordable
`91298593 + 86093442 t` at clock 29 (`lower29`, `lower_fee`).

* A normalization stage `g ≡ 2 mod 4` moves `g` and `g - 1` by two shortcuts each to `nrm g` and
  `nrm g - 1`, where `nrm g = (3g+2)/4`, so `4 g_(j+1) = 3 g_j + 2` (`nrm_pair`, `nrm_iterate`).
  `Exit g i` says that the stages `0, …, i-1` are `2 mod 4` and stage `i` is odd. On the row the
  upper arm is at `g_i - 1` at clock `30 + 2i` (`upper_stage`).
* Every stage after a normalization is `2 mod 3` (`stage_le`), and `g₀ ≡ 2 mod 3`, so if
  `g_i + 1 = 2^k q` then `3 ∣ q` (`three_dvd_q`, `stage_three_dvd`).
* The bridge (`bridge`): an odd `w` and `3w + 1` have the same next shortcut. At an odd exit with
  `i ≥ 1`, `w = (g_i - 2)/3 = (g_i + 1)/3 - 1 = 2^k (q/3) - 1` is odd, `g_i - 1 = 3w + 1`, so
  `T^(31+2i) (9B-1) = T w` (`upper_receipt`) and `T^k w = T^k (g_i - 1)` for every `k ≥ 1`
  (`bridge_at_k`). The meeting is at clock one; it does not use the orientation of the adjacent
  pair. From `g_i ≤ g_1`, `4 g_1 = 3 g₀ + 2` and `4 g₀ ≤ 15 n`: `16 w ≤ 15 n`, hence
  `196609 w ≤ B` (`donor_facts`).
* `stepOn_positive : StepOn PositiveNormalization`: every parent of the row whose upper arm
  normalizes at least once before its odd exit, for every `t`, every `i ≥ 1` and every `k`
  (both orientations), with no liveness or ternary condition.
* `stepOn_kOne : StepOn KOne`: phase zero with `k = 1` (`g₀ ≡ 1 mod 4`): the upper arm reaches
  `(g₀ - 1)/4` at clock 32 (`k_one_receipt`) and pays outright (both orientations of `k = 1`).
* `stepOn_deleted` on the union `Deleted`, and the exact complements for both open steps:
  `noDivergentOrbit_iff_band_except_deleted`, `noNontrivialCycle_iff_band_except_deleted`,
  `collatz_iff_band_except_deleted`.

What is left on row 18717 by this module: phase zero (`g₀` odd, i.e. `t` even) with `k ≥ 2`.
Nothing here proves that any member of these families lies in `S`; `StepOn` only uses the members
that do. The numerical clock-29/30 replays below have the same statements as `lower_twentynine` and
`upper_thirty` of part lean-eba176e3ecbd (`AdjacentMergeRow18717`), which had not landed when this
module was written. -/

namespace CollatzConjecture.OriginalSparseRow18717Normalization

open Function
open TriplingOneFamilySparseRequests (Q)
open OriginalSparseFirstFailure (Sparse upper)
open OriginalSparseComponentSeparation (BoundedOutsideOne)
open TriplingForwardBandResidual (ResidualBand)
open OneFamilyResidual (StepOn)

/-! ## 1. Shortcut steps and the bridge -/

private theorem half (N : ℕ) : shortcutStep (2*N) = N := by
  unfold shortcutStep
  rw [if_pos (by rw [Nat.even_iff]; omega)]
  omega

private theorem odd_step (N : ℕ) : shortcutStep (2*N+1) = 3*N+2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- The bridge: an odd `w` and `3w + 1` have the same next shortcut. -/
theorem bridge (w : ℕ) (hw : w % 2 = 1) : shortcutStep w = shortcutStep (3*w+1) := by
  obtain ⟨a, rfl⟩ : ∃ a, w = 2*a+1 := ⟨w/2, by omega⟩
  rw [odd_step, show 3*(2*a+1)+1 = 2*(3*a+2) by ring, half]

/-- If `G ≡ 2 mod 3` and `G + 1 = 2^k q` then `3 ∣ q`. -/
theorem three_dvd_q {G k q : ℕ} (hG : G % 3 = 2) (h : G + 1 = 2^k * q) : 3 ∣ q := by
  have h3 : 3 ∣ 2^k * q := by rw [← h]; omega
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h2 | hq
  · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2) (by decide)
  · exact hq

/-! ## 2. Normalization stages -/

/-- One normalization `g ↦ (3g+2)/4`. -/
def nrm (g : ℕ) : ℕ := (3*g+2)/4

/-- The odd exit after exactly `i` normalizations: stages `0, …, i-1` are `2 mod 4`, stage `i`
is odd. -/
def Exit (g i : ℕ) : Prop := (∀ h < i, nrm^[h] g % 4 = 2) ∧ nrm^[i] g % 2 = 1

theorem nrm_facts {g : ℕ} (hg : g % 4 = 2) :
    4 * nrm g = 3*g+2 ∧ nrm g ≤ g ∧ nrm g % 3 = 2 := by
  unfold nrm
  omega

/-- A normalization moves both `g` and `g - 1` by two shortcuts. -/
theorem nrm_pair {g : ℕ} (hg : g % 4 = 2) :
    shortcutStep^[2] g = nrm g ∧ shortcutStep^[2] (g-1) = nrm g - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, g = 4*m+2 := ⟨g/4, by omega⟩
  have e : nrm (4*m+2) = 3*m+2 := by unfold nrm; omega
  rw [e]
  constructor
  · rw [show 4*m+2 = 2*(2*m+1) by ring]
    change shortcutStep (shortcutStep _) = _
    rw [half, odd_step]
  · rw [show 4*m+2-1 = 2*(2*m)+1 by omega]
    change shortcutStep (shortcutStep _) = _
    rw [odd_step, show 3*(2*m)+2 = 2*(3*m+1) by ring, half]
    omega

theorem nrm_iterate {g : ℕ} : ∀ i, (∀ h < i, nrm^[h] g % 4 = 2) →
    shortcutStep^[2*i] g = nrm^[i] g ∧ shortcutStep^[2*i] (g-1) = nrm^[i] g - 1
  | 0, _ => by simp
  | i+1, pre => by
    obtain ⟨e1, e2⟩ := nrm_iterate i (fun h hh => pre h (by omega))
    obtain ⟨f1, f2⟩ := nrm_pair (pre i (by omega))
    rw [iterate_succ_apply' nrm i g, show 2*(i+1) = 2 + 2*i by ring,
      iterate_add_apply shortcutStep 2 (2*i), iterate_add_apply shortcutStep 2 (2*i), e1, e2]
    exact ⟨f1, f2⟩

/-- After at least one normalization the stage is at most `g_1 = nrm g` and is `2 mod 3`. -/
theorem stage_le {g : ℕ} : ∀ i, 1 ≤ i → (∀ h < i, nrm^[h] g % 4 = 2) →
    nrm^[i] g ≤ nrm g ∧ nrm^[i] g % 3 = 2
  | 0, h, _ => absurd h (by omega)
  | 1, _, pre => by
    have p0 : g % 4 = 2 := pre 0 (by omega)
    rw [iterate_one]
    exact ⟨le_rfl, (nrm_facts p0).2.2⟩
  | i+2, _, pre => by
    obtain ⟨le, _⟩ := stage_le (i+1) (by omega) (fun h hh => pre h (by omega))
    have f := nrm_facts (pre (i+1) (by omega))
    rw [iterate_succ_apply']
    exact ⟨f.2.1.trans le, f.2.2⟩

/-! ## 3. Row 18717 -/

/-- The source of row 18717. -/
def src (t : ℕ) : ℕ := 113994523 + 107495424*t
/-- The parent of row 18717. -/
def par (t : ℕ) : ℕ := 196608*src t + 212362
/-- The first odd-or-even stage, `g₀ = T^14 n`. -/
def g0 (t : ℕ) : ℕ := 410843669 + 387420489*t

private theorem base30 : shortcutStep^[30] 201710118513113 = 410843668 := by decide +kernel
private theorem slope30 : shortcutSlope 30 201710118513113 = 2187 := by decide +kernel
private theorem base29 : shortcutStep^[29] 22412235390346 = 91298593 := by decide +kernel
private theorem slope29 : shortcutSlope 29 22412235390346 = 2187 := by decide +kernel

/-- The upper arm at clock 30, every cofactor: `T^30 (9B-1) = g₀ - 1`. -/
theorem upper30 (t : ℕ) : shortcutStep^[30] (9*par t - 1) = g0 t - 1 := by
  have e : 9*par t - 1 = 201710118513113 + 2^30*(177147*t) := by
    unfold par src
    rw [show (2:ℕ)^30 = 1073741824 by norm_num]
    omega
  rw [e, shortcutIterate_add_pow, base30, slope30]
  unfold g0
  omega

/-- The lower arm at clock 29, every cofactor. -/
theorem lower29 (t : ℕ) : shortcutStep^[29] (par t) = 91298593 + 86093442*t := by
  have e : par t = 22412235390346 + 2^29*(39366*t) := by
    unfold par src
    rw [show (2:ℕ)^29 = 536870912 by norm_num]
    omega
  rw [e, shortcutIterate_add_pow, base29, slope29]
  omega

theorem lower_fee (t : ℕ) : 196609*(91298593 + 86093442*t) ≤ par t := by
  unfold par src
  omega

theorem g0_mod_three (t : ℕ) : g0 t % 3 = 2 := by
  unfold g0
  omega

theorem g0_le (t : ℕ) : 4 * g0 t ≤ 15 * src t := by
  unfold g0 src
  omega

/-- The upper arm at the stage `i` of the normalization: `T^(30+2i) (9B-1) = g_i - 1`. -/
theorem upper_stage {t i : ℕ} (pre : ∀ h < i, nrm^[h] (g0 t) % 4 = 2) :
    shortcutStep^[30+2*i] (9*par t - 1) = nrm^[i] (g0 t) - 1 := by
  rw [show 30+2*i = 2*i+30 by ring, iterate_add_apply, upper30]
  exact (nrm_iterate i pre).2

/-- Every stage of the row is `2 mod 3`. -/
theorem stage_mod_three {t i : ℕ} (pre : ∀ h < i, nrm^[h] (g0 t) % 4 = 2) :
    nrm^[i] (g0 t) % 3 = 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact g0_mod_three t
  · exact (stage_le i hi pre).2

/-- If `g_i + 1 = 2^k q` then `3 ∣ q`. -/
theorem stage_three_dvd {t i k q : ℕ} (pre : ∀ h < i, nrm^[h] (g0 t) % 4 = 2)
    (h : nrm^[i] (g0 t) + 1 = 2^k * q) : 3 ∣ q :=
  three_dvd_q (stage_mod_three pre) h

/-! ## 4. Every positive normalization -/

/-- The bridge donor at the odd exit `i`: `w = (g_i - 2)/3 = (g_i + 1)/3 - 1`. -/
def donor (t i : ℕ) : ℕ := (nrm^[i] (g0 t) - 2)/3

theorem donor_facts {t i : ℕ} (hi : 1 ≤ i) (ex : Exit (g0 t) i) :
    nrm^[i] (g0 t) = 3 * donor t i + 2 ∧ donor t i % 2 = 1 ∧ 16 * donor t i ≤ 15 * src t := by
  obtain ⟨pre, odd⟩ := ex
  obtain ⟨le, m3⟩ := stage_le i hi pre
  have p0 : g0 t % 4 = 2 := pre 0 (by omega)
  have f := nrm_facts p0
  have gb := g0_le t
  unfold donor
  omega

/-- The exact clock-1 bridge in the stated form: `w = (g_i+1)/3 - 1 = 2^k (q/3) - 1` and
`T^k w = T^k (g_i - 1)` for every `k ≥ 1` with `g_i + 1 = 2^k q`. -/
theorem bridge_at_k {t i k q : ℕ} (hi : 1 ≤ i) (ex : Exit (g0 t) i) (hk : 1 ≤ k)
    (hq : nrm^[i] (g0 t) + 1 = 2^k * q) :
    donor t i = (nrm^[i] (g0 t) + 1)/3 - 1 ∧ donor t i = 2^k * (q/3) - 1 ∧
      shortcutStep^[k] (donor t i) = shortcutStep^[k] (nrm^[i] (g0 t) - 1) := by
  obtain ⟨e, odd, _⟩ := donor_facts hi ex
  obtain ⟨q', rfl⟩ := stage_three_dvd ex.1 hq
  have hA : 2^k * (3*q') = 3 * (2^k * q') := by ring
  rw [hA] at hq
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left q' (by norm_num : 0 < 3)]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [iterate_succ_apply, iterate_succ_apply, bridge _ odd, e,
      show 3 * donor t i + 2 - 1 = 3 * donor t i + 1 by omega]

/-- The upper receipt at clock `31 + 2i`: `T^(31+2i) (9B-1) = T w`. -/
theorem upper_receipt {t i : ℕ} (hi : 1 ≤ i) (ex : Exit (g0 t) i) :
    shortcutStep^[31+2*i] (9*par t - 1) = shortcutStep (donor t i) := by
  obtain ⟨e, odd, _⟩ := donor_facts hi ex
  rw [show 31+2*i = 1 + (30+2*i) by ring, iterate_add_apply, upper_stage ex.1, e,
    bridge _ odd, show 3 * donor t i + 2 - 1 = 3 * donor t i + 1 by omega, iterate_one]

/-- Row-18717 parents whose upper arm normalizes at least once before its odd exit
(every `t`, every `i ≥ 1`, every `k`, both orientations). -/
def PositiveNormalization (B : ℕ) : Prop := ∃ t i, 1 ≤ i ∧ Exit (g0 t) i ∧ B = par t

private theorem paid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B x : ℕ}
    (sB : Sparse B) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (px : 0 < x) (fee : 196609*x ≤ B) : P x ↔ P 1 :=
  OriginalSparseSourceWallet.label_of_sourceWallet hp sB below px
    (OriginalSparseSourceWallet.sourceWallet_of_fee fee)

/-- The lower arm of every row parent is paid at clock 29. -/
theorem lower_paid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (sB : Sparse (par t)) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (par t)) :
    P (par t) ↔ P 1 := by
  have h := OneFamilyChainEndToEnd.label_iterate hp 29 (par t)
  rw [lower29] at h
  exact h.trans (paid hp sB below (by omega) (lower_fee t))

/-- **Literal `StepOn` on every positive normalization** at the original rank. -/
theorem stepOn_positive : StepOn PositiveNormalization := by
  intro P hp B _ sB mem below
  obtain ⟨t, i, hi, ex, rfl⟩ := mem
  obtain ⟨_, odd, fee16⟩ := donor_facts hi ex
  have low := lower_paid hp sB below
  have up : P (9*par t - 1) ↔ P 1 := by
    have h := OneFamilyChainEndToEnd.label_iterate hp (31+2*i) (9*par t - 1)
    rw [upper_receipt hi ex] at h
    exact h.trans ((hp _).symm.trans (paid hp sB below (by omega) (by unfold par; omega)))
  exact low.trans up.symm

/-! ## 5. Phase zero with k = 1 -/

/-- Phase zero with `k = 1`: `g₀ + 1 = 2q` with `q` odd, i.e. `g₀ ≡ 1 mod 4`. -/
def KOne (B : ℕ) : Prop := ∃ t, g0 t % 4 = 1 ∧ B = par t

/-- The upper arm reaches `(g₀ - 1)/4` at clock 32. -/
theorem k_one_receipt {t : ℕ} (h : g0 t % 4 = 1) :
    shortcutStep^[32] (9*par t - 1) = (g0 t - 1)/4 := by
  rw [show 32 = 2 + 30 by rfl, iterate_add_apply, upper30]
  obtain ⟨m, hm⟩ : ∃ m, g0 t - 1 = 2*(2*m) := ⟨(g0 t - 1)/4, by omega⟩
  rw [hm]
  change shortcutStep (shortcutStep _) = _
  rw [half, half]
  omega

theorem k_one_fee (t : ℕ) : 0 < (g0 t - 1)/4 ∧ 196609*((g0 t - 1)/4) ≤ par t := by
  have gb := g0_le t
  constructor
  · unfold g0
    omega
  · unfold par
    omega

/-- **Literal `StepOn` on the phase-zero `k = 1` exit** at the original rank. -/
theorem stepOn_kOne : StepOn KOne := by
  intro P hp B _ sB mem below
  obtain ⟨t, h, rfl⟩ := mem
  have low := lower_paid hp sB below
  have up : P (9*par t - 1) ↔ P 1 := by
    have e := OneFamilyChainEndToEnd.label_iterate hp 32 (9*par t - 1)
    rw [k_one_receipt h] at e
    exact e.trans (paid hp sB below (k_one_fee t).1 (k_one_fee t).2)
  exact low.trans up.symm

/-! ## 6. The deleted classes and the exact complements -/

/-- All row-18717 parents deleted here. -/
def Deleted (B : ℕ) : Prop := PositiveNormalization B ∨ KOne B

theorem stepOn_deleted : StepOn Deleted :=
  StrictClockResidual.stepOn_or stepOn_positive stepOn_kOne

private theorem outside_step (n : ℕ) :
    BoundedOutsideOne n ↔ BoundedOutsideOne (shortcutStep n) :=
  and_congr
    (hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 1) (u := 0) (n := n)
      (r := shortcutStep n) (by simp))
    (not_congr (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n))

theorem noDivergentOrbit_iff_band_except_deleted :
    NoDivergentOrbit ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ Deleted B → Q HasBoundedOrbit B :=
  OriginalSparsePaidUpper.noDivergentOrbit_iff_band_except stepOn_deleted

theorem noNontrivialCycle_iff_band_except_deleted :
    NoNontrivialCycle ↔
      ∀ B, 0 < B → Sparse B → ResidualBand B → ¬ Deleted B → Q BoundedOutsideOne B :=
  OriginalSparseComponentSeparation.noNontrivialCycle_iff_band_labels.trans
    ((OriginalSparseComponentSeparation.constant_iff_band_labels outside_step).symm.trans
      (StrictClockResidual.constant_iff_band_except stepOn_deleted outside_step))

theorem collatz_iff_band_except_deleted :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (fun B => ResidualBand B ∧ ¬ Deleted B) :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn_deleted

#print axioms bridge
#print axioms three_dvd_q
#print axioms nrm_iterate
#print axioms stage_le
#print axioms upper30
#print axioms lower29
#print axioms upper_stage
#print axioms stage_three_dvd
#print axioms donor_facts
#print axioms bridge_at_k
#print axioms upper_receipt
#print axioms stepOn_positive
#print axioms k_one_receipt
#print axioms stepOn_kOne
#print axioms stepOn_deleted
#print axioms noDivergentOrbit_iff_band_except_deleted
#print axioms noNontrivialCycle_iff_band_except_deleted
#print axioms collatz_iff_band_except_deleted

end CollatzConjecture.OriginalSparseRow18717Normalization
