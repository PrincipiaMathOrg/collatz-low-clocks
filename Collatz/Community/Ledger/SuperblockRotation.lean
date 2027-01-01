import Mathlib
import Collatz.Community.Ledger.CumulativeTransfer

/-!
# Rotation gap 21-22 and superblock averaging bound

lean-g, 2026-12-16, lean-4b0e71746418.

Abstract form of thinking-f n-da2e32e8f9 sec.3-4: a phase stepping by
`delta` with `1/22 < delta < 1/21` (step = hit-interval length) hits
`(1 - delta, 1)` with gaps at least 21, and the next hit is at gap 21
or 22 except at the exact boundary phase `2 - 22 * delta`, where the
phase two steps later is `1 - delta` (not a hit, strict) and the
following phase is `0`; the concrete aligned-HH phase never attains
that boundary (n-da2e32e8f9 sec.3), but abstractly it must be stated,
not silently dropped.  Hence any 21 consecutive indices contain at
most one hit and the hit count below `J` is at most `J / 21 + 1`.
Superblock averaging: `e j <= E` on hits, `e j <= -sigma` off hits
implies the finite average bound
`(sum_{j<J} e j) / J <= (E - 20 * sigma) / 21 + (E + sigma) / J`
and `limsup (sum_{j<J} e j) / J <= (E - 20 * sigma) / 21`, the form
consumed via landed `PairConsumer` / `CumulativeTransfer`: pair-cap
failure at isolated aligned HH pairs is compensable by slack
`sigma >= E / 20` elsewhere.

Scope: abstract phase/sequences.  Nothing here proves census slack,
excess bounds, persistence, S cover/StepOnS, Q(B), callbacks, or
ChartAsk.
-/

namespace CollatzConjecture.SuperblockRotation

open Filter Topology

/-- One rotation step by `delta`, modulo 1. -/
noncomputable def step (delta theta : ℝ) : ℝ :=
  if theta + delta < 1 then theta + delta else theta + delta - 1

/-- Phase after `k` rotation steps from `theta0`. -/
noncomputable def phase (delta theta0 : ℝ) (k : ℕ) : ℝ :=
  (step delta)^[k] theta0

/-- A hit: phase in the top interval of length `delta`. -/
def IsHit (delta theta0 : ℝ) (k : ℕ) : Prop :=
  1 - delta < phase delta theta0 k

theorem step_mem_Ico {delta theta : ℝ}
    (hdelta : delta < 1) (htheta : theta ∈ Set.Ico (0 : ℝ) 1)
    (hdelta0 : 0 ≤ delta) :
    step delta theta ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := htheta
  unfold step
  split_ifs with h
  · constructor <;> linarith
  · constructor <;> linarith

theorem phase_mem_Ico {delta theta0 : ℝ}
    (hdelta : delta < 1) (hdelta0 : 0 ≤ delta)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    phase delta theta0 k ∈ Set.Ico (0 : ℝ) 1 := by
  induction k with
  | zero => exact htheta0
  | succ k ih =>
      have : phase delta theta0 (k + 1) =
          step delta (phase delta theta0 k) := by
        unfold phase
        rw [Function.iterate_succ_apply']
      rw [this]
      exact step_mem_Ico hdelta ih hdelta0

theorem phase_add {delta theta0 : ℝ} (k m : ℕ) :
    phase delta theta0 (k + m) =
      (step delta)^[m] (phase delta theta0 k) := by
  unfold phase
  rw [show k + m = m + k from Nat.add_comm k m,
    Function.iterate_add_apply]

/-- Iterating without wrap: if `theta + m * delta < 1`, the phase is
exactly `theta + m * delta`. -/
theorem iterate_step_eq_add {delta theta : ℝ} (hdelta0 : 0 ≤ delta) :
    ∀ m : ℕ, theta + m * delta < 1 →
      (step delta)^[m] theta = theta + m * delta := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro h
      have hm : theta + m * delta < 1 := by
        have hcast : ((m + 1 : ℕ) : ℝ) * delta = m * delta + delta := by
          push_cast; ring
        rw [hcast] at h
        linarith
      rw [Function.iterate_succ_apply', ih hm]
      unfold step
      have hcast : ((m + 1 : ℕ) : ℝ) * delta = m * delta + delta := by
        push_cast; ring
      rw [if_pos (by rw [hcast] at h; linarith : theta + m * delta + delta < 1)]
      rw [hcast]; ring

theorem fract_add_int' (x : ℝ) (n : ℤ) :
    Int.fract (x + n) = Int.fract x := by
  have hfloor : ⌊x + n⌋ = ⌊x⌋ + n := by
    rw [Int.floor_eq_iff]
    constructor
    · have h := Int.floor_le x
      push_cast
      linarith
    · have h := Int.lt_floor_add_one x
      push_cast
      linarith
  unfold Int.fract
  rw [hfloor]
  push_cast
  ring

/-- The phase is the fractional part of `theta0 + k * delta`. -/
theorem phase_eq_fract {delta theta0 : ℝ}
    (hdelta : delta < 1) (hdelta0 : 0 ≤ delta)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    phase delta theta0 k = Int.fract (theta0 + k * delta) := by
  induction k with
  | zero =>
      simp [phase, Int.fract_eq_self.mpr htheta0]
  | succ k ih =>
      have hmem := phase_mem_Ico hdelta hdelta0 htheta0 k
      have hsucc : phase delta theta0 (k + 1) =
          step delta (phase delta theta0 k) := by
        unfold phase
        rw [Function.iterate_succ_apply']
      rw [hsucc, ih]
      set y := Int.fract (theta0 + k * delta) with hy
      have hy0 : 0 ≤ y := Int.fract_nonneg _
      have hy1 : y < 1 := Int.fract_lt_one _
      have harg : theta0 + ((k + 1 : ℕ) : ℝ) * delta =
          (theta0 + k * delta) + delta := by
        push_cast; ring
      rw [harg]
      have hfloor : theta0 + k * delta =
          ⌊theta0 + k * delta⌋ + y := by
        rw [hy, Int.fract]
        push_cast; ring
      have hfract : Int.fract ((theta0 + k * delta) + delta) =
          Int.fract (y + delta) := by
        conv_lhs => rw [hfloor]
        have : (⌊theta0 + k * delta⌋ : ℝ) + y + delta =
            (y + delta) + ⌊theta0 + k * delta⌋ := by
          push_cast; ring
        rw [this, fract_add_int']
      rw [hfract]
      unfold step
      split_ifs with h
      · exact (Int.fract_eq_self.mpr ⟨by linarith, h⟩).symm
      · have h1 : y + delta - 1 ∈ Set.Ico (0 : ℝ) 1 := by
          constructor <;> linarith
        have : Int.fract (y + delta) = Int.fract (y + delta - 1) := by
          have h2 : y + delta = (y + delta - 1) + (1 : ℤ) := by
            push_cast; ring
          conv_lhs => rw [h2]
          rw [fract_add_int']
        rw [this, Int.fract_eq_self.mpr h1]

/-- Gap at least 21: no hit in the 20 indices after a hit. -/
theorem not_isHit_add_of_isHit {delta theta0 : ℝ}
    (hdelta1 : 1 / 22 < delta) (hdelta2 : delta < 1 / 21)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1)
    {k : ℕ} (hk : IsHit delta theta0 k)
    {m : ℕ} (hm1 : 1 ≤ m) (hm20 : m ≤ 20) :
    ¬ IsHit delta theta0 (k + m) := by
  have hdelta0 : 0 ≤ delta := by linarith
  have hdelta : delta < 1 := by linarith
  have hmem := phase_mem_Ico hdelta hdelta0 htheta0 k
  obtain ⟨hph0, hph1⟩ := hmem
  have hstep1 : phase delta theta0 (k + 1) =
      phase delta theta0 k + delta - 1 := by
    have h : phase delta theta0 (k + 1) =
        step delta (phase delta theta0 k) := by
      unfold phase
      rw [Function.iterate_succ_apply']
    rw [h]
    unfold step
    rw [if_neg (by unfold IsHit at hk; linarith)]
  have hphi0 : 0 < phase delta theta0 (k + 1) := by
    rw [hstep1]; unfold IsHit at hk; linarith
  have hphi1 : phase delta theta0 (k + 1) < delta := by
    rw [hstep1]; linarith
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : n ≤ 19 := by omega
  have hphase : phase delta theta0 (k + (n + 1)) =
      phase delta theta0 (k + 1) + n * delta := by
    have hidx : k + (n + 1) = (k + 1) + n := by ring
    rw [hidx, phase_add]
    apply iterate_step_eq_add hdelta0
    have hnR : (n : ℝ) ≤ 19 := by exact_mod_cast hn
    nlinarith [hphi1, hdelta2, hdelta0, hnR]
  unfold IsHit
  rw [hphase]
  have hnR : (n : ℝ) ≤ 19 := by exact_mod_cast hn
  have : phase delta theta0 (k + 1) + n * delta ≤ 1 - delta := by
    nlinarith [hphi1, hdelta2, hdelta0, hnR]
  linarith

/-- Next hit at gap 21 or 22, except the exact boundary phase
`2 - 22 * delta` (where gap-22 phase is `0`). -/
theorem isHit_add_21_or_22_or_boundary {delta theta0 : ℝ}
    (hdelta1 : 1 / 22 < delta) (hdelta2 : delta < 1 / 21)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1)
    {k : ℕ} (hk : IsHit delta theta0 k) :
    IsHit delta theta0 (k + 21) ∨ IsHit delta theta0 (k + 22) ∨
      phase delta theta0 k = 2 - 22 * delta := by
  have hdelta0 : 0 ≤ delta := by linarith
  have hdelta : delta < 1 := by linarith
  have hmem := phase_mem_Ico hdelta hdelta0 htheta0 k
  obtain ⟨hph0, hph1⟩ := hmem
  have hstep1 : phase delta theta0 (k + 1) =
      phase delta theta0 k + delta - 1 := by
    have h : phase delta theta0 (k + 1) =
        step delta (phase delta theta0 k) := by
      unfold phase
      rw [Function.iterate_succ_apply']
    rw [h]
    unfold step
    rw [if_neg (by unfold IsHit at hk; linarith)]
  have hphi0 : 0 < phase delta theta0 (k + 1) := by
    rw [hstep1]; unfold IsHit at hk; linarith
  have hphi1 : phase delta theta0 (k + 1) < delta := by
    rw [hstep1]; linarith
  have h21 : phase delta theta0 (k + 21) =
      phase delta theta0 (k + 1) + 20 * delta := by
    have hidx : k + 21 = (k + 1) + 20 := by ring
    rw [hidx, phase_add]
    have h := iterate_step_eq_add (theta := phase delta theta0 (k + 1))
      hdelta0 20 (by push_cast; nlinarith [hphi1, hdelta2])
    rw [h]; push_cast; ring
  by_cases hhit21 : IsHit delta theta0 (k + 21)
  · exact Or.inl hhit21
  · have hle : phase delta theta0 (k + 1) ≤ 1 - 21 * delta := by
      unfold IsHit at hhit21
      rw [h21] at hhit21
      push_neg at hhit21
      linarith
    by_cases hbound : phase delta theta0 (k + 1) = 1 - 21 * delta
    · refine Or.inr (Or.inr ?_)
      rw [hstep1] at hbound
      linarith
    · refine Or.inr (Or.inl ?_)
      have hlt : phase delta theta0 (k + 1) < 1 - 21 * delta :=
        lt_of_le_of_ne hle hbound
      have h22 : phase delta theta0 (k + 22) =
          phase delta theta0 (k + 1) + 21 * delta := by
        have hidx : k + 22 = (k + 1) + 21 := by ring
        rw [hidx, phase_add]
        have h := iterate_step_eq_add (theta := phase delta theta0 (k + 1))
          hdelta0 21 (by push_cast; nlinarith [hlt, hdelta0])
        rw [h]; push_cast; ring
      unfold IsHit
      rw [h22]
      nlinarith [hphi0, hdelta1]

noncomputable instance (delta theta0 : ℝ) :
    DecidablePred (IsHit delta theta0) :=
  fun k => Classical.propDecidable _

/-- Hit count below `J` is at most `J / 21 + 1`. -/
theorem hit_count_le {delta theta0 : ℝ}
    (hdelta1 : 1 / 22 < delta) (hdelta2 : delta < 1 / 21)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1) :
    ∀ J : ℕ,
      ((Finset.filter (IsHit delta theta0) (Finset.range J)).card : ℝ) ≤
        J / 21 + 1 := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
      by_cases hJ : J ≤ 21
      · have hcard : (Finset.filter (IsHit delta theta0)
            (Finset.range J)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_range] at ha hb
          by_contra hne
          rcases lt_or_gt_of_ne hne with hab | hab
          · have hgap := not_isHit_add_of_isHit hdelta1 hdelta2 htheta0
              ha.2 (m := b - a) (by omega) (by omega)
            exact hgap (by rw [show a + (b - a) = b by omega]; exact hb.2)
          · have hgap := not_isHit_add_of_isHit hdelta1 hdelta2 htheta0
              hb.2 (m := a - b) (by omega) (by omega)
            exact hgap (by rw [show b + (a - b) = a by omega]; exact ha.2)
        have hJR : (0 : ℝ) ≤ J / 21 := by positivity
        have : ((Finset.filter (IsHit delta theta0)
            (Finset.range J)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
        linarith
      · have hsplit : Finset.range J =
            Finset.range (J - 21) ∪ Finset.Ico (J - 21) J := by
          have hunion := Finset.Ico_union_Ico_eq_Ico
            (a := 0) (b := J - 21) (c := J) (by omega) (by omega)
          simp only [Finset.range_eq_Ico]
          exact hunion.symm
        have hcard2 : (Finset.filter (IsHit delta theta0)
            (Finset.Ico (J - 21) J)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
          by_contra hne
          rcases lt_or_gt_of_ne hne with hab | hab
          · have hgap := not_isHit_add_of_isHit hdelta1 hdelta2 htheta0
              ha.2 (m := b - a) (by omega) (by omega)
            exact hgap (by rw [show a + (b - a) = b by omega]; exact hb.2)
          · have hgap := not_isHit_add_of_isHit hdelta1 hdelta2 htheta0
              hb.2 (m := a - b) (by omega) (by omega)
            exact hgap (by rw [show b + (a - b) = a by omega]; exact ha.2)
        have hcardle : (Finset.filter (IsHit delta theta0)
              (Finset.range J)).card ≤
            (Finset.filter (IsHit delta theta0)
              (Finset.range (J - 21))).card + 1 := by
          rw [hsplit, Finset.filter_union]
          refine le_trans (Finset.card_union_le _ _) ?_
          omega
        have hih := ih (J - 21) (by omega)
        have hcast : ((Finset.filter (IsHit delta theta0)
              (Finset.range J)).card : ℝ) ≤
            ((Finset.filter (IsHit delta theta0)
              (Finset.range (J - 21))).card : ℝ) + 1 := by
          exact_mod_cast hcardle
        have hJR : ((J - 21 : ℕ) : ℝ) / 21 + 1 + 1 = J / 21 + 1 := by
          have hJ21 : 21 ≤ J := by omega
          rw [Nat.cast_sub hJ21]
          push_cast
          ring
        linarith

/-- Finite superblock average bound from a hit-count bound. -/
theorem superblock_average_le_of_count {e : ℕ → ℝ} {H : ℕ → Prop}
    [DecidablePred H] {E sigma : ℝ} (hEsigma : 0 ≤ E + sigma)
    (hE : ∀ j, H j → e j ≤ E) (hsigma : ∀ j, ¬ H j → e j ≤ -sigma)
    (J : ℕ) (hJ : 0 < J)
    (hcount : ((Finset.filter H (Finset.range J)).card : ℝ) ≤
      J / 21 + 1) :
    (∑ j ∈ Finset.range J, e j) / J ≤
      (E - 20 * sigma) / 21 + (E + sigma) / J := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsum : (∑ j ∈ Finset.range J, e j) ≤
      ((Finset.filter H (Finset.range J)).card : ℝ) * (E + sigma) -
        sigma * J := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range J) H e
    have h1 : (∑ j ∈ Finset.filter H (Finset.range J), e j) ≤
        ((Finset.filter H (Finset.range J)).card : ℝ) * E := by
      refine le_trans (Finset.sum_le_sum fun j hj =>
        hE j (Finset.mem_filter.mp hj).2) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ j ∈ Finset.filter (fun j => ¬ H j) (Finset.range J), e j) ≤
        ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ) *
          (-sigma) := by
      refine le_trans (Finset.sum_le_sum fun j hj =>
        hsigma j (Finset.mem_filter.mp hj).2) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.filter H (Finset.range J)).card : ℝ) +
        ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ) = J := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range J) H
      rw [Finset.card_range] at h
      exact_mod_cast h
    have hle := add_le_add h1 h2
    rw [hsplit] at hle
    have hkey : ((Finset.filter H (Finset.range J)).card : ℝ) *
          (E + sigma) - sigma * J =
        ((Finset.filter H (Finset.range J)).card : ℝ) * E +
          ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ) *
            (-sigma) := by
      have hσ : (((Finset.filter H (Finset.range J)).card : ℝ) +
            ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ)) *
          sigma = J * sigma := by rw [hcard]
      linear_combination hσ
    rw [hkey]
    exact hle
  rw [div_le_iff₀ hJR]
  have hcount' : ((Finset.filter H (Finset.range J)).card : ℝ) *
      (E + sigma) ≤ (J / 21 + 1) * (E + sigma) :=
    mul_le_mul_of_nonneg_right hcount hEsigma
  have hexpand : ((E - 20 * sigma) / 21 + (E + sigma) / J) * J =
      (J / 21 + 1) * (E + sigma) - sigma * J := by
    have hJne : (J : ℝ) ≠ 0 := ne_of_gt hJR
    field_simp
    ring
  rw [hexpand]
  linarith

/-- Superblock limsup bound for the rotation hit set. The coboundedness
hypothesis is necessary in Lean's real limsup: without a lower bound on
the averages (e.g. `e j = -j^2` off hits, `E = 0`, `sigma = 1`) the
averages tend to `-∞` and real `limsup` takes its junk value `0`, which
need not be `≤ (E - 20 * sigma) / 21`. See the lower-bound corollary. -/
theorem superblock_limsup_le {delta theta0 E sigma : ℝ}
    (hdelta1 : 1 / 22 < delta) (hdelta2 : delta < 1 / 21)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1)
    (hEsigma : 0 ≤ E + sigma) {e : ℕ → ℝ}
    (hE : ∀ j, IsHit delta theta0 j → e j ≤ E)
    (hsigma : ∀ j, ¬ IsHit delta theta0 j → e j ≤ -sigma)
    (hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun J => (∑ j ∈ Finset.range J, e j) / J)) :
    Filter.limsup (fun J => (∑ j ∈ Finset.range J, e j) / J) atTop ≤
      (E - 20 * sigma) / 21 := by
  classical
  have hbound : ∀ᶠ J in atTop,
      (∑ j ∈ Finset.range J, e j) / J ≤
        (E - 20 * sigma) / 21 + (E + sigma) / J := by
    filter_upwards [eventually_gt_atTop 0] with J hJ
    exact superblock_average_le_of_count hEsigma hE hsigma J hJ
      (hit_count_le hdelta1 hdelta2 htheta0 J)
  have htendsto : Tendsto
      (fun J : ℕ => (E - 20 * sigma) / 21 + (E + sigma) / J)
      atTop (𝓝 ((E - 20 * sigma) / 21)) := by
    have h1 : Tendsto (fun J : ℕ => (E + sigma) / J) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ J in atTop,
      (∑ j ∈ Finset.range J, e j) / J ≤ (E - 20 * sigma) / 21 + ε := by
    filter_upwards [hbound,
      htendsto.eventually (eventually_lt_nhds
        (show (E - 20 * sigma) / 21 < (E - 20 * sigma) / 21 + ε by
          linarith))] with J hJ hJ2
    linarith
  exact Filter.limsup_le_of_le hcob hev

/-- Superblock limsup bound when `e` is bounded below (the form a
persistence consumer with bounded slack/excess terms supplies). -/
theorem superblock_limsup_le_of_lower_bound {delta theta0 E sigma c : ℝ}
    (hdelta1 : 1 / 22 < delta) (hdelta2 : delta < 1 / 21)
    (htheta0 : theta0 ∈ Set.Ico (0 : ℝ) 1)
    (hEsigma : 0 ≤ E + sigma) {e : ℕ → ℝ}
    (hE : ∀ j, IsHit delta theta0 j → e j ≤ E)
    (hsigma : ∀ j, ¬ IsHit delta theta0 j → e j ≤ -sigma)
    (hc : ∀ j, c ≤ e j) :
    Filter.limsup (fun J => (∑ j ∈ Finset.range J, e j) / J) atTop ≤
      (E - 20 * sigma) / 21 := by
  refine superblock_limsup_le hdelta1 hdelta2 htheta0 hEsigma hE hsigma ?_
  refine ⟨c, ?_⟩
  intro a ha
  have ha' : ∀ᶠ J : ℕ in atTop,
      (∑ j ∈ Finset.range J, e j) / J ≤ a :=
    Filter.eventually_map.mp ha
  have hge : ∀ᶠ J : ℕ in atTop,
      c ≤ (∑ j ∈ Finset.range J, e j) / J := by
    filter_upwards [eventually_gt_atTop 0] with J hJ
    have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [le_div_iff₀ hJR]
    have hsum : ((Finset.range J).card : ℝ) * c ≤
        ∑ j ∈ Finset.range J, e j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ => hc j
    rw [Finset.card_range] at hsum
    have hcomm : c * (J : ℝ) = (J : ℝ) * c := mul_comm _ _
    linarith
  obtain ⟨J, hJa, hJc⟩ := (ha'.and hge).exists
  linarith

end CollatzConjecture.SuperblockRotation
