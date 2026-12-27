import Mathlib
import Collatz.Community.Ledger.PhaseGuardDensity

/-! Phase-guard window companion (lean-d, consumer:
thinking-f residual phase-averaging). The density bounds
of landed PhaseGuardDensity are uniform over windows:
the bad-phase count in any window of length T is at most
1/(delta*eps), so every long window, at any offset, has
good-phase fraction close to 1 and contains a good phase.
Abstract only: concrete-kernel contraction, persistence,
uniform gamma and StepOnS are NOT established; no
concrete kernel is asserted. -/

namespace PhaseGuardWindow

open Finset

/-- Bad phases in any window: at most 1/(delta*eps) of
the phases in [a, a+T) are bad, uniformly in the offset. -/
theorem card_bad_window_le {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {a T : ℕ}
    (hT : 0 < T) :
    (((Finset.Ico a (a + T)).filter
        (fun t => eps < tv t)).card : ℝ)
      ≤ 1 / (δ * eps) := by
  have hsub : (Finset.Ico a (a + T)).filter
        (fun t => eps < tv t)
      ⊆ (Finset.range (a + T)).filter
        (fun t => eps < tv t) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_range] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  have hcard : ((Finset.Ico a (a + T)).filter
        (fun t => eps < tv t)).card
      ≤ ((Finset.range (a + T)).filter
        (fun t => eps < tv t)).card :=
    Finset.card_le_card hsub
  have hfrac := PhaseGuardDensity.bad_fraction_le
    hδ0 hδ1 htv0 hstep htv heps (T := a + T)
    (by omega)
  have hpos : (0 : ℝ) < ((a + T : ℕ) : ℝ) := by
    have : 0 < a + T := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hpos] at hfrac
  have heq : 1 / (δ * eps * ((a + T : ℕ) : ℝ))
        * ((a + T : ℕ) : ℝ)
      = 1 / (δ * eps) := by
    field_simp [hpos.ne']
  rw [heq] at hfrac
  have hcard' : (((Finset.Ico a (a + T)).filter
        (fun t => eps < tv t)).card : ℝ)
      ≤ ((Finset.range (a + T)).filter
        (fun t => eps < tv t)).card := by
    exact_mod_cast hcard
  linarith

/-- Good phases in any window: at least
T - 1/(delta*eps) of the phases in [a, a+T) are good. -/
theorem card_good_window_ge {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {a T : ℕ}
    (hT : 0 < T) :
    (T : ℝ) - 1 / (δ * eps)
      ≤ ((Finset.Ico a (a + T)).filter
          (fun t => tv t ≤ eps)).card := by
  have hbad := card_bad_window_le hδ0 hδ1 htv0 hstep
    htv heps (a := a) hT
  have hsplit : ((Finset.Ico a (a + T)).filter
        (fun t => tv t ≤ eps)).card
      + ((Finset.Ico a (a + T)).filter
        (fun t => eps < tv t)).card = T := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Ico a (a + T))
      (p := fun t => tv t ≤ eps)
    have hbad_eq : (Finset.Ico a (a + T)).filter
          (fun t => eps < tv t)
        = (Finset.Ico a (a + T)).filter
          (fun t => ¬ tv t ≤ eps) := by
      apply Finset.filter_congr
      intro x _
      simp [not_le]
    rw [hbad_eq]
    rw [Nat.card_Ico] at h
    have : a + T - a = T := by omega
    omega
  have hsplit' : (((Finset.Ico a (a + T)).filter
        (fun t => tv t ≤ eps)).card : ℝ)
      + ((Finset.Ico a (a + T)).filter
        (fun t => eps < tv t)).card = T := by
    exact_mod_cast hsplit
  linarith

/-- Good-phase fraction in any window: at least
1 - 1/(delta*eps*T) of [a, a+T) is good. -/
theorem good_fraction_window_ge {tv : ℕ → ℝ}
    {δ eps : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {a T : ℕ}
    (hT : 0 < T) :
    1 - 1 / (δ * eps * T)
      ≤ ((Finset.Ico a (a + T)).filter
          (fun t => tv t ≤ eps)).card / T := by
  have h := card_good_window_ge hδ0 hδ1 htv0 hstep htv
    heps (a := a) hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ hT']
  have heq : (1 - 1 / (δ * eps * T)) * T
      = T - 1 / (δ * eps) := by
    field_simp
  rw [heq]
  linarith

/-- Every window longer than 1/(delta*eps), at any
offset, contains a good phase. -/
theorem exists_good_in_window {tv : ℕ → ℝ} {δ eps : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps) {a T : ℕ}
    (hbig : 1 / (δ * eps) < T) :
    ∃ t, a ≤ t ∧ t < a + T ∧ tv t ≤ eps := by
  have hT : 0 < T := by
    have hpos : (0 : ℝ) < T :=
      lt_trans (one_div_pos.mpr (mul_pos hδ0 heps)) hbig
    exact_mod_cast hpos
  have h := card_good_window_ge hδ0 hδ1 htv0 hstep htv
    heps (a := a) hT
  have hpos : (0 : ℝ) < ((Finset.Ico a (a + T)).filter
      (fun t => tv t ≤ eps)).card := by linarith
  have hcard : 0 < ((Finset.Ico a (a + T)).filter
      (fun t => tv t ≤ eps)).card := by
    exact_mod_cast hpos
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ico] at ht
  exact ⟨t, ht.1.1, ht.1.2, ht.2⟩

/-- Uniform eventual density: for every eta > 0 there is
a window length beyond which every window, at any
offset, has good-phase fraction at least 1 - eta. -/
theorem eventually_good_fraction_window_ge
    {tv : ℕ → ℝ} {δ eps : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (htv0 : tv 0 ≤ 1)
    (hstep : ∀ t, tv (t + 1) ≤ (1 - δ) * tv t)
    (htv : ∀ t, 0 ≤ tv t) (heps : 0 < eps)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ T0 : ℕ, ∀ a T : ℕ, T0 ≤ T →
      1 - eta ≤ ((Finset.Ico a (a + T)).filter
          (fun t => tv t ≤ eps)).card / T := by
  obtain ⟨T0, hT0⟩ := exists_nat_gt (1 / (δ * eps * eta))
  refine ⟨T0 + 1, fun a T hT => ?_⟩
  have hTpos : 0 < T := by omega
  have hfrac := good_fraction_window_ge hδ0 hδ1 htv0
    hstep htv heps (a := a) hTpos
  have hge : (T0 : ℝ) ≤ T := by
    have : T0 ≤ T := by omega
    exact_mod_cast this
  have hsmall : 1 / (δ * eps * T) ≤ eta := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < δ * eps * T)]
    have h1 : 1 / (δ * eps * eta) < T :=
      lt_of_lt_of_le hT0 hge
    have h2 : (1 : ℝ) < (δ * eps * eta) * T := by
      rw [div_lt_iff₀ (by positivity :
        (0 : ℝ) < δ * eps * eta)] at h1
      linarith [h1]
    have h3 : (δ * eps * eta) * T
        = eta * (δ * eps * T) := by ring
    rw [h3] at h2
    linarith [h2]
  linarith

end PhaseGuardWindow
