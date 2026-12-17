import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.DeRhinStretch

/-! # The ResidualBand block, named exactly: excursion or nontrivial cycle

`ResidualBand B = Residual4 B ∧ bandPair B = false` (TriplingForwardBandResidual), and
Collatz ⇔ StepOn ResidualBand (`collatz_iff_band_residual`). This file proves that a failed band
arm fails in exactly one of two ways:
* **Excursion**: the orbit exceeds `B^2` before ever reaching the wallet `K·y ≤ B` (`K = 196609`);
* **Trapped**: the whole orbit stays in `(B/K, B^2]` and is eventually periodic, so for `K ≤ B` it
  lies on a NONTRIVIAL cycle of `shortcutStep` (`trapped_ge_two`).
Hence `ResidualBand B` gives an excursion of some arm or a nontrivial cycle through an arm
(`residualBand_dichotomy`). Excluding nontrivial cycles in `(B/K, B^2]` would reduce the residual to
excursions alone (`residualBand_excursion_of_not_trapped`). The landed cycle bound
`DeRhin.cycle_min_site_bound_bridge` gives only `q > (B/(162K))^(1/15)` for the period of such a
cycle when `oddCount < qBr'` (`trapped_period_lower`), which pigeonhole (`q ≤ B^2`) does not
contradict: the cycle half is exactly a restriction of the open nontrivial-cycle step.

Part m-f3191c395625 ("name exactly what blocks it"); the excursion/cycle split was named by the
part's progress critic. -/

namespace CollatzConjecture.BandCycleDichotomy
open CollatzConjecture CollatzConjecture.TriplingForwardBandResidual Function
open CollatzConjecture.RepeatedStretchSites CollatzConjecture.SignedPrefixGate

theorem sc_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  split
  · rename_i hc
    first
    | omega
    | (rw [Nat.even_iff] at hc; omega)
    | (simp [Nat.even_iff] at hc; omega)
    | (simp at hc; omega)
  · omega

theorem sc_iter_pos {n : ℕ} (h : 0 < n) (m : ℕ) : 0 < shortcutStep^[m] n := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact sc_pos ih

/-- A failed band arm either exceeds `B^2` (strictly before any payment, every earlier iterate
unpaid and `≤ B^2`), or its whole orbit stays in `(B/K, B^2]` and is eventually periodic. -/
theorem band_fail_dichotomy (B x : ℕ) (hx : 0 < x) (h : forwardBand B (B^2) x = false) :
    (∃ j, B^2 < shortcutStep^[j] x ∧
      ∀ i < j, shortcutStep^[i] x ≤ B^2 ∧ B < 196609 * shortcutStep^[i] x) ∨
    (∃ p q, 0 < q ∧ shortcutStep^[q] (shortcutStep^[p] x) = shortcutStep^[p] x ∧
      ∀ i, shortcutStep^[i] x ≤ B^2 ∧ B < 196609 * shortcutStep^[i] x) := by
  classical
  have nv : ∀ j, ¬ visitsWallet B (B^2) shortcutStep x j := by
    intro j hj
    have := (forwardBand_iff B (B^2) x).mpr ⟨j, hj⟩
    rw [h] at this
    exact Bool.false_ne_true this
  have key : ∀ i, (∀ k ≤ i, shortcutStep^[k] x ≤ B^2) → B < 196609 * shortcutStep^[i] x := by
    intro i hle
    by_contra hc
    push_neg at hc
    exact nv i ⟨hle, (⟨sc_iter_pos hx i, hc⟩ : 0 < shortcutStep^[i] x ∧ 196609 * shortcutStep^[i] x ≤ B)⟩
  by_cases hex : ∃ j, B^2 < shortcutStep^[j] x
  · left
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
    have hle : ∀ k ≤ i, shortcutStep^[k] x ≤ B^2 := fun k hk => by
      have := Nat.find_min hex (show k < Nat.find hex by omega)
      omega
    exact ⟨hle i le_rfl, key i hle⟩
  · right
    push_neg at hex
    have hall : ∀ i, shortcutStep^[i] x ≤ B^2 ∧ B < 196609 * shortcutStep^[i] x :=
      fun i => ⟨hex i, key i (fun k _ => hex k)⟩
    let g : ℕ → Fin (B^2 + 1) := fun m => ⟨shortcutStep^[m] x, Nat.lt_succ_of_le (hex m)⟩
    obtain ⟨a, b, hab, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hval : shortcutStep^[a] x = shortcutStep^[b] x := congrArg Fin.val hg
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨a, b - a, by omega, ?_, hall⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hval]
    · refine ⟨b, a - b, by omega, ?_, hall⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hval]

/-- Excursion arm: exceeds `B^2` before paying. -/
def Excursion (B x : ℕ) : Prop :=
  ∃ j, B^2 < shortcutStep^[j] x ∧
    ∀ i < j, shortcutStep^[i] x ≤ B^2 ∧ B < 196609 * shortcutStep^[i] x

/-- Cycle-trapped arm: whole orbit in `(B/K, B^2]`, eventually periodic. -/
def Trapped (B x : ℕ) : Prop :=
  ∃ p q, 0 < q ∧ shortcutStep^[q] (shortcutStep^[p] x) = shortcutStep^[p] x ∧
    ∀ i, shortcutStep^[i] x ≤ B^2 ∧ B < 196609 * shortcutStep^[i] x

/-- Trapped orbits avoid `1` once `K ≤ B`, so the cycle is nontrivial (no element `≤ 1`). -/
theorem trapped_ge_two {B x : ℕ} (hB : 196609 ≤ B) (h : Trapped B x) (i : ℕ) :
    2 ≤ shortcutStep^[i] x := by
  obtain ⟨-, -, -, -, hall⟩ := h
  have := (hall i).2
  omega

/-- `ResidualBand B` splits: some arm is an excursion or some arm is cycle-trapped. -/
theorem residualBand_dichotomy (B : ℕ) (hB : 0 < B) (hR : ResidualBand B) :
    (Excursion B B ∨ Excursion B (9*B-1)) ∨ (Trapped B B ∨ Trapped B (9*B-1)) := by
  have hp : bandPair B = false := hR.2
  unfold bandPair at hp
  rcases Bool.and_eq_false_iff.mp hp with h | h
  · rcases band_fail_dichotomy B B hB h with e | c
    · exact Or.inl (Or.inl e)
    · exact Or.inr (Or.inl c)
  · rcases band_fail_dichotomy B (9*B-1) (by omega) h with e | c
    · exact Or.inl (Or.inr e)
    · exact Or.inr (Or.inr c)

/-- Hence: if no arm of `B` is cycle-trapped, `ResidualBand B` forces an excursion. -/
theorem residualBand_excursion_of_not_trapped (B : ℕ) (hB : 0 < B) (hR : ResidualBand B)
    (hc : ¬ Trapped B B ∧ ¬ Trapped B (9*B-1)) :
    Excursion B B ∨ Excursion B (9*B-1) := by
  rcases residualBand_dichotomy B hB hR with e | c
  · exact e
  · rcases c with c | c
    · exact absurd c hc.1
    · exact absurd c hc.2

/-- Landed-cycle input (bridge range only): a trapped cycle of shortcut period `q` with
`oddCount < qBr'` forces `B < K * 162 * q^15`, i.e. `q > (B/(162K))^(1/15)`. Not a contradiction:
pigeonhole only gives `q ≤ B^2`. -/
theorem trapped_period_lower {B x : ℕ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q)
    (hcyc : shortcutStep^[q] (shortcutStep^[p] x) = shortcutStep^[p] x)
    (hall : ∀ i, shortcutStep^[i] x ≤ B^2 ∧ B < 196609 * shortcutStep^[i] x)
    (hk : 3 ^ oddCount q (shortcutStep^[p] x) < 2 ^ q)
    (hkq : oddCount q (shortcutStep^[p] x) < Logs23.qBr') :
    B < 196609 * (162 * q ^ 15) := by
  obtain ⟨n, -, hn⟩ := DeRhin.cycle_min_site_bound_bridge _ q hq (sc_iter_pos hx p) hcyc hk hkq
  have h1 := (hall (n + p)).2
  rw [Function.iterate_add_apply] at h1
  have h2 : 196609 * shortcutStep^[n] (shortcutStep^[p] x) ≤ 196609 * (162 * q ^ 15) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end CollatzConjecture.BandCycleDichotomy
