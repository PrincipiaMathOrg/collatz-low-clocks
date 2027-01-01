import Mathlib

/-!
# S46 affordable-iff-left arithmetic helpers (supporting lean-d2ccb7daa54d)

The definitions `A`, `B`, `left`, `right`, `turn` restate `Collatz.Ledger.PowerCofactorJoins`
verbatim (same formulas); this file does not import that module. It provides the pure
arithmetic helpers behind `U.affordable_iff_left` (lean-d2ccb7daa54d): `left_ne_right`,
`left_eq_turn_iff` / `left_eq_turn_forces_dvd_four`, `A_lt_m`, the injectivity lemmas, and an
abstract packaging `abstract_affordable_iff_left` whose structural inputs (pinned forward
direction, affordable backward direction, First field, failed join) are explicit hypotheses.

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace S46AffordableLeftHelpers

def A (v : ℕ) : ℕ := 2 ^ 40 * v - 1
def B (v : ℕ) : ℕ := 2 ^ 63 * v - 5
def left (u : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * u - 7)
def right (u : ℕ) : ℕ := 7570 + 294912 * (2 ^ 65 * u - 3)
def turn (u : ℕ) : ℕ := 7570 + 294912 * (2 ^ 63 * (9 * u) - 7)

theorem left_ne_right {v w : ℕ} (hv : 0 < v) (hw : 0 < w) : left v ≠ right w := by
  unfold left right; norm_num; omega

theorem right_ne_left {v w : ℕ} (hv : 0 < v) (hw : 0 < w) : right w ≠ left v :=
  (left_ne_right hv hw).symm

theorem left_eq_turn_iff {v w : ℕ} (hv : 0 < v) (hw : 0 < w) :
    left v = turn w ↔ 4 * v = 9 * w := by
  unfold left turn
  have h65 : (2 : ℕ) ^ 65 = 4 * 2 ^ 63 := by ring
  rw [h65]
  constructor
  · intro h
    have h63 : 0 < (2 : ℕ) ^ 63 := by positivity
    omega
  · intro h
    congr 2
    rw [show 4 * 2 ^ 63 * v = 2 ^ 63 * (4 * v) by ring, h]

theorem left_eq_turn_forces_dvd_four {v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (h : left v = turn w) : 4 ∣ w := by
  have heq := (left_eq_turn_iff hv hw).mp h
  omega

theorem turn_ne_left_of_not_dvd_four {v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (h4 : ¬ 4 ∣ w) : turn w ≠ left v := by
  intro heq
  exact h4 (left_eq_turn_forces_dvd_four hv hw heq.symm)

theorem A_pos {v : ℕ} (hv : 0 < v) : 0 < A v := by
  unfold A; norm_num; omega

theorem A_lt_m {v m : ℕ} (hv : 0 < v) (h : 2 ^ 40 * v ≤ m) : A v < m := by
  unfold A; norm_num at h ⊢; omega

theorem left_injective {v w : ℕ} (hv : 0 < v) (hw : 0 < w) (h : left v = left w) : v = w := by
  unfold left at h; norm_num at h; omega

theorem right_injective {v w : ℕ} (hv : 0 < v) (hw : 0 < w) (h : right v = right w) : v = w := by
  unfold right at h; norm_num at h; omega

theorem turn_injective {v w : ℕ} (hv : 0 < v) (hw : 0 < w) (h : turn v = turn w) : v = w := by
  unfold turn at h; norm_num at h; omega

/-- Abstract packaging of the `U.affordable_iff_left` logic once `PowerPairedGapSite` loads. -/
theorem abstract_affordable_iff_left
    {d m : ℕ} {Aff : Prop} {P : ℕ → Prop}
    (hfail : ¬ (∀ v, 0 < v → d = left v → (P (B v) ↔ P (A v))))
    (hfirst : ∀ y, 0 < y → y < m → P y)
    (hpinned_fwd : Aff → ∃ q, 0 < q ∧ d = left q ∧ 2 ^ 40 * q ≤ m)
    (hpinned_bwd : ∀ v, 0 < v → 2 ^ 40 * v ≤ m → (∀ w, 0 < w → d = right w → ¬ P (B v)) →
      ¬ P (B v) → Aff) :
    Aff ↔ ∃ v, 0 < v ∧ d = left v ∧ 2 ^ 40 * v ≤ m := by
  constructor
  · exact hpinned_fwd
  · rintro ⟨v, hv, hd, hm⟩
    have hnotB : ¬ P (B v) := by
      intro hB
      have hA : P (A v) := hfirst (A v) (A_pos hv) (A_lt_m hv hm)
      have hv_iff : P (B v) ↔ P (A v) := ⟨fun _ => hA, fun _ => hB⟩
      have : ∀ v', 0 < v' → d = left v' → (P (B v') ↔ P (A v')) := by
        intro v' hv' hd'
        have hvv' : v = v' := left_injective hv hv' (hd.symm.trans hd')
        subst hvv'
        exact hv_iff
      exact hfail this
    exact hpinned_bwd v hv hm
      (fun w hw hr => (left_ne_right hv hw (hd.symm.trans hr)).elim) hnotB

end S46AffordableLeftHelpers
