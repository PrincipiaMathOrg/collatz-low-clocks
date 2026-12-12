import Collatz.Community.Ledger.ThreeRowDenseMergers

namespace CollatzConjecture.ThreeProfilePaidRays

open Function

/-- A single clock merges both physical callback arms at every index in the ray. -/
def PaidRay (W b d r e s t : ℕ) : Prop :=
  ∀ n : ℕ,
    let k := 2 ^ d * (2 ^ e * n + s) + r
    let B := W * k + b
    (shortcutStep^[t]) B = (shortcutStep^[t]) (9 * B - 1)

private theorem label_iterate {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) (t x : ℕ) :
    P x ↔ P ((shortcutStep^[t]) x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply']
    apply ih.trans
    rcases Nat.eq_zero_or_pos ((shortcutStep^[t]) x) with h | h
    · simp [h, shortcutStep]
    · exact hp _ h

/-- Each ordinary merger on a paid ray supplies the callback for every
positively shortcut-invariant label. -/
theorem PaidRay.callback {W b d r e s t : ℕ} (paid : PaidRay W b d r e s t)
    {P : ℕ → Prop} (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) (n : ℕ) :
    let k := 2 ^ d * (2 ^ e * n + s) + r
    let B := W * k + b
    P B ↔ P (9 * B - 1) := by
  dsimp only [PaidRay] at paid ⊢
  exact (label_iterate hp t _).trans ((Iff.of_eq (congrArg P (paid n))).trans
    (label_iterate hp t _).symm)

private theorem physical (j b d r : ℕ) (hb : 0 < b) (hu : b % 3 ≠ 0) :
    ∃ e s t : ℕ, PaidRay (2 ^ j * 9) b d r e s t := by
  let W := 2 ^ j * 9
  have hp : 0 < W * r + b := by omega
  have hunit : ¬3 ∣ W * r + b := by
    have hmul : 3 ∣ W * r := ⟨2 ^ j * 3 * r, by dsimp [W]; ring⟩
    intro h
    exact hu (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_right hmul).mpr h))
  obtain ⟨e, s, t, ht⟩ := ThreeRowDenseMergers.dense (j + d) 9 (W * r + b)
    (by decide) hp hunit
  refine ⟨e, s, t, fun n => ?_⟩
  have h : W * (2 ^ d * (2 ^ e * n + s) + r) + b =
      2 ^ (j + d) * 9 * (2 ^ e * n + s) + (W * r + b) := by
    dsimp [W]
    rw [pow_add]
    ring
  change (shortcutStep^[t]) (W * (2 ^ d * (2 ^ e * n + s) + r) + b) = _
  rw [h]
  exact ht n

/-- Row 224 inside the dyadic prefix `k = 2^d*m+r`. -/
theorem row224 (d r : ℕ) : ∃ e s t : ℕ, PaidRay 288 244 d r e s t :=
  physical 5 244 d r (by decide) (by decide)

/-- Row 303 inside the dyadic prefix `k = 2^d*m+r`. -/
theorem row303 (d r : ℕ) : ∃ e s t : ℕ, PaidRay 144 91 d r e s t :=
  physical 4 91 d r (by decide) (by decide)

/-- Row 314 inside the dyadic prefix `k = 2^d*m+r`. -/
theorem row314 (d r : ℕ) : ∃ e s t : ℕ, PaidRay 288 82 d r e s t :=
  physical 5 82 d r (by decide) (by decide)

end CollatzConjecture.ThreeProfilePaidRays
