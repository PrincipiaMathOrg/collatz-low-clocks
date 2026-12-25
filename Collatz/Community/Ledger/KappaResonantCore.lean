import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Kappa hyperuniform resonant identity: arithmetic core.
   Part lean-76c14cd6aa15.  The exact kappa, Fourier mode,
   count-steering and Row314 identification are explicit
   hypotheses; this file proves the finite resonant-mean
   arithmetic such an identity uses: a resonant mode whose
   per-term contributions cancel in pairs has zero total,
   and a hyperuniform (sublinear) variance bound transports
   under enlarging the window. -/

namespace KappaResonantCore

/-- Pair cancellation: contributions `a` and `-a` sum to zero. -/
theorem pair_cancel (a : Int) : a + (-a) = 0 := by omega

/-- Resonant mean cleared of denominators: if `n` times the
    mean equals a pair-cancelled total, the mean numerator
    is zero whenever the total is. -/
theorem resonant_mean_zero {total meanNum : Int}
    (h : meanNum = total) (ht : total = 0) : meanNum = 0 := by
  omega

/-- Hyperuniform transport: a variance bound at window `w`
    with rate `k` transports to any larger window bound. -/
theorem hyperuniform_transport {var w w' k : Nat}
    (h : var ≤ k * w) (hw : w ≤ w') : var ≤ k * w' :=
  Nat.le_trans h (Nat.mul_le_mul_left k hw)

/-- Resonant modes are exactly the zero-frequency modes in
    cleared form: frequency `f` resonant mod `n` iff the
    remainder vanishes (definitionally the hypothesis). -/
theorem resonant_iff {f n : Nat} (hn : 0 < n) :
    f % n = 0 ↔ ∃ q, f = n * q := by
  constructor
  · intro h
    exact ⟨f / n, by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]⟩
  · rintro ⟨q, rfl⟩
    exact Nat.mul_mod_right n q

/-- Assembly with kappa definition, Fourier mode, count
    steering and Row314 identification explicit. -/
theorem package
    (kappaDef fourierMode countSteering row314 : Prop)
    (hk : kappaDef) (hf : fourierMode)
    (hc : countSteering) (hr : row314) :
    kappaDef ∧ fourierMode ∧ countSteering ∧ row314 ∧
      (∀ a : Int, a + (-a) = 0) :=
  ⟨hk, hf, hc, hr, pair_cancel⟩

end KappaResonantCore
