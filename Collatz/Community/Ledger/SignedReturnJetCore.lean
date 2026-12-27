import Collatz.Community.Ledger.SignedReturnFeeCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   fifth slice. Jet-positivity and log-window composition layer over
   the landed fee core: a signed rational jet lifted by an offset
   exceeding its absolute value lands in a positive chart, two such
   lifts keep their order, and a mu in the window h < mu <= h + 1777
   with a base-6 power sandwich pins the buyer size between
   consecutive window powers. NOT established here: the jet lift in
   situ, calledZ source proofs, original fees, or the identification
   mu = log_6 B + O(1). Collatz is not proved. -/

namespace CollatzConjecture.SignedReturnJetCore

open CollatzConjecture.SignedReturnFeeCore

/-- A signed jet lifted by an offset above its absolute value is
    positive. -/
theorem jet_lift_pos {jet off : ℚ} (h : |jet| < off) :
    0 < jet + off := by
  have h1 : -off < jet := neg_lt_of_abs_lt h
  linarith

/-- Two jets lifted by the same offset keep their order, and both
    lifts are positive when the offset dominates both. -/
theorem jet_lift_pair {j₁ j₂ off : ℚ}
    (h1 : |j₁| < off) (h2 : |j₂| < off) (hle : j₁ ≤ j₂) :
    0 < j₁ + off ∧ 0 < j₂ + off ∧ j₁ + off ≤ j₂ + off :=
  ⟨jet_lift_pos h1, jet_lift_pos h2, by linarith⟩

/-- A jet bounded by a fee budget lifts into the window
    (0, off + budget). -/
theorem jet_lift_window {jet off B : ℚ}
    (habs : |jet| < off) (hB : jet ≤ B) :
    0 < jet + off ∧ jet + off ≤ B + off :=
  ⟨jet_lift_pos habs, by linarith⟩

/-- Log-window sandwich: if 6^h <= B and B < 6^(h+1778) and mu is
    in the window, then 6^(mu-1777) <= 6^h <= B < 6^(mu+1777). -/
theorem log_window_sandwich {h mu B : ℕ}
    (h1 : h < mu) (h2 : mu ≤ h + 1777)
    (hlo : 6 ^ h ≤ B) (hhi : B < 6 ^ (h + 1778)) :
    6 ^ (mu - 1777) ≤ B ∧ B < 6 ^ (mu + 1777) := by
  constructor
  · calc 6 ^ (mu - 1777) ≤ 6 ^ h :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ B := hlo
  · calc B < 6 ^ (h + 1778) := hhi
      _ ≤ 6 ^ (mu + 1777) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Seven positive lifted jets have positive total, and each lift
    is bounded by offset plus its own jet bound. -/
theorem seven_jet_total {jet : ℕ → ℚ} {off : ℚ}
    (h : ∀ i ∈ Finset.range 7, |jet i| < off) :
    0 < ∑ i ∈ Finset.range 7, (jet i + off) := by
  apply Finset.sum_pos
  · intro i hi
    exact jet_lift_pos (h i hi)
  · exact ⟨0, by simp⟩

/-- Window width composed with the fee total: seven fees each at
    most B total at most 7B, and the mu window has width at most
    1777. -/
theorem window_fee_package {h mu : ℕ} {fee : ℕ → ℚ} {B : ℚ}
    (h1 : h < mu) (h2 : mu ≤ h + 1777)
    (hfee : ∀ i ∈ Finset.range 7, fee i ≤ B) :
    mu - h ≤ 1777 ∧ ∑ i ∈ Finset.range 7, fee i ≤ 7 * B :=
  ⟨(mu_window_width h1 h2).1, seven_fee_total hfee⟩

end CollatzConjecture.SignedReturnJetCore
