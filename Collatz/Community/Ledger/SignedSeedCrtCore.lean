import Collatz.Community.Ledger.LeastGateStockCore

/- Signed seed fixed small CRT cofactor (lean-3df49b84d0fd), staged core.
   NOT established: signed seed instantiation, donor ratio/margin
   verification, or the Source guard. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SignedSeedCrtCore

/-- CRT: coprime moduli admit a simultaneous residue solution; the
    cofactor class is fixed once the seed residues are fixed. -/
theorem crt_exists {m n : ℕ} (h : Nat.Coprime m n) (a b : ℕ) :
    ∃ x : ℕ, x % m = a % m ∧ x % n = b % n := by
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder h a b
  exact ⟨x, hx1, hx2⟩

/-- Wallet margin at height H ≥ 4m: a per-unit margin δ > 0 gives total
    margin at least 4m δ. -/
theorem margin_ge {H m : ℕ} {δ : ℚ} (hH : 4 * m ≤ H) (hδ : 0 ≤ δ) :
    4 * m * δ ≤ H * δ := by
    have : (4 * m : ℚ) ≤ H := by exact_mod_cast hH
    nlinarith [this, hδ]

/-- Slope sign dichotomy: a cycle slope σ ≠ 1 is either contracting
    (σ < 1) or expanding (σ > 1); the negative-cycle case is σ > 1. -/
theorem slope_dichotomy {σ : ℚ} (h : σ ≠ 1) : σ < 1 ∨ 1 < σ :=
  lt_or_gt_of_ne h

/-- No common contraction: if one family expands (σ > 1) no single
    contraction factor ρ < 1 bounds both it and a contracting family
    from above in the sense ρ ≥ σ. -/
theorem no_common_contraction {σ ρ : ℚ} (hσ : 1 < σ) (hρ : ρ < 1) :
    ¬ σ ≤ ρ := by linarith

/-- Donor ratio decay: (2/3)^s is strictly decreasing in s and below 1
    for s ≥ 1. -/
theorem donor_ratio_lt_one {s : ℕ} (hs : 1 ≤ s) :
    ((2 : ℚ) / 3) ^ s < 1 := by
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  omega

theorem donor_ratio_antitone {s t : ℕ} (h : s ≤ t) :
    ((2 : ℚ) / 3) ^ t ≤ ((2 : ℚ) / 3) ^ s := by
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Cofinal purchase interface, abstract: if at every height H ≥ 4m a
    purchase exists, then purchases exist at arbitrarily large heights. -/
theorem cofinal_of_eventual {P : ℕ → Prop} {m : ℕ}
    (h : ∀ H, 4 * m ≤ H → P H) : ∀ N, ∃ H ≥ N, P H := by
  intro N
  exact ⟨max N (4 * m), le_max_left _ _, h _ (le_max_right _ _)⟩

end CollatzConjecture.SignedSeedCrtCore
