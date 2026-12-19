import Collatz.Community.Ledger.Paper206Prefix

/-! Scalar comparison for importing the existing original Fine envelope.
All Fine arithmetic, forest, prime, chart and physical authors retain credit.
This proves only the exact scalar/height-interface implication; it does not
prove the Fine premise or its two published prime estimates. GPT-6.1-Sol. -/
namespace CollatzConjecture.Rise170GrowthRateAdapter
open HeavyCyclic ActualTrueTrough
noncomputable section

theorem fine_scalar {n : ℕ} (hn : 1≤n) :
    (1226474040309/1099511627776:ℝ)*(142089/100000:ℝ)^n ≤
      (11/10:ℝ)*(13/9:ℝ)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp : (0:ℝ)≤(142089/100000:ℝ)^k := by positivity
  have hc : (1226474040309/1099511627776:ℝ)*(142089/100000:ℝ) ≤
      (11/10:ℝ)*(13/9:ℝ) := by norm_num
  have hm : (142089/100000:ℝ)^k ≤ (13/9:ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc
    _ = ((1226474040309/1099511627776:ℝ)*(142089/100000:ℝ))*
        (142089/100000:ℝ)^k := by rw [pow_add,pow_one];ring
    _ ≤ ((11/10:ℝ)*(13/9:ℝ))*(142089/100000:ℝ)^k :=
      mul_le_mul_of_nonneg_right hc hp
    _ ≤ ((11/10:ℝ)*(13/9:ℝ))*(13/9:ℝ)^k :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [pow_add,pow_one];ring

def FineEnvelope (w : List ℕ) [NeZero (heavy w).card] : Prop :=
  ∀ (s : Fin (heavy w).card) (a : ℕ → ℕ), ActualLastLowTrough.TroughIndices w s a →
    ∀ b r, b≤r →
      (∀ k,b≤k → k≤r → (500000000:ℝ)≤height w s (a k)) →
      height w s (a r)≤(1226474040309/1099511627776:ℝ)*
        (142089/100000:ℝ)^(r-b)*height w s (a b)

theorem growth_of_fine (w : List ℕ) [NeZero (heavy w).card]
    (hd : 0<cycleDenominator w) (hf : FineEnvelope w) : Paper206Prefix.Growth w := by
  intro s a ht b r hbr hh
  have hb0 : 0≤height w s (a b) := by
    have h := hh b (le_refl b) hbr
    norm_num [Uniform169.H] at h ⊢
    linarith
  by_cases heq : b=r
  · subst r
    norm_num [Uniform169.osc]
    linarith
  · have hn : 1≤r-b := by omega
    have h := hf s a ht b r hbr (by
      intro k hb hk
      have h := hh k hb hk
      norm_num [Uniform169.H] at h ⊢
      linarith)
    have hscale := mul_le_mul_of_nonneg_right (fine_scalar hn) hb0
    exact h.trans (by simpa only [Uniform169.osc,Uniform169.mu] using hscale)

#print axioms fine_scalar
#print axioms growth_of_fine
end
end CollatzConjecture.Rise170GrowthRateAdapter
