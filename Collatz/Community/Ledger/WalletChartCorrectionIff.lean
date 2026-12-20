import Collatz.Community.Ledger.WalletFaultReciprocals
namespace CollatzConjecture.WalletChartCorrectionIff
open WalletFaultReciprocals (corrected)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem log_fee {c:ℕ} (hc:0<c) (n:ℕ):
    Real.log (corrected c n)=Real.log (c:ℝ)+∑ i ∈ Finset.range n,shortcutLogCorrection (T^[i] c):=by
  have st:0<(T^[n] c:ℝ):=by exact_mod_cast WalletFaultReciprocals.positive hc n
  have id:=log_shortcutIterate_eq_parityDrift_add_correction hc n
  rw [shortcutParityDrift,shortcutSlope_eq_three_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at id
  unfold corrected
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  linarith

theorem iff_harmonic {c:ℕ} (hc:0<c):
    (∃M:ℝ,∀n,corrected c n≤M) ↔ Summable (fun i:ℕ=>1/(T^[i] c:ℝ)):=by
  constructor
  · rintro ⟨M,upper⟩;exact WalletFaultReciprocals.summable hc upper
  · intro h
    obtain ⟨K,cap⟩:=shortcutCorrection_bounded_of_summable_reciprocals hc h
    refine ⟨Real.exp (Real.log (c:ℝ)+K),fun n=>?_⟩
    have pos:0<corrected c n:=(Nat.cast_pos.mpr hc).trans_le (WalletFaultReciprocals.lower c n)
    rw [←Real.exp_log pos]
    apply Real.exp_le_exp.mpr
    rw [log_fee hc]
    linarith [cap n]

#print axioms iff_harmonic
end CollatzConjecture.WalletChartCorrectionIff
