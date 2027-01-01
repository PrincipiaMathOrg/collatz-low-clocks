import Collatz.Community.Ledger.Paper206Prefix

/-! Uniform algebraic verification of Gu's Lemma4.1 (Zenodo25217463).
Gu owns the inequality and its use in the auxiliary-polynomial argument.
This proof uses Mathlib's logarithm series bound and one positive quartic
identity, with no sampling, subdivision, cycle or convergence assumption.
GPT-6.1-Sol. This is one supporting lemma, not the complete170 proof. -/
namespace CollatzConjecture.Gu170LogEnvelope
open Finset
noncomputable section
set_option maxHeartbeats 4000000

theorem quartic_nonneg (t : ℝ) :
    0 ≤ (2910269/146242500:ℝ) - (577/2500:ℝ)*t +
      (2/3:ℝ)*t^2 + (9/100:ℝ)*t^4 := by
  have h : (2910269/146242500:ℝ) - (577/2500:ℝ)*t +
      (2/3:ℝ)*t^2 + (9/100:ℝ)*t^4 =
      (1180020147048301/292485000000000000000:ℝ) +
      (2/3:ℝ)*(t-17177349/100000000)^2 +
      (9/100:ℝ)*(t-17/100)^2*((t+17/100)^2+2*(17/100:ℝ)^2) := by ring
  rw [h]
  positivity

theorem allowance {t : ℝ} (h0 : 0≤t) (ht : t≤23/100) :
    1-(2/3:ℝ)*t^2-(2/15:ℝ)*t^4+(4/5:ℝ)*t^6 ≤
      1+(2910269/146242500:ℝ)-(577/2500:ℝ)*t := by
  have h2 : t^2≤(529/10000:ℝ) := by nlinarith
  have h4 : 0≤t^4 := by positivity
  have hm := mul_le_mul_of_nonneg_right h2 h4
  have hp := quartic_nonneg t
  nlinarith

theorem log_ratio {t C : ℝ} (h0 : 0≤t) (ht : t≤23/100)
    (hC : (2910269/146242500:ℝ)≤C) :
    Real.log ((1+t)/(1-t)) ≤
      2*t/(1-t^2)*(1+C-(577/2500:ℝ)*t) := by
  have ht1 : t<1 := by linarith
  have hd : 0<1-t^2 := by nlinarith
  have hb := Real.log_div_le_sum_range_add h0 ht1 3
  norm_num [Finset.sum_range_succ] at hb
  have he : 2*(t+t^3/3+t^5/5+t^7/(1-t^2)) =
      2*t/(1-t^2)*(1-(2/3:ℝ)*t^2-(2/15:ℝ)*t^4+(4/5:ℝ)*t^6) := by
    field_simp
    ring
  calc
    _ ≤ 2*(t+t^3/3+t^5/5+t^7/(1-t^2)) := by linarith
    _ = _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left ((allowance h0 ht).trans (by linarith))
      (by positivity)

/-- The exact coefficient β=0.2308 works uniformly throughout the stated
parameter range, which contains log₂3. No critical-point evaluation is used. -/
theorem log_envelope {d q : ℝ} (hd : 1<d) (hdu : d≤158497/100000)
    (hq : 0≤q) (hq1 : q≤1) :
    Real.log (1+(d-1)*q) ≤
      (577/2500:ℝ)*(q+d*q/(1+(d-1)*q)) := by
  let x : ℝ := 1+(d-1)*q
  let t : ℝ := (x-1)/(x+1)
  let C : ℝ := (577/2500:ℝ)*(1+d)/(d-1)-1
  have hx : 1≤x := by dsimp [x]; nlinarith
  have hxd : x≤d := by dsimp [x]; nlinarith
  have hxpos : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have ht0 : 0≤t := by dsimp [t]; positivity
  have htup : t≤23/100 := by
    dsimp [t]
    apply (div_le_iff₀ hx1).2
    nlinarith
  have hC : (2910269/146242500:ℝ)≤C := by
    dsimp [C]
    rw [le_sub_iff_add_le,le_div_iff₀ (by linarith : 0<d-1)]
    nlinarith
  have ht1 : t<1 := by linarith
  have heq : (1+t)/(1-t)=x := by
    dsimp [t]
    field_simp
    ring
  have hh := log_ratio ht0 htup hC
  rw [heq] at hh
  have he : 2*t/(1-t^2)*(1+C-(577/2500:ℝ)*t) =
      (577/2500:ℝ)*(q+d*q/x) := by
    have hd0 : d-1≠0 := by linarith
    have hden : 1-((x-1)/(x+1))^2=4*x/(x+1)^2 := by
      field_simp
      ring
    dsimp only [t,C]
    rw [hden]
    field_simp [hxpos.ne',hx1.ne',hd0]
    dsimp only [x]
    ring
  exact hh.trans_eq he

/-- Gu, Lemma4.1, with δ=log₂3 supplied by the existing checked enclosure. -/
theorem gu_lemma_4_1 (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    Real.log (1+(HercherFloor.delta-1)*q) ≤
      (577/2500:ℝ)*(q+HercherFloor.delta*q/(1+(HercherFloor.delta-1)*q)) := by
  have hb := HercherFloor.delta_bounds
  have hlo : (1:ℝ)<(HercherFloor.deltaLo:ℝ) := by
    norm_num [HercherFloor.deltaLo]
  have hhi : (HercherFloor.deltaHi:ℝ)≤(158497/100000:ℝ) := by
    norm_num [HercherFloor.deltaHi]
  exact log_envelope (hlo.trans_le hb.1) (hb.2.trans hhi) hq hq1

#print axioms quartic_nonneg
#print axioms allowance
#print axioms log_ratio
#print axioms log_envelope
#print axioms gu_lemma_4_1
end
end CollatzConjecture.Gu170LogEnvelope
