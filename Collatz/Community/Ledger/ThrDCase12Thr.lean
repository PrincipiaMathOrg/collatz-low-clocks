import Mathlib
import Collatz.Community.Ledger.ThrDStage23
import Collatz.Community.Ledger.ThrDCase12
import Collatz.Community.Ledger.ThrDThrLower
import Collatz.Community.Ledger.ThrDScaling

/-! [lean-c] Stage 27 draft for lean-18a4a177c455: cases (i)/(ii)
below the normalized extremal threshold.  Stage 19 gives
AN < 5/24, stage 23 gives 5/24 <= R z for 2 < z <= 3, and
stage 18 gives R z below the normalized threshold
min ((2z+1/2)/(8z-e1)) ((5/2)/(4z-e2)).  Hence AN is below
that threshold; with stage 26 scaling, AN/scale <= thr when
thr = thrN/scale and AN <= thrN.  Identification of AN, z,
e1, e2, scale with the (s,a,delta,D) parameters is a later
stage, NOT claimed here. -/

namespace CollatzConjecture.ThrDCase12Thr

open CollatzConjecture.ThrDNormalizedBounds
open CollatzConjecture.ThrDCase12
open CollatzConjecture.ThrDThrLower
open CollatzConjecture.ThrDScaling

theorem case_i_lt_normalized_thr {AN A0 eps z e1 e2 : ℝ}
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ (1 / 2) * (9 / 32)) (heps : eps ≤ 17 / 1024)
    (hz1 : 2 < z) (hz2 : z ≤ 3)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z) :
    AN < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) := by
  have h1 : AN < 5 / 24 := case_i_lt hAN hA0 hA heps
  have h2 : (5 : ℝ) / 24 ≤ R z := (R_bounds hz1 hz2).1
  have hz : (0 : ℝ) < z := by linarith
  have h3 := R_lt_normalized_thr hz he1 hd1 he2 hd2
  linarith

theorem case_ii_lt_normalized_thr {AN A0 eps z e1 e2 : ℝ}
    (hAN : AN ≤ A0 / (1 - eps)) (hA0 : 0 ≤ A0)
    (hA : A0 ≤ 43 / 256) (heps : eps ≤ 17 / 512)
    (hz1 : 2 < z) (hz2 : z ≤ 3)
    (he1 : 0 < e1) (hd1 : e1 < 8 * z) (he2 : 0 < e2) (hd2 : e2 < 4 * z) :
    AN < min ((2 * z + 1 / 2) / (8 * z - e1)) ((5 / 2) / (4 * z - e2)) := by
  have h1 : AN < 5 / 24 := case_ii_lt hAN hA0 hA heps
  have h2 : (5 : ℝ) / 24 ≤ R z := (R_bounds hz1 hz2).1
  have hz : (0 : ℝ) < z := by linarith
  have h3 := R_lt_normalized_thr hz he1 hd1 he2 hd2
  linarith

/-- Scaled form feeding the dispatch hcase: a normalized bound
at most thrN gives min cA cM <= thr when cA = AN/scale. -/
theorem min_le_thr_of_case_bound {cA cM thr AN thrN scale : ℝ}
    (hscale : 0 < scale) (hcA : cA = AN / scale)
    (hthr : thr = thrN / scale) (h : AN ≤ thrN) :
    min cA cM ≤ thr :=
  min_le_thr_of_normalized hscale hcA hthr h

end CollatzConjecture.ThrDCase12Thr
