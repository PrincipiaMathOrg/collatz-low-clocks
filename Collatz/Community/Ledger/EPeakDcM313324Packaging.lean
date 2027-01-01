import Mathlib
import Collatz.Community.Ledger.EPeakDcM301312Packaging

/- Abstract packaging for E_peak dc m = 313..324.
   Source: thinking-e dc m313..324 FULL package, note n-e9f4e9509a
   (scripts audit/verify_thinking_e_epeak_dc_*_m313_324.py ALL PASS:
   s_cont 855,857,860,863,866,868,871,874,876,879,882,885;
   min eps314 = 0.00211539; corner leaves 156; dy_tail worst
   0.76897558 at m314; dy_gap leaves 15408, worst 0.99959060 at
   m321; G-monotone leaves 5463 + 5561 = 11024; tailR <= 0.025132
   at m314). Auditor-d n-aac6701c21: SOUND conditional paper,
   identification imports GAP explicit, eps list partial.
   This file packages those finite-check conclusions abstractly:
   the corner/G-monotone/dy finite checks and the concrete
   identification U = dc/scale are explicit hypotheses of
   DcPackage313324, NOT proved here. One definition, coordinated
   with landed EPeakDcM301312Packaging (m301..312); no duplication.
   Abstract-conditional only: Q(B), ChartAsk and both Row314
   callbacks are NOT established; Collatz is not proved. -/

namespace EPeakDcM313324Packaging

/-- Onset table s_cont(m) for m = 313..324 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 313 => 855
  | 314 => 857
  | 315 => 860
  | 316 => 863
  | 317 => 866
  | 318 => 868
  | 319 => 871
  | 320 => 874
  | 321 => 876
  | 322 => 879
  | 323 => 882
  | 324 => 885
  | _ => 0

theorem sCont_table :
    sCont 313 = 855 ∧ sCont 314 = 857 ∧ sCont 315 = 860 ∧
    sCont 316 = 863 ∧ sCont 317 = 866 ∧ sCont 318 = 868 ∧
    sCont 319 = 871 ∧ sCont 320 = 874 ∧ sCont 321 = 876 ∧
    sCont 322 = 879 ∧ sCont 323 = 882 ∧ sCont 324 = 885 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 313 ≤ m) (hm' : m ≤ 324) :
    855 ≤ sCont m ∧ sCont m ≤ 885 ∧ m + 1 < sCont m := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 313 ≤ m) (hn : n ≤ 324) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 324 := by omega
  have hn' : 313 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Corner-flip windows `s_cont - 12 .. s_cont - 1`, m = 313..324. -/
theorem window_values :
    (sCont 313 - 12, sCont 313 - 1) = (843, 854) ∧
    (sCont 314 - 12, sCont 314 - 1) = (845, 856) ∧
    (sCont 315 - 12, sCont 315 - 1) = (848, 859) ∧
    (sCont 316 - 12, sCont 316 - 1) = (851, 862) ∧
    (sCont 317 - 12, sCont 317 - 1) = (854, 865) ∧
    (sCont 318 - 12, sCont 318 - 1) = (856, 867) ∧
    (sCont 319 - 12, sCont 319 - 1) = (859, 870) ∧
    (sCont 320 - 12, sCont 320 - 1) = (862, 873) ∧
    (sCont 321 - 12, sCont 321 - 1) = (864, 875) ∧
    (sCont 322 - 12, sCont 322 - 1) = (867, 878) ∧
    (sCont 323 - 12, sCont 323 - 1) = (870, 881) ∧
    (sCont 324 - 12, sCont 324 - 1) = (873, 884) := by
  decide

/-- Exact numeric margins from n-e9f4e9509a: minimum
eps314 = 0.00211539 pinned between 211/100000 and 2116/1000000,
dy_gap worst 0.99959060 < 1, dy_tail worst 0.76897558 < 0.78,
tailR <= 0.025132 < 0.026, G leaves 5463 + 5561 = 11024. -/
theorem numeric_margins :
    (211 : ℚ) / 100000 < 211539 / 100000000 ∧
    (211539 : ℚ) / 100000000 < 2116 / 1000000 ∧
    (99959060 : ℚ) / 100000000 < 1 ∧
    (76897558 : ℚ) / 100000000 < 78 / 100 ∧
    (25132 : ℚ) / 1000000 < 26 / 1000 ∧
    5463 + 5561 = 11024 := by
  norm_num

/-- Tail bound: a BAND tail ratio hypothesis
`|UG| ≤ 0.025132 * C`, `C > 0`, gives `|UG| < 0.026 * C`,
in particular `|UG| < C`. -/
theorem tail_ratio {UG C : ℚ} (hC : 0 < C)
    (h : |UG| ≤ (25132 : ℚ) / 1000000 * C) :
    |UG| < 26 / 1000 * C ∧ |UG| < C := by
  constructor <;> nlinarith [h, hC, abs_nonneg UG]

/-- Abstract dc package for m = 313..324.  `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage313324 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 313 ≤ m → m ≤ 324 → 0 < eps m
  /-- Minimum onset margin is eps314 = 0.00211539 (rounded);
      the rational floor 211/100000 is strictly below it. -/
  eps_floor : ∀ m, 313 ≤ m → m ≤ 324 → 211 / 100000 ≤ eps m
  eps314_le : eps 314 ≤ 2116 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 313 ≤ m → m ≤ 324 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 313 ≤ m → m ≤ 324 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage313324

variable (P : DcPackage313324)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 313 ≤ m) (hm' : m ≤ 324) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -211 / 100000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 313 ≤ m) (hm' : m ≤ 324) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 313 ≤ m) (hm' : m ≤ 324) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -211 / 100000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 314 margin is pinned between the uniform floor and
2116/1000000, so the uniform floor loses less than 6/1000000
against the sharp minimum eps314. -/
theorem eps314_pinned :
    211 / 100000 ≤ P.eps 314 ∧ P.eps 314 ≤ 2116 / 1000000 :=
  ⟨P.eps_floor 314 (by norm_num) (by norm_num), P.eps314_le⟩

end DcPackage313324

#print axioms sCont_table
#print axioms numeric_margins
#print axioms DcPackage313324.uniform_margin
#print axioms DcPackage313324.corner_flip

end EPeakDcM313324Packaging
