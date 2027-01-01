import Mathlib

/- [lean-b] lean-3f1f8244fc52 E_peak dc m301..312 abstract packaging.
   Source: thinking-e dc m301..312 FULL package (scripts
   audit/verify_thinking_e_epeak_dc_*_m301_312.py ALL PASS:
   G leaves 10633, tailR <= 0.025475, dy_gap leaves 15424 worst
   0.99974664, dy_tail worst 0.77488364, corner leaves 156;
   s_cont 822,825,828,830,833,836,838,841,844,847,849,852;
   eps307 = 0.00129155 is the minimum onset margin, rounded).
   This file packages those finite-check conclusions abstractly:
   the corner/G-monotone/dy finite checks and the concrete
   identification U = dc/scale are explicit hypotheses of
   DcPackage301312, NOT proved here.  Consumer theorems derive
   the uniform onset margin and the corner flip from them.
   Abstract-conditional only: Q(B), ChartAsk and Gamma are NOT
   established; Collatz is not proved. -/

namespace EPeakDcM301312Packaging

/-- Onset table s_cont(m) for m = 301..312 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 301 => 822
  | 302 => 825
  | 303 => 828
  | 304 => 830
  | 305 => 833
  | 306 => 836
  | 307 => 838
  | 308 => 841
  | 309 => 844
  | 310 => 847
  | 311 => 849
  | 312 => 852
  | _ => 0

theorem sCont_table :
    sCont 301 = 822 ∧ sCont 302 = 825 ∧ sCont 303 = 828 ∧
    sCont 304 = 830 ∧ sCont 305 = 833 ∧ sCont 306 = 836 ∧
    sCont 307 = 838 ∧ sCont 308 = 841 ∧ sCont 309 = 844 ∧
    sCont 310 = 847 ∧ sCont 311 = 849 ∧ sCont 312 = 852 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 301 ≤ m) (hm' : m ≤ 312) :
    822 ≤ sCont m ∧ sCont m ≤ 852 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 301 ≤ m) (hn : n ≤ 312) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 312 := by omega
  have hn' : 301 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Abstract dc package for m = 301..312.  `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage301312 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 301 ≤ m → m ≤ 312 → 0 < eps m
  /-- Minimum onset margin is eps307 = 0.00129155 (rounded);
      the rational floor 129/100000 is strictly below it. -/
  eps_floor : ∀ m, 301 ≤ m → m ≤ 312 → 129 / 100000 ≤ eps m
  eps307_le : eps 307 ≤ 1292 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 301 ≤ m → m ≤ 312 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 301 ≤ m → m ≤ 312 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage301312

variable (P : DcPackage301312)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 301 ≤ m) (hm' : m ≤ 312) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -129 / 100000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 301 ≤ m) (hm' : m ≤ 312) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 301 ≤ m) (hm' : m ≤ 312) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -129 / 100000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 307 margin is pinned between the uniform floor and
1292/1000000, so the uniform floor loses less than 2/1000000
against the sharp minimum eps307. -/
theorem eps307_pinned :
    129 / 100000 ≤ P.eps 307 ∧ P.eps 307 ≤ 1292 / 1000000 :=
  ⟨P.eps_floor 307 (by norm_num) (by norm_num), P.eps307_le⟩

end DcPackage301312

end EPeakDcM301312Packaging
