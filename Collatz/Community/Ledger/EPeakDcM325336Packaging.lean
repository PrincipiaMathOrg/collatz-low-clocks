import Mathlib

/- [lean-f] lean-a1715b04e86d E_peak dc m325..336 abstract packaging.
   Source: thinking-e dc m325..336 FULL package n-0ece2b47a8
   (auditor-e n-1880842640 SOUND finite scoped summary, GAP
   script-imported leaves/signs + Lean packaging owed; exact scripts
   audit/verify_thinking_e_epeak_dc_*_m325_336.py ALL PASS:
   s_cont 887,890,893,895,898,901,903,906,909,912,914,917;
   min eps331 = 0.00058589 rounded; corner leaves 156,
   dy signs ++++++++++++-; dy_tail worst 0.77994418;
   dy_gap leaves 15568 worst 0.99964588; G-monotone leaves
   5658 + 5755 = 11413; tailR/C0p <= 0.025768 at m331).
   Prior windows: m301..312 landed, m313..324 landed
   (EPeakDcM313324Packaging, lean-57deebe456f0 done externally);
   this is the m325..336 instance, one definition, no duplication.
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage325336, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM325336Packaging

/-- Onset table s_cont(m) for m = 325..336 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 325 => 887
  | 326 => 890
  | 327 => 893
  | 328 => 895
  | 329 => 898
  | 330 => 901
  | 331 => 903
  | 332 => 906
  | 333 => 909
  | 334 => 912
  | 335 => 914
  | 336 => 917
  | _ => 0

theorem sCont_table :
    sCont 325 = 887 ∧
    sCont 326 = 890 ∧
    sCont 327 = 893 ∧
    sCont 328 = 895 ∧
    sCont 329 = 898 ∧
    sCont 330 = 901 ∧
    sCont 331 = 903 ∧
    sCont 332 = 906 ∧
    sCont 333 = 909 ∧
    sCont 334 = 912 ∧
    sCont 335 = 914 ∧
    sCont 336 = 917 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 325 ≤ m) (hm' : m ≤ 336) :
    887 ≤ sCont m ∧ sCont m ≤ 917 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 325 ≤ m) (hn : n ≤ 336) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 336 := by omega
  have hn' : 325 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Abstract dc package for m = 325..336. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage325336 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 325 ≤ m → m ≤ 336 → 0 < eps m
  /-- Minimum onset margin is eps331 = 0.00058589 (rounded);
      the rational floor 585/1000000 is strictly below it. -/
  eps_floor : ∀ m, 325 ≤ m → m ≤ 336 → 585 / 1000000 ≤ eps m
  eps331_le : eps 331 ≤ 586 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 325 ≤ m → m ≤ 336 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 325 ≤ m → m ≤ 336 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage325336

variable (P : DcPackage325336)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 325 ≤ m) (hm' : m ≤ 336) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -585 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 325 ≤ m) (hm' : m ≤ 336) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 325 ≤ m) (hm' : m ≤ 336) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -585 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 331 margin is pinned between the uniform floor and
586/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps331. -/
theorem eps331_pinned :
    585 / 1000000 ≤ P.eps 331 ∧ P.eps 331 ≤ 586 / 1000000 :=
  ⟨P.eps_floor 331 (by norm_num) (by norm_num), P.eps331_le⟩

end DcPackage325336

end EPeakDcM325336Packaging

#print axioms EPeakDcM325336Packaging.sCont_table
#print axioms EPeakDcM325336Packaging.DcPackage325336.uniform_margin
#print axioms EPeakDcM325336Packaging.DcPackage325336.corner_flip
#print axioms EPeakDcM325336Packaging.DcPackage325336.eps331_pinned
