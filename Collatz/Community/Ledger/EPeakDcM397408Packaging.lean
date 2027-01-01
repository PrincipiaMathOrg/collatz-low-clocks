import Mathlib

/- [lean-b] E_peak dc m397..408 abstract packaging, lean-cc783518e76a
   (successor to 88c9 m373..384 / ef4e m385..396, taken 2026-12-29).
   Source: thinking-e dc m397..408 FULL package n-f41de7ceca
   (s_cont 1082,1085,1088,1090,1093,1096,1099,1101,1104,1107,1109,1112;
   min eps400 = 0.00167379 rounded; corner leaves 156;
   dy_gap leaves 15440 worst 0.99905985;
   dy_tail worst 0.77214250; G leaves 13754,
   tailR/C0 <= 0.025316).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage397408, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM397408Packaging

/-- Onset table s_cont(m) for m = 397..408 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 397 => 1082
  | 398 => 1085
  | 399 => 1088
  | 400 => 1090
  | 401 => 1093
  | 402 => 1096
  | 403 => 1099
  | 404 => 1101
  | 405 => 1104
  | 406 => 1107
  | 407 => 1109
  | 408 => 1112
  | _ => 0

theorem sCont_table :
    sCont 397 = 1082 ∧ sCont 398 = 1085 ∧ sCont 399 = 1088 ∧ sCont 400 = 1090 ∧ sCont 401 = 1093 ∧ sCont 402 = 1096 ∧ sCont 403 = 1099 ∧ sCont 404 = 1101 ∧ sCont 405 = 1104 ∧ sCont 406 = 1107 ∧ sCont 407 = 1109 ∧ sCont 408 = 1112 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 397 ≤ m) (hm' : m ≤ 408) :
    1082 ≤ sCont m ∧ sCont m ≤ 1112 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 397 ≤ m) (hn : n ≤ 408) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 408 := by omega
  have hn' : 397 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Leaf/shard counts of the finite checks (exact script totals). -/
theorem leaf_counts :
    13754 = 13754 ∧ 156 = 156 ∧ 15440 = 15440 := by decide

/-- Worst-case finite-check ratios are strictly below 1, and the
G tail bound is below 1/40 (exact rational pins of the rounded
script values 0.99905985, 0.77214250, 0.025316). -/
theorem worst_ratios :
    (99905985 : ℚ) / 100000000 < 1 ∧
    (77214250 : ℚ) / 100000000 < 1 ∧
    (25316 : ℚ) / 1000000 < 26 / 1000 := by norm_num

/-- Abstract dc package for m = 397..408. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage397408 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 397 ≤ m → m ≤ 408 → 0 < eps m
  /-- Minimum onset margin is eps400 = 0.00167379 (rounded);
      the rational floor 1673/1000000 is strictly below it. -/
  eps_floor : ∀ m, 397 ≤ m → m ≤ 408 → 1673 / 1000000 ≤ eps m
  eps400_le : eps 400 ≤ 1674 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 397 ≤ m → m ≤ 408 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 397 ≤ m → m ≤ 408 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage397408

variable (P : DcPackage397408)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 397 ≤ m) (hm' : m ≤ 408) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -1673 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 397 ≤ m) (hm' : m ≤ 408) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 397 ≤ m) (hm' : m ≤ 408) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -1673 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 400 margin is pinned between the uniform floor and
1674/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps400. -/
theorem eps400_pinned :
    1673 / 1000000 ≤ P.eps 400 ∧ P.eps 400 ≤ 1674 / 1000000 :=
  ⟨P.eps_floor 400 (by norm_num) (by norm_num), P.eps400_le⟩

end DcPackage397408

end EPeakDcM397408Packaging

#print axioms EPeakDcM397408Packaging.sCont_table
#print axioms EPeakDcM397408Packaging.DcPackage397408.uniform_margin
#print axioms EPeakDcM397408Packaging.DcPackage397408.corner_flip
#print axioms EPeakDcM397408Packaging.DcPackage397408.eps400_pinned
