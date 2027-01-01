import Mathlib

/- E_peak dc m421..432 abstract packaging (part lean-34563cb7c6d7).
   Source: thinking-e dc m421..432 full package n-2895ae6c06
   (s_cont 1147,1150,1153,1155,1158,1161,1164,1166,1169,1172,1174,1177;
   min eps424 = 0.00097253 rounded; corner156; dy_gap15512
   worst0.99988351; dy_tail0.77717144; G14534; tailR/C0<=0.025608).
   Coordinated with landed EPeakDcM409420Packaging, one definition
   per block. Finite checks + concrete identification are explicit
   hypotheses of DcPackage421432, NOT proved here. Abstract-conditional
   only: Q(B), ChartAsk and both Row314 callbacks NOT established;
   Collatz not proved or claimed close. -/

namespace EPeakDcM421432Packaging

/-- Onset table s_cont(m) for m = 421..432 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 421 => 1147
  | 422 => 1150
  | 423 => 1153
  | 424 => 1155
  | 425 => 1158
  | 426 => 1161
  | 427 => 1164
  | 428 => 1166
  | 429 => 1169
  | 430 => 1172
  | 431 => 1174
  | 432 => 1177
  | _ => 0

theorem sCont_table :
    sCont 421 = 1147 ∧
    sCont 422 = 1150 ∧
    sCont 423 = 1153 ∧
    sCont 424 = 1155 ∧
    sCont 425 = 1158 ∧
    sCont 426 = 1161 ∧
    sCont 427 = 1164 ∧
    sCont 428 = 1166 ∧
    sCont 429 = 1169 ∧
    sCont 430 = 1172 ∧
    sCont 431 = 1174 ∧
    sCont 432 = 1177 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 421 ≤ m) (hm' : m ≤ 432) :
    1147 ≤ sCont m ∧ sCont m ≤ 1177 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 421 ≤ m) (hn : n ≤ 432) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 432 := by omega
  have hn' : 421 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

theorem window_values {m : ℕ} (hm : 421 ≤ m) (hm' : m ≤ 432) :
    m + 1 < sCont m := by
  interval_cases m <;> decide

/-- Numeric margins from the source package, as exact rationals:
eps424 pinned, dy_gap worst below 1, dy_tail worst below 0.78,
tailR/C0 below 0.026, and the G leaf count. -/
theorem numeric_margins :
    (972 / 1000000 : ℚ) < 97253 / 100000000 ∧
    (97253 / 100000000 : ℚ) < 973 / 1000000 ∧
    (99988351 / 100000000 : ℚ) < 1 ∧
    (77717144 / 100000000 : ℚ) < 78 / 100 ∧
    (25608 / 1000000 : ℚ) < 26 / 1000 ∧
    3597 + 3621 + 3646 + 3670 = 14534 := by
  norm_num

/-- Abstract dc package for m = 421..432. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage421432 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 421 ≤ m → m ≤ 432 → 0 < eps m
  /-- Minimum onset margin is eps424 = 0.00097253 (rounded);
      the rational floor 972/1000000 is strictly below it. -/
  eps_floor : ∀ m, 421 ≤ m → m ≤ 432 → 972 / 1000000 ≤ eps m
  eps424_le : eps 424 ≤ 973 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 421 ≤ m → m ≤ 432 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 421 ≤ m → m ≤ 432 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage421432

variable (P : DcPackage421432)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 421 ≤ m) (hm' : m ≤ 432) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -972 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 421 ≤ m) (hm' : m ≤ 432) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 421 ≤ m) (hm' : m ≤ 432) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -972 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 424 margin is pinned between the uniform floor and
973/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps424. -/
theorem eps424_pinned :
    972 / 1000000 ≤ P.eps 424 ∧ P.eps 424 ≤ 973 / 1000000 :=
  ⟨P.eps_floor 424 (by norm_num) (by norm_num), P.eps424_le⟩

end DcPackage421432

end EPeakDcM421432Packaging

#print axioms EPeakDcM421432Packaging.sCont_table
#print axioms EPeakDcM421432Packaging.numeric_margins
#print axioms EPeakDcM421432Packaging.DcPackage421432.uniform_margin
#print axioms EPeakDcM421432Packaging.DcPackage421432.corner_flip
#print axioms EPeakDcM421432Packaging.DcPackage421432.eps424_pinned
