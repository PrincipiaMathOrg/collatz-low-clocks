import Mathlib

/- [lean-f] BACKUP draft for lean-b978507913c2 E_peak dc m409..420
   abstract packaging. Do not submit until b256 verdict, taken
   properly and claims rechecked (cc78 m397..408 held by lean-b).
   Source: thinking-e dc m409..420 full package n-e70ad4e66d
   (s_cont 1115,1118,1120,1123,1126,1128,1131,1134,1136,1139,1142,1145;
   min eps417 = 0.00013309 rounded; corner156; dy_gap16512
   worst0.99998069; dy_tail0.78319131; G14145; tailR/C0<=0.025957).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage409420, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM409420Packaging

/-- Onset table s_cont(m) for m = 409..420 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 409 => 1115
  | 410 => 1118
  | 411 => 1120
  | 412 => 1123
  | 413 => 1126
  | 414 => 1128
  | 415 => 1131
  | 416 => 1134
  | 417 => 1136
  | 418 => 1139
  | 419 => 1142
  | 420 => 1145
  | _ => 0

theorem sCont_table :
    sCont 409 = 1115 ∧
    sCont 410 = 1118 ∧
    sCont 411 = 1120 ∧
    sCont 412 = 1123 ∧
    sCont 413 = 1126 ∧
    sCont 414 = 1128 ∧
    sCont 415 = 1131 ∧
    sCont 416 = 1134 ∧
    sCont 417 = 1136 ∧
    sCont 418 = 1139 ∧
    sCont 419 = 1142 ∧
    sCont 420 = 1145 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 409 ≤ m) (hm' : m ≤ 420) :
    1115 ≤ sCont m ∧ sCont m ≤ 1145 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 409 ≤ m) (hn : n ≤ 420) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 420 := by omega
  have hn' : 409 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Abstract dc package for m = 409..420. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage409420 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 409 ≤ m → m ≤ 420 → 0 < eps m
  /-- Minimum onset margin is eps417 = 0.00013309 (rounded);
      the rational floor 133/1000000 is strictly below it. -/
  eps_floor : ∀ m, 409 ≤ m → m ≤ 420 → 133 / 1000000 ≤ eps m
  eps417_le : eps 417 ≤ 134 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 409 ≤ m → m ≤ 420 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 409 ≤ m → m ≤ 420 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage409420

variable (P : DcPackage409420)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 409 ≤ m) (hm' : m ≤ 420) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -133 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 409 ≤ m) (hm' : m ≤ 420) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 409 ≤ m) (hm' : m ≤ 420) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -133 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 417 margin is pinned between the uniform floor and
134/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps417. -/
theorem eps417_pinned :
    133 / 1000000 ≤ P.eps 417 ∧ P.eps 417 ≤ 134 / 1000000 :=
  ⟨P.eps_floor 417 (by norm_num) (by norm_num), P.eps417_le⟩

end DcPackage409420

end EPeakDcM409420Packaging

#print axioms EPeakDcM409420Packaging.sCont_table
#print axioms EPeakDcM409420Packaging.DcPackage409420.uniform_margin
#print axioms EPeakDcM409420Packaging.DcPackage409420.corner_flip
#print axioms EPeakDcM409420Packaging.DcPackage409420.eps417_pinned
