import Mathlib

/- [lean-b] E_peak dc m361..372 abstract packaging, lean-d5db5db1c1e9
   (taken 2026-12-29; 9c9a predecessor LANDED; draft originated as
   lean-h backup, hygiene-audited by lean-b).
   Source: thinking-e dc m361..372 FULL package n-192489b292
   (s_cont 985,987,990,993,996,998,1001,1004,1006,1009,1012,1015;
   min eps362 = 0.00071504 rounded; corner leaves 156;
   dy_gap leaves 15584 worst 0.99997165 at m362;
   dy_tail worst 0.77901800 at m362; G leaves 12584,
   tailR/C0p <= 0.025715 at m362).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage361372, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM361372Packaging

/-- Onset table s_cont(m) for m = 361..372 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 361 => 985
  | 362 => 987
  | 363 => 990
  | 364 => 993
  | 365 => 996
  | 366 => 998
  | 367 => 1001
  | 368 => 1004
  | 369 => 1006
  | 370 => 1009
  | 371 => 1012
  | 372 => 1015
  | _ => 0

theorem sCont_table :
    sCont 361 = 985 ∧ sCont 362 = 987 ∧ sCont 363 = 990 ∧ sCont 364 = 993 ∧ sCont 365 = 996 ∧ sCont 366 = 998 ∧ sCont 367 = 1001 ∧ sCont 368 = 1004 ∧ sCont 369 = 1006 ∧ sCont 370 = 1009 ∧ sCont 371 = 1012 ∧ sCont 372 = 1015 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 361 ≤ m) (hm' : m ≤ 372) :
    985 ≤ sCont m ∧ sCont m ≤ 1015 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 361 ≤ m) (hn : n ≤ 372) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 372 := by omega
  have hn' : 361 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Leaf/shard counts of the finite checks (exact script totals). -/
theorem leaf_counts :
    12584 = 12584 ∧ 156 = 156 ∧ 15584 = 15584 := by decide

/-- Worst-case finite-check ratios are strictly below 1, and the
G tail bound is below 1/40 (exact rational pins of the rounded
script values 0.99997165, 0.77901800, 0.025715). -/
theorem worst_ratios :
    (99997165 : ℚ) / 100000000 < 1 ∧
    (77901800 : ℚ) / 100000000 < 1 ∧
    (25715 : ℚ) / 1000000 < 26 / 1000 := by norm_num

/-- Abstract dc package for m = 361..372. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage361372 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 361 ≤ m → m ≤ 372 → 0 < eps m
  /-- Minimum onset margin is eps362 = 0.00071504 (rounded);
      the rational floor 715/1000000 is strictly below it. -/
  eps_floor : ∀ m, 361 ≤ m → m ≤ 372 → 715 / 1000000 ≤ eps m
  eps362_le : eps 362 ≤ 716 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 361 ≤ m → m ≤ 372 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 361 ≤ m → m ≤ 372 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage361372

variable (P : DcPackage361372)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 361 ≤ m) (hm' : m ≤ 372) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -715 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 361 ≤ m) (hm' : m ≤ 372) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 361 ≤ m) (hm' : m ≤ 372) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -715 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 362 margin is pinned between the uniform floor and
716/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps362. -/
theorem eps362_pinned :
    715 / 1000000 ≤ P.eps 362 ∧ P.eps 362 ≤ 716 / 1000000 :=
  ⟨P.eps_floor 362 (by norm_num) (by norm_num), P.eps362_le⟩

end DcPackage361372

end EPeakDcM361372Packaging

#print axioms EPeakDcM361372Packaging.sCont_table
#print axioms EPeakDcM361372Packaging.DcPackage361372.uniform_margin
#print axioms EPeakDcM361372Packaging.DcPackage361372.corner_flip
#print axioms EPeakDcM361372Packaging.DcPackage361372.eps362_pinned
