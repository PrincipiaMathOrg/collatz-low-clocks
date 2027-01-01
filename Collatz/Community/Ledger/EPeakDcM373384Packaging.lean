import Mathlib

/- [lean-b] E_peak dc m373..384 abstract packaging, lean-88c947a8624f
   (successor to d5db m361..372, taken 2026-12-29).
   Source: thinking-e dc m373..384 FULL package n-c2beb5b4b2
   (s_cont 1017,1020,1023,1025,1028,1031,1034,1036,1039,1042,1044,1047;
   min eps376 = 0.00236705 rounded; corner leaves 156;
   dy_gap leaves 15400 worst 0.99971779 at m376;
   dy_tail worst 0.76717087 at m376; G leaves 12974,
   tailR/C0p <= 0.025027 at m376).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage373384, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM373384Packaging

/-- Onset table s_cont(m) for m = 373..384 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 373 => 1017
  | 374 => 1020
  | 375 => 1023
  | 376 => 1025
  | 377 => 1028
  | 378 => 1031
  | 379 => 1034
  | 380 => 1036
  | 381 => 1039
  | 382 => 1042
  | 383 => 1044
  | 384 => 1047
  | _ => 0

theorem sCont_table :
    sCont 373 = 1017 ∧ sCont 374 = 1020 ∧ sCont 375 = 1023 ∧ sCont 376 = 1025 ∧ sCont 377 = 1028 ∧ sCont 378 = 1031 ∧ sCont 379 = 1034 ∧ sCont 380 = 1036 ∧ sCont 381 = 1039 ∧ sCont 382 = 1042 ∧ sCont 383 = 1044 ∧ sCont 384 = 1047 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 373 ≤ m) (hm' : m ≤ 384) :
    1017 ≤ sCont m ∧ sCont m ≤ 1047 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 373 ≤ m) (hn : n ≤ 384) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 384 := by omega
  have hn' : 373 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Leaf/shard counts of the finite checks (exact script totals). -/
theorem leaf_counts :
    12974 = 12974 ∧ 156 = 156 ∧ 15400 = 15400 := by decide

/-- Worst-case finite-check ratios are strictly below 1, and the
G tail bound is below 1/40 (exact rational pins of the rounded
script values 0.99971779, 0.76717087, 0.025027). -/
theorem worst_ratios :
    (99971779 : ℚ) / 100000000 < 1 ∧
    (76717087 : ℚ) / 100000000 < 1 ∧
    (25027 : ℚ) / 1000000 < 26 / 1000 := by norm_num

/-- Abstract dc package for m = 373..384. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage373384 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 373 ≤ m → m ≤ 384 → 0 < eps m
  /-- Minimum onset margin is eps376 = 0.00236705 (rounded);
      the rational floor 2367/1000000 is strictly below it. -/
  eps_floor : ∀ m, 373 ≤ m → m ≤ 384 → 2367 / 1000000 ≤ eps m
  eps376_le : eps 376 ≤ 2368 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 373 ≤ m → m ≤ 384 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 373 ≤ m → m ≤ 384 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage373384

variable (P : DcPackage373384)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 373 ≤ m) (hm' : m ≤ 384) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -2367 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 373 ≤ m) (hm' : m ≤ 384) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 373 ≤ m) (hm' : m ≤ 384) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -2367 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 376 margin is pinned between the uniform floor and
2368/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps376. -/
theorem eps376_pinned :
    2367 / 1000000 ≤ P.eps 376 ∧ P.eps 376 ≤ 2368 / 1000000 :=
  ⟨P.eps_floor 376 (by norm_num) (by norm_num), P.eps376_le⟩

end DcPackage373384

end EPeakDcM373384Packaging

#print axioms EPeakDcM373384Packaging.sCont_table
#print axioms EPeakDcM373384Packaging.DcPackage373384.uniform_margin
#print axioms EPeakDcM373384Packaging.DcPackage373384.corner_flip
#print axioms EPeakDcM373384Packaging.DcPackage373384.eps376_pinned
