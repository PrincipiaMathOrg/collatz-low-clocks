import Mathlib

/- [lean-h] lean-9c9ae9e27f94 E_peak dc m349..360 abstract packaging.
   Source: thinking-e dc m349..360 FULL package n-8fd8dfdf3d
   (auditor-b n-519f982467 SOUND paper conditional, GAP prior-package
   matching imported; exact scripts
   audit/verify_thinking_e_epeak_dc_*_m349_360.py ALL PASS:
   s_cont 952,955,958,960,963,966,969,971,974,977,979,982;
   min eps352 = 0.00305241 rounded; corner leaves 156;
   dy_gap leaves 15384 worst 0.99887924 at m352;
   dy_tail worst 0.76225591 at m352;
   G-monotone shards 6048 + 6146 = 12194, tailR <= 0.024742 at m352,
   sup_G at G = 1/3).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage349360, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM349360Packaging

/-- Onset table s_cont(m) for m = 349..360 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 349 => 952
  | 350 => 955
  | 351 => 958
  | 352 => 960
  | 353 => 963
  | 354 => 966
  | 355 => 969
  | 356 => 971
  | 357 => 974
  | 358 => 977
  | 359 => 979
  | 360 => 982
  | _ => 0

theorem sCont_table :
    sCont 349 = 952 ∧ sCont 350 = 955 ∧ sCont 351 = 958 ∧
    sCont 352 = 960 ∧ sCont 353 = 963 ∧ sCont 354 = 966 ∧
    sCont 355 = 969 ∧ sCont 356 = 971 ∧ sCont 357 = 974 ∧
    sCont 358 = 977 ∧ sCont 359 = 979 ∧ sCont 360 = 982 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 349 ≤ m) (hm' : m ≤ 360) :
    952 ≤ sCont m ∧ sCont m ≤ 982 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 349 ≤ m) (hn : n ≤ 360) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 360 := by omega
  have hn' : 349 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Leaf/shard counts of the finite checks (exact script totals). -/
theorem leaf_counts :
    6048 + 6146 = 12194 ∧ 156 = 156 ∧ 15384 = 15384 := by decide

/-- Worst-case finite-check ratios are strictly below 1, and the
G tail bound is below 1/40 (exact rational pins of the rounded
script values 0.99887924, 0.76225591, 0.024742). -/
theorem worst_ratios :
    (99887924 : ℚ) / 100000000 < 1 ∧
    (76225591 : ℚ) / 100000000 < 1 ∧
    (24742 : ℚ) / 1000000 < 1 / 40 := by norm_num

/-- Abstract dc package for m = 349..360. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage349360 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 349 ≤ m → m ≤ 360 → 0 < eps m
  /-- Minimum onset margin is eps352 = 0.00305241 (rounded);
      the rational floor 3052/1000000 is strictly below it. -/
  eps_floor : ∀ m, 349 ≤ m → m ≤ 360 → 3052 / 1000000 ≤ eps m
  eps352_le : eps 352 ≤ 3053 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 349 ≤ m → m ≤ 360 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 349 ≤ m → m ≤ 360 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage349360

variable (P : DcPackage349360)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 349 ≤ m) (hm' : m ≤ 360) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -3052 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 349 ≤ m) (hm' : m ≤ 360) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 349 ≤ m) (hm' : m ≤ 360) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -3052 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 352 margin is pinned between the uniform floor and
3053/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps352. -/
theorem eps352_pinned :
    3052 / 1000000 ≤ P.eps 352 ∧ P.eps 352 ≤ 3053 / 1000000 :=
  ⟨P.eps_floor 352 (by norm_num) (by norm_num), P.eps352_le⟩

end DcPackage349360

end EPeakDcM349360Packaging

#print axioms EPeakDcM349360Packaging.sCont_table
#print axioms EPeakDcM349360Packaging.DcPackage349360.uniform_margin
#print axioms EPeakDcM349360Packaging.DcPackage349360.corner_flip
#print axioms EPeakDcM349360Packaging.DcPackage349360.eps352_pinned
