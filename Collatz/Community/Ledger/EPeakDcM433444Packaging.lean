import Mathlib

/-!
# E_peak dc m433..444: abstract corner / eps / dy packaging

Part `lean-ff3ac3fbf09e`, from @bradley's thinking-e package
n-02f21f63e3 (components n-54ccbe8b1b scont, n-9a59897468 corner and
dy_tail), in the same shape as the landed `EPeakDcM409420Packaging`.

Source numbers (paper + exact finite checks, NOT Lean):
* s_cont = 1180,1183,1185,1188,1191,1193,1196,1199,1202,1204,1207,1210
  for m = 433..444;
* min onset margin eps438 = 0.00261766 (rounded); sharp pre-onset sup
  min 0.00058592 at m441;
* corner: 156 leaves, sup corner flips (1/3,1/4) -> (1/3,0) at s_cont;
* dy_gap: 15384 leaves, worst Pos/(Main+Extra) = 0.99828694 at m438;
* dy_tail: worst 0.76537368 at m438, s_cont+3;
* G-monotone: 3695+3719+3744+3768 = 14926 leaves, sup at G = 1/3,
  tailR/C0 <= 0.024923.

The finite checks and the identification of `U` with the concrete dc
ratio are explicit fields of `DcPackage433444`; nothing concrete is
proved here. Q(B), ChartAsk and Gamma are NOT established.
-/

namespace EPeakDcM433444Packaging

/-- Onset table s_cont(m) for m = 433..444. -/
def sCont : ℕ → ℕ
  | 433 => 1180
  | 434 => 1183
  | 435 => 1185
  | 436 => 1188
  | 437 => 1191
  | 438 => 1193
  | 439 => 1196
  | 440 => 1199
  | 441 => 1202
  | 442 => 1204
  | 443 => 1207
  | 444 => 1210
  | _ => 0

theorem sCont_table :
    sCont 433 = 1180 ∧ sCont 434 = 1183 ∧ sCont 435 = 1185 ∧
    sCont 436 = 1188 ∧ sCont 437 = 1191 ∧ sCont 438 = 1193 ∧
    sCont 439 = 1196 ∧ sCont 440 = 1199 ∧ sCont 441 = 1202 ∧
    sCont 442 = 1204 ∧ sCont 443 = 1207 ∧ sCont 444 = 1210 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 433 ≤ m) (hm' : m ≤ 444) :
    1180 ≤ sCont m ∧ sCont m ≤ 1210 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 433 ≤ m) (hn : n ≤ 444) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 444 := by omega
  have hn' : 433 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> decide

/-- Onset steps are 2 or 3 on the range (s_cont(m+1) - s_cont(m)). -/
theorem sCont_step {m : ℕ} (hm : 433 ≤ m) (hm' : m < 444) :
    sCont m + 2 ≤ sCont (m + 1) ∧ sCont (m + 1) ≤ sCont m + 3 := by
  interval_cases m <;> decide

/-- Leaf counts of the finite checks, as recorded in n-02f21f63e3. -/
def cornerLeaves : ℕ := 156
def dyGapLeaves : ℕ := 15384
def gLeaves : ℕ := 3695 + 3719 + 3744 + 3768

theorem gLeaves_eq : gLeaves = 14926 := by decide

/-- Recorded worst ratios (rounded to 8 places, as rationals). -/
def dyGapWorst : ℚ := 99828694 / 100000000
def dyTailWorst : ℚ := 76537368 / 100000000
def tailRatioMax : ℚ := 24923 / 1000000

/-- Each recorded worst ratio is below 1 (with the rounding slack), which
is what turns the leaf checks into sign statements. -/
theorem worst_ratios_lt_one :
    dyGapWorst + 1 / 100000000 < 1 ∧ dyTailWorst + 1 / 100000000 < 1 ∧
    tailRatioMax + 1 / 1000000 < 1 := by
  unfold dyGapWorst dyTailWorst tailRatioMax
  norm_num

/-- Abstract dc package for m = 433..444. `U s m G y` is the normalized
dc ratio. The fields are the finite-check and concrete-identification
inputs a concrete caller must supply. -/
structure DcPackage433444 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 433 ≤ m → m ≤ 444 → 0 < eps m
  /-- Minimum onset margin eps438 = 0.00261766 (rounded); the rational
      floor 2617/1000000 is strictly below it. -/
  eps_floor : ∀ m, 433 ≤ m → m ≤ 444 → 2617 / 1000000 ≤ eps m
  eps438_le : eps 438 ≤ 2618 / 1000000
  /-- Corner bound after onset (G-monotone + dy_gap + dy_tail + corner
      checks): sup over the box is the corner value, ≤ -eps m. -/
  corner_bound : ∀ m s G y, 433 ≤ m → m ≤ 444 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive, with the
      recorded minimum 0.00058592 (at m441) floored to 58/100000. -/
  pre_onset_floor : ∀ m, 433 ≤ m → m ≤ 444 →
    58 / 100000 ≤ U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage433444

variable (P : DcPackage433444)

theorem pre_onset_pos {m : ℕ} (hm : 433 ≤ m) (hm' : m ≤ 444) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) := by
  have h := P.pre_onset_floor m hm hm'
  linarith

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 433 ≤ m) (hm' : m ≤ 444) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -2617 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 433 ≤ m) (hm' : m ≤ 444) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner (1/3,1/4), negative onset
corner (1/3,0). -/
theorem corner_flip {m : ℕ} (hm : 433 ≤ m) (hm' : m ≤ 444) :
    58 / 100000 ≤ P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -2617 / 1000000 :=
  ⟨P.pre_onset_floor m hm hm',
    P.uniform_margin hm hm' le_rfl le_rfl (by norm_num) le_rfl
      (by norm_num)⟩

/-- The onset is exactly at s_cont: the sign changes between
s_cont - 1 and s_cont at the corners. -/
theorem onset_exact {m : ℕ} (hm : 433 ≤ m) (hm' : m ≤ 444) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    ∀ s, sCont m ≤ s → P.U s m (1 / 3) (1 / 4) < 0 :=
  ⟨P.pre_onset_pos hm hm', fun _s hs =>
    P.neg_after_onset hm hm' hs le_rfl (by norm_num) (by norm_num) le_rfl⟩

/-- eps438 is pinned between the uniform floor and 2618/1000000. -/
theorem eps438_pinned :
    2617 / 1000000 ≤ P.eps 438 ∧ P.eps 438 ≤ 2618 / 1000000 :=
  ⟨P.eps_floor 438 (by norm_num) (by norm_num), P.eps438_le⟩

end DcPackage433444

end EPeakDcM433444Packaging

#print axioms EPeakDcM433444Packaging.sCont_table
#print axioms EPeakDcM433444Packaging.sCont_strictMono_on_range
#print axioms EPeakDcM433444Packaging.sCont_step
#print axioms EPeakDcM433444Packaging.worst_ratios_lt_one
#print axioms EPeakDcM433444Packaging.DcPackage433444.uniform_margin
#print axioms EPeakDcM433444Packaging.DcPackage433444.corner_flip
#print axioms EPeakDcM433444Packaging.DcPackage433444.onset_exact
#print axioms EPeakDcM433444Packaging.DcPackage433444.eps438_pinned
