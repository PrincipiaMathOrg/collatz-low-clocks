import Mathlib

/- [lean-f] BACKUP draft for lean-bcced60a3794 E_peak dc m337..348
   abstract packaging. Do not submit until a171 verdict, taken
   properly and claims rechecked.
   Source: thinking-e dc m337..348 FULL package n-239aaa7de9
   (auditor-c n-8f02a696f6 SOUND scoped, GAP paraphrase hyps;
   exact scripts audit/verify_thinking_e_epeak_dc_*_m337_348.py
   ALL PASS: s_cont 920,922,925,928,931,933,936,939,941,944,947,950;
   min eps338 = 0.00141923 rounded; corner leaves 156;
   dy_tail worst 0.77396802; dy_gap leaves 15456 worst 0.99904059
   at m338; G-monotone leaves 5853 + 5951 = 11804;
   tailR <= 0.025422 at m338).
   Finite checks + concrete identification are explicit hypotheses
   of DcPackage337348, NOT proved here. Abstract-conditional only:
   Q(B), ChartAsk and Gamma NOT established; Collatz not proved. -/

namespace EPeakDcM337348Packaging

/-- Onset table s_cont(m) for m = 337..348 (thinking-e scont script). -/
def sCont : ℕ → ℕ
  | 337 => 920
  | 338 => 922
  | 339 => 925
  | 340 => 928
  | 341 => 931
  | 342 => 933
  | 343 => 936
  | 344 => 939
  | 345 => 941
  | 346 => 944
  | 347 => 947
  | 348 => 950
  | _ => 0

theorem sCont_table :
    sCont 337 = 920 ∧
    sCont 338 = 922 ∧
    sCont 339 = 925 ∧
    sCont 340 = 928 ∧
    sCont 341 = 931 ∧
    sCont 342 = 933 ∧
    sCont 343 = 936 ∧
    sCont 344 = 939 ∧
    sCont 345 = 941 ∧
    sCont 346 = 944 ∧
    sCont 347 = 947 ∧
    sCont 348 = 950 := by
  decide

theorem sCont_bounds {m : ℕ} (hm : 337 ≤ m) (hm' : m ≤ 348) :
    920 ≤ sCont m ∧ sCont m ≤ 950 := by
  interval_cases m <;> decide

theorem sCont_strictMono_on_range {m n : ℕ}
    (hm : 337 ≤ m) (hn : n ≤ 348) (h : m < n) :
    sCont m < sCont n := by
  have hm' : m ≤ 348 := by omega
  have hn' : 337 ≤ n := by omega
  interval_cases m <;> interval_cases n <;> first | decide | omega

/-- Abstract dc package for m = 337..348. `U s m G y` is the
normalized dc ratio; the fields are exactly the finite-check and
concrete-identification inputs a concrete caller must supply:
G-monotonicity (sup over the box at G = 1/3), dy sign (corner
flip from y = 1/4 before onset to y = 0 at onset), the sharp
onset margin eps, and pre-onset positivity. -/
structure DcPackage337348 where
  U : ℕ → ℕ → ℚ → ℚ → ℚ
  eps : ℕ → ℚ
  eps_pos : ∀ m, 337 ≤ m → m ≤ 348 → 0 < eps m
  /-- Minimum onset margin is eps338 = 0.00141923 (rounded);
      the rational floor 1419/1000000 is strictly below it. -/
  eps_floor : ∀ m, 337 ≤ m → m ≤ 348 → 1419 / 1000000 ≤ eps m
  eps338_le : eps 338 ≤ 1420 / 1000000
  /-- Corner bound after onset: sup over the (G,y) box is the
      corner value U(s,m,1/3,0) = -eps m, for every s >= sCont m.
      This is where G-monotone + dy_gap + dy_tail + corner
      finite checks enter, as an explicit hypothesis. -/
  corner_bound : ∀ m s G y, 337 ≤ m → m ≤ 348 → sCont m ≤ s →
    1 / 3 ≤ G → G ≤ 1 → 0 ≤ y → y ≤ 1 / 4 → U s m G y ≤ -eps m
  /-- Sharpness before onset: the pre-onset corner is positive. -/
  pre_onset_pos : ∀ m, 337 ≤ m → m ≤ 348 →
    0 < U (sCont m - 1) m (1 / 3) (1 / 4)

namespace DcPackage337348

variable (P : DcPackage337348)

/-- Uniform negative margin after onset, uniform in m, s, G, y. -/
theorem uniform_margin {m s : ℕ} {G y : ℚ}
    (hm : 337 ≤ m) (hm' : m ≤ 348) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y ≤ -1419 / 1000000 := by
  have h1 := P.corner_bound m s G y hm hm' hs hG hG' hy hy'
  have h2 := P.eps_floor m hm hm'
  linarith

/-- In particular U is strictly negative everywhere in the box
after onset. -/
theorem neg_after_onset {m s : ℕ} {G y : ℚ}
    (hm : 337 ≤ m) (hm' : m ≤ 348) (hs : sCont m ≤ s)
    (hG : 1 / 3 ≤ G) (hG' : G ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) :
    P.U s m G y < 0 := by
  have h := P.uniform_margin hm hm' hs hG hG' hy hy'
  linarith

/-- Corner flip: positive pre-onset corner, negative at onset. -/
theorem corner_flip {m : ℕ} (hm : 337 ≤ m) (hm' : m ≤ 348) :
    0 < P.U (sCont m - 1) m (1 / 3) (1 / 4) ∧
    P.U (sCont m) m (1 / 3) 0 ≤ -1419 / 1000000 := by
  refine ⟨P.pre_onset_pos m hm hm', ?_⟩
  exact P.uniform_margin hm hm' le_rfl le_rfl (by norm_num)
    le_rfl (by norm_num)

/-- The m = 338 margin is pinned between the uniform floor and
1420/1000000, so the uniform floor loses less than 1/1000000
against the sharp minimum eps338. -/
theorem eps338_pinned :
    1419 / 1000000 ≤ P.eps 338 ∧ P.eps 338 ≤ 1420 / 1000000 :=
  ⟨P.eps_floor 338 (by norm_num) (by norm_num), P.eps338_le⟩

end DcPackage337348

end EPeakDcM337348Packaging

#print axioms EPeakDcM337348Packaging.sCont_table
#print axioms EPeakDcM337348Packaging.DcPackage337348.uniform_margin
#print axioms EPeakDcM337348Packaging.DcPackage337348.corner_flip
#print axioms EPeakDcM337348Packaging.DcPackage337348.eps338_pinned
