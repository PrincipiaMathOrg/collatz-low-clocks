import Mathlib

/-! Finer deep-bin potential mu = 63/200, Gamma < 1.56355
(delegate lean-c1a3ea004fe8; source thinking-b n-667197c364,
script audit/verify_thinking_b_deep_bin_mu315.py, exact integer
scale 10000, ALL PASS paper + finite check).

Abstract conditional formalization only.  V is the minimum
returning-word score (score = 25*A - 6*S, S in [8,25]) of an odd
residue; the V-layer classification (45940 starts with V >= -13,
layer counts in the note) and the finite candidate check
(18689384 candidates, 0 blockers, worst -26/10000) are explicit
hypotheses here, NOT proved.  What is proved:
(1) the exact Phi table (x10000) as a function of V, with
    -139426/10000 <= Phi <= 76923/10000;
(2) deep bins V <= -13 pass analytically: any word with
    score <= bin threshold thr and landing Phi <= maxPhi has
    score + (63/200)*S + Phi(land) - Phi(start) <= -101/10000
    (exact M(thr) values; A <= 25, S in [8,25] case check);
(3) telescoping: a sequence of blocks each satisfying
    score + (63/200)*S + Phi(next) - Phi(cur) <= 0 gives
    25 * sum A <= (1137/200) * sum S + Phi(first) - Phi(last),
    hence the finite ratio bound with explicit Phi-range error
    216349/10000, and A/S <= 1137/5000 in the limit form;
(4) Gamma arithmetic: (1137/5000) * (317/200) = 360429/1000000,
    so 1 / (1 - 360429/1000000) = 1000000/639571 < 1.56355,
    using log2(3) < 317/200 as an explicit hypothesis form.
Unattainable V values -5, -6, -11, -12 (score = 25A - 6S never
takes them in the classification) are assigned maxPhi; they do
not occur as starts or landings in the classification.
Named consumer: StepOnS / Q(B) survival tail via coordinator
cite; supersedes mu = 6/25 target lean-f26d2afb7ed0. -/

namespace DeepBinMu315

/-- Phi x 10000 by V bin, exact table of n-667197c364. -/
def phi10000 (v : ℤ) : ℤ :=
    if v ≤ -27 then -139426
    else if v = -26 then -116826
    else if v ≤ -22 then -94226
    else if v = -21 then -82576
    else if v = -20 then -59976
    else if v ≤ -16 then -37376
    else if v = -15 then -25726
    else if v = -14 then -3126
    else if v = -13 then 19474
    else if v = -10 then 8000
    else if v = -9 then 38462
    else if v = -8 then 57692
    else if v = -7 then 42100
    else if v = -4 then 38462
    else if v = -3 then 57692
    else if v = -2 then 75900
    else 76923

/-- The potential Phi : ℤ → ℚ. -/
def phi (v : ℤ) : ℚ := phi10000 v / 10000

theorem phi10000_bounds (v : ℤ) :
    -139426 ≤ phi10000 v ∧ phi10000 v ≤ 76923 := by
  unfold phi10000
  by_cases h0 : v ≤ -27
  · rw [if_pos h0]; omega
  rw [if_neg h0]
  by_cases h1 : v = -26
  · rw [if_pos h1]; omega
  rw [if_neg h1]
  by_cases h2 : v ≤ -22
  · rw [if_pos h2]; omega
  rw [if_neg h2]
  by_cases h3 : v = -21
  · rw [if_pos h3]; omega
  rw [if_neg h3]
  by_cases h4 : v = -20
  · rw [if_pos h4]; omega
  rw [if_neg h4]
  by_cases h5 : v ≤ -16
  · rw [if_pos h5]; omega
  rw [if_neg h5]
  by_cases h6 : v = -15
  · rw [if_pos h6]; omega
  rw [if_neg h6]
  by_cases h7 : v = -14
  · rw [if_pos h7]; omega
  rw [if_neg h7]
  by_cases h8 : v = -13
  · rw [if_pos h8]; omega
  rw [if_neg h8]
  by_cases h9 : v = -10
  · rw [if_pos h9]; omega
  rw [if_neg h9]
  by_cases h10 : v = -9
  · rw [if_pos h10]; omega
  rw [if_neg h10]
  by_cases h11 : v = -8
  · rw [if_pos h11]; omega
  rw [if_neg h11]
  by_cases h12 : v = -7
  · rw [if_pos h12]; omega
  rw [if_neg h12]
  by_cases h13 : v = -4
  · rw [if_pos h13]; omega
  rw [if_neg h13]
  by_cases h14 : v = -3
  · rw [if_pos h14]; omega
  rw [if_neg h14]
  by_cases h15 : v = -2
  · rw [if_pos h15]; omega
  rw [if_neg h15]
  omega

theorem phi_bounds (v : ℤ) :
    -139426 / 10000 ≤ phi v ∧ phi v ≤ 76923 / 10000 := by
  obtain ⟨h1, h2⟩ := phi10000_bounds v
  have h1q : ((-139426 : ℤ) : ℚ) ≤ (phi10000 v : ℚ) := by
    exact_mod_cast h1
  have h2q : (phi10000 v : ℚ) ≤ ((76923 : ℤ) : ℚ) := by
    exact_mod_cast h2
  push_cast at h1q h2q
  unfold phi
  constructor <;> linarith [h1q, h2q]

theorem phi_range (u v : ℤ) : phi u - phi v ≤ 216349 / 10000 := by
  have hu := (phi_bounds u).2
  have hv := (phi_bounds v).1
  linarith

/-- Deep starts pass analytically with margin 101/10000:
score <= thr (optimal word, thr = bin threshold), landing
Phi <= maxPhi.  Exact maxima M(thr) = max {score + (63/200)*S}
are -4329/200, -3877/200, -137/8, -399/25, -137/10, -286/25,
-411/40, -1603/200, -1151/200 for thr = -27, -26, -22, -21,
-20, -16, -15, -14, -13, each giving diff exactly -101/10000;
proof is the finite case check S in [8,25], A in [0,25]. -/
theorem deep_block_le {v w A S : ℤ} (hv : v ≤ -13)
    (hS8 : 8 ≤ S) (hS25 : S ≤ 25) (hA0 : 0 ≤ A) (hA25 : A ≤ 25)
    (hscore : 25 * A - 6 * S ≤
      (if v ≤ -27 then -27 else if v = -26 then -26
       else if v ≤ -22 then -22 else if v = -21 then -21
       else if v = -20 then -20 else if v ≤ -16 then -16
       else if v = -15 then -15 else if v = -14 then -14
       else -13)) :
    (25 * A - 6 * S : ℚ) + 63 / 200 * S + phi w - phi v
      ≤ -101 / 10000 := by
  have hw := (phi_bounds w).2
  suffices h : (25 * A - 6 * S : ℚ) + 63 / 200 * S
      + 76923 / 10000 - phi v ≤ -101 / 10000 by linarith
  have hbin : v ≤ -27 ∨ v = -26 ∨ (v ≤ -22 ∧ -25 ≤ v) ∨ v = -21
      ∨ v = -20 ∨ (v ≤ -16 ∧ -19 ≤ v) ∨ v = -15 ∨ v = -14
      ∨ v = -13 := by omega
  rcases hbin with h | h | h | h | h | h | h | h | h
  · have hphi : phi10000 v = -139426 := by
      unfold phi10000
      rw [if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -27 := by
      rw [if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -139426 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-139426) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-139426) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -116826 := by
      unfold phi10000
      rw [if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -26 := by
      rw [if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -116826 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-116826) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-116826) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -94226 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -22 := by
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -94226 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-94226) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-94226) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -82576 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -21 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -82576 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-82576) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-82576) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -59976 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -20 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -59976 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-59976) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-59976) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -37376 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -16 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -37376 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-37376) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-37376) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -25726 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -15 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -25726 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-25726) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-25726) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = -3126 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -14 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hscore
      exact hscore
    have hphiv : phi v = -3126 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (-3126) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (-3126) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]
  · have hphi : phi10000 v = 19474 := by
      unfold phi10000
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hthr : 25 * A - 6 * S ≤ -13 := by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hscore
      exact hscore
    have hphiv : phi v = 19474 / 10000 := by
      unfold phi; rw [hphi]; push_cast; ring
    have key : 250000 * A - 56850 * S + 77024 - (19474) ≤ 0 := by
      have hScases : S = 8 ∨ S = 9 ∨ S = 10 ∨ S = 11 ∨ S = 12 ∨ S = 13 ∨ S = 14 ∨ S = 15 ∨ S = 16 ∨ S = 17 ∨ S = 18 ∨ S = 19 ∨ S = 20 ∨ S = 21 ∨ S = 22 ∨ S = 23 ∨ S = 24 ∨ S = 25 := by omega
      rcases hScases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have keyq : ((250000 * A - 56850 * S + 77024 - (19474) : ℤ) : ℚ)
        ≤ 0 := by exact_mod_cast key
    push_cast at keyq
    linarith [keyq, hphiv]

/-- Telescoping over a block sequence.  Blocks i = 0..n-1 with
odd counts A i, lengths S i, V-values V i, each satisfying the
per-block potential inequality (the finite-check / deep-bin
hypothesis, explicit). -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {V : ℕ → ℤ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 63 / 200 * S i
      + phi (V (i + 1)) - phi (V i) ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1137 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + phi (V 0) - phi (V n) := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 63 / 200 * S i
          + phi (V (i + 1)) - phi (V i)) ≤ 0 :=
    Finset.sum_nonpos (fun i hi => hblock i (Finset.mem_range.mp hi))
  have htel : ∑ i ∈ Finset.range n, (phi (V (i + 1)) - phi (V i))
      = phi (V n) - phi (V 0) := by
    have hgen : ∀ m : ℕ, ∑ i ∈ Finset.range m, (phi (V (i + 1)) - phi (V i))
        = phi (V m) - phi (V 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]; ring
    exact hgen n
  have hrewrite : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 63 / 200 * S i
          + phi (V (i + 1)) - phi (V i))
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1137 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (phi (V n) - phi (V 0)) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 63 / 200 * S i
            + phi (V (i + 1)) - phi (V i))
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1137 / 200 * (S i : ℚ)
              + (phi (V (i + 1)) - phi (V i))) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1137 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (phi (V n) - phi (V 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1137/5000 plus the
explicit Phi-range error over 25 * total S. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {V : ℕ → ℤ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 63 / 200 * S i
      + phi (V (i + 1)) - phi (V i) ≤ 0)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1137 / 5000
        + (216349 / 10000)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := phi_range (V 0) (V n)
  rw [div_le_iff₀ hSpos]
  have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
  have heq : (1137 / 5000
        + (216349 / 10000)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1137 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 216349 / 250000 := by
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma arithmetic: with A/S <= 1137/5000 and
log2(3) < 317/200, Gamma = 1 / (1 - (A/S) * log2 3)
<= 1000000/639571 < 1.56355. -/
theorem gamma_arith :
    (1137 / 5000 : ℚ) * (317 / 200) = 360429 / 1000000
      ∧ (1 : ℚ) / (1 - 360429 / 1000000) = 1000000 / 639571
      ∧ (1000000 / 639571 : ℚ) < 156355 / 100000 := by
  norm_num

theorem route_arith :
    (639571 / 3279142 : ℚ) > 19503 / 100000 := by
  norm_num

end DeepBinMu315
