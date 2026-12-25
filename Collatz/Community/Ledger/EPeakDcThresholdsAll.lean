import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/-!
# The `dc` sign thresholds for every `m ≥ 150`

The files `EPeakDcThresholdsExt*` prove `epeakE s1 m < (1 + (8/3) (2/3)^m)/16` one value of `m` at a
time. `threshold_all` proves it for every `m ≥ 150` with the explicit value
`s1 m = (25781 m + 70300) / 9515` (integer division), and `s1_minimal` shows that this value cannot
be lowered for `150 ≤ m < 3000`. So one file replaces the remaining blocks of the table.

The dominant term of `epeakE s m` is `(5/6) 3^m (2/3)^s`, so the threshold is `(3/2)^s > (40/3) 3^m` up
to exponentially small terms; `25781/9515` is a rational just above `log 3 / log (3/2)`.

As in those files, the sandwich bound `hupper` is a hypothesis: the bounds on `B - B0` and `P` and the
identification of `dc` with the actual objects are not established here. Collatz is not proved.
-/

namespace CollatzConjecture.EPeakDcThresholdsAll

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

/-- The threshold exponent. -/
def s1 (m : ℕ) : ℕ := (25781 * m + 70300) / 9515

lemma three_pow_le {p q : ℕ} (h : 3 ^ q * 2 ^ p ≤ 3 ^ p) : (3 : ℝ) ^ q ≤ (3 / 2) ^ p := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

lemma const_pow_le {r q a b : ℕ} (hb : 0 < b) (h : a ^ q * 2 ^ r ≤ 3 ^ r * b ^ q) :
    ((a : ℝ) / b) ^ q ≤ (3 / 2) ^ r := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- `q s ≥ p m + r` gives `(3/2)^s ≥ c 3^m`. -/
lemma main_term {p q r a b m s : ℕ} (hq : q ≠ 0) (hb : 0 < b) (h1 : 3 ^ q * 2 ^ p ≤ 3 ^ p)
    (h2 : a ^ q * 2 ^ r ≤ 3 ^ r * b ^ q) (hs : p * m + r ≤ q * s) :
    (a : ℝ) / b * 3 ^ m ≤ (3 / 2) ^ s := by
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq).mp ?_
  calc ((a : ℝ) / b * 3 ^ m) ^ q = (3 ^ q) ^ m * (a / b) ^ q := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m q]; ring
    _ ≤ ((3 / 2) ^ p) ^ m * (3 / 2) ^ r := by
        gcongr
        · exact three_pow_le h1
        · exact const_pow_le hb h2
    _ = (3 / 2) ^ (p * m + r) := by rw [← pow_mul, ← pow_add]
    _ ≤ (3 / 2) ^ (q * s) := pow_le_pow_right₀ (by norm_num) hs
    _ = ((3 / 2) ^ s) ^ q := by rw [← pow_mul, mul_comm]

lemma six_aux (m : ℕ) (hm : 150 ≤ m) : (6 ^ 10) ^ m * 10 ^ 60 ≤ 2 ^ (27 * m + 63) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m _ ih =>
    rw [pow_succ, show 27 * (m + 1) + 63 = (27 * m + 63) + 27 by ring, pow_add 2 (27 * m + 63) 27]
    calc _ = ((6 ^ 10) ^ m * 10 ^ 60) * 6 ^ 10 := by ring
      _ ≤ 2 ^ (27 * m + 63) * 2 ^ 27 := Nat.mul_le_mul ih (by norm_num)

lemma six_le {m s : ℕ} (hm : 150 ≤ m) (hs : 27 * m + 63 ≤ 10 * s) :
    (6 : ℝ) ^ m * 10 ^ 6 ≤ 2 ^ s := by
  have : 6 ^ m * 10 ^ 6 ≤ 2 ^ s := by
    refine (Nat.pow_le_pow_iff_left (n := 10) (by norm_num)).mp ?_
    calc (6 ^ m * 10 ^ 6) ^ 10 = (6 ^ 10) ^ m * 10 ^ 60 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m 10]
      _ ≤ 2 ^ (27 * m + 63) := six_aux m hm
      _ ≤ 2 ^ (10 * s) := Nat.pow_le_pow_right (by norm_num) hs
      _ = (2 ^ s) ^ 10 := by rw [← pow_mul, mul_comm]
  exact_mod_cast this

/-- **The threshold for every `m ≥ 150`.** -/
theorem threshold_of_le {m s : ℕ} (hm : 150 ≤ m) (hs : 25781 * m + 60786 ≤ 9515 * s) :
    epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 := by
  have X := main_term (p := 25781) (q := 9515) (r := 60786) (a := 400004) (b := 30000) (m := m) (s := s)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) hs
  have Y := six_le hm (show 27 * m + 63 ≤ 10 * s by omega)
  have s200 : 200 ≤ s := by omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have x0 : (0 : ℝ) < (3 / 2) ^ s := by positivity
  have inv : ((2 : ℝ) / 3) ^ s = 1 / (3 / 2) ^ s := by
    rw [eq_div_iff x0.ne', ← mul_pow]; norm_num
  have t1 : (108 / 125 : ℝ) ^ s ≤ 1 / 10 ^ 8 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) s200).trans (by norm_num)
  have y2 : (2 : ℝ) ^ k * 10 ^ 8 ≤ 3 ^ (k + 1) := by
    have a : (10 : ℝ) ^ 8 ≤ (3 / 2) ^ k :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 100 ≤ k by omega))
    have b : (2 : ℝ) ^ k * (3 / 2) ^ k = 3 ^ k := by rw [← mul_pow]; norm_num
    have c : (0 : ℝ) < 3 ^ k := by positivity
    calc (2 : ℝ) ^ k * 10 ^ 8 ≤ 2 ^ k * (3 / 2) ^ k := by gcongr
      _ ≤ 3 ^ (k + 1) := by rw [b, pow_succ]; linarith
  have t2 : ((189 / 20) * (2 : ℝ) ^ k + (5 / 6) * 3 ^ (k + 1)) * (2 / 3) ^ s ≤
      1 / 16 - 6 / 10 ^ 7 := by
    rw [inv, mul_one_div, div_le_iff₀ x0]
    have X' : (400004 / 30000 : ℝ) * 3 ^ (k + 1) ≤ (3 / 2) ^ s := by exact_mod_cast X
    clear X inv hs Y t1
    generalize (3 / 2 : ℝ) ^ s = W at *
    generalize (3 : ℝ) ^ (k + 1) = V at *
    generalize (2 : ℝ) ^ k = U at *
    linarith
  have t3 : (2 : ℝ) ^ k * 3 ^ (k + 1 + 1) / 2 ^ (s + 2) ≤ 4 / 10 ^ 7 := by
    have e : (2 : ℝ) ^ k * 3 ^ (k + 1 + 1) = 3 / 2 * 6 ^ (k + 1) := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]; ring
    rw [div_le_iff₀ (by positivity), e, pow_add 2 s 2]
    have : (0 : ℝ) < 2 ^ s := by positivity
    linarith
  have pos : (0 : ℝ) < (2 / 3) ^ (k + 1) := by positivity
  unfold epeakE
  rw [Nat.add_sub_cancel]
  linarith

theorem s1_spec (m : ℕ) : 25781 * m + 60786 ≤ 9515 * s1 m := by unfold s1; omega

theorem threshold_all {m : ℕ} (hm : 150 ≤ m) :
    epeakE (s1 m) m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 := threshold_of_le hm (s1_spec m)

theorem epeakE_lt_of_ge {m s : ℕ} (hm : 150 ≤ m) (hs : s1 m ≤ s) :
    epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 :=
  (epeakE_antitone hs).trans_lt (threshold_all hm)

/-- The consumer, for every `m ≥ 150`. -/
theorem dc_neg_of_s1_le {m s delta : ℕ} {G dc : ℝ} (hm : 150 ≤ m) (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m)) + epeakE s m)
    (hs : s1 m ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs (threshold_all hm)

/-- A criterion for failure of the threshold. -/
theorem not_threshold {m s : ℕ} (h : 3 ^ s * (3 * 3 ^ m + 8 * 2 ^ m) ≤ 40 * 3 ^ m * 3 ^ m * 2 ^ s) :
    ¬ epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 := by
  have h' : (3 : ℝ) ^ s * (3 * 3 ^ m + 8 * 2 ^ m) ≤ 40 * 3 ^ m * 3 ^ m * 2 ^ s := by exact_mod_cast h
  have lo : (5 / 6) * 3 ^ m * (2 / 3 : ℝ) ^ s ≤ epeakE s m := by
    unfold epeakE
    have a : (0 : ℝ) ≤ 695 / 416 * (108 / 125) ^ s := by positivity
    have b : (0 : ℝ) ≤ (189 / 20) * 2 ^ (m - 1) * (2 / 3) ^ s := by positivity
    have c : (0 : ℝ) ≤ 2 ^ (m - 1) * 3 ^ (m + 1) / 2 ^ (s + 2) := by positivity
    linarith
  refine not_lt.mpr (le_trans ?_ lo)
  rw [div_pow, div_pow]
  have a3 : (0 : ℝ) < 3 ^ m := by positivity
  have b3 : (0 : ℝ) < 3 ^ s := by positivity
  rw [show (1 + 8 / 3 * ((2 : ℝ) ^ m / 3 ^ m)) / 16 = (3 * 3 ^ m + 8 * 2 ^ m) / (48 * 3 ^ m) by
    field_simp; norm_num, show 5 / 6 * (3 : ℝ) ^ m * (2 ^ s / 3 ^ s) = 5 * 3 ^ m * 2 ^ s / (6 * 3 ^ s) by
    field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The value `s1 m` is the least possible one for `150 ≤ m < 3000`. -/
theorem s1_minimal {m s : ℕ} (hm : 150 ≤ m) (hm' : m < 3000) (hs : s < s1 m) :
    ¬ epeakE s m < (1 + (8 / 3) * (2 / 3) ^ m) / 16 := by
  have key : ((List.range 3000).all fun m => decide (m < 150) || decide (3 ^ (s1 m - 1) *
      (3 * 3 ^ m + 8 * 2 ^ m) ≤ 40 * 3 ^ m * 3 ^ m * 2 ^ (s1 m - 1))) = true := by decide +kernel
  have k := List.all_eq_true.mp key m (List.mem_range.mpr hm')
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at k
  have k' := not_threshold (k.resolve_left (by omega))
  exact fun h => k' ((epeakE_antitone (show s ≤ s1 m - 1 by omega)).trans_lt h)

/-- The values asked for in the block `m = 368, …, 375`. -/
theorem s1_block : (List.range 8).map (fun i => s1 (368 + i)) =
    [1004, 1007, 1009, 1012, 1015, 1018, 1020, 1023] := by decide

end CollatzConjecture.EPeakDcThresholdsAll
