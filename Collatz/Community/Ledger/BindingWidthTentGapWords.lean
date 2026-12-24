import Mathlib

namespace CollatzConjecture.BindingWidthTentGapWords

/-!
Abstract exact-rational finite algebra for the SplitMu510 binding
dictionary: `c(s,A) = 25A - (549/100)s`, binding `|c| <= 1049/40`.
Width tent, centre/C gap words and chord (AP) deviations.
Persistence/Gamma/coverage are NOT established; no Collatz identification.
All stated values were exact-verified in Python Fractions before drafting
and agree as stated; no false form was found.
-/

def binding : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]
def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1
def sortedC : List ℚ := [(-2441/100 : ℚ), (-1191/50 : ℚ), (-2137/100 : ℚ), (-1039/50 : ℚ), (-473/25 : ℚ), (-1833/100 : ℚ), (-397/25 : ℚ), (-1529/100 : ℚ), (-321/25 : ℚ), (-49/4 : ℚ), (-1039/100 : ℚ), (-49/5 : ℚ), (-147/20 : ℚ), (-169/25 : ℚ), (-49/10 : ℚ), (-431/100 : ℚ), (-93/50 : ℚ), (-127/100 : ℚ), (59/100 : ℚ), (59/50 : ℚ), (363/100 : ℚ), (211/50 : ℚ), (152/25 : ℚ), (667/100 : ℚ), (228/25 : ℚ), (971/100 : ℚ), (304/25 : ℚ), (51/4 : ℚ), (1461/100 : ℚ), (76/5 : ℚ), (353/20 : ℚ), (456/25 : ℚ), (201/10 : ℚ), (2069/100 : ℚ), (1157/50 : ℚ), (2373/100 : ℚ), (2559/100 : ℚ), (1309/50 : ℚ)]
def centres : List ℚ := [(-4823/200 : ℚ), (-843/40 : ℚ), (-149/8 : ℚ), (-3117/200 : ℚ), (-2509/200 : ℚ), (-2019/200 : ℚ), (-1411/200 : ℚ), (-921/200 : ℚ), (-313/200 : ℚ), (177/200 : ℚ), (157/40 : ℚ), (51/8 : ℚ), (1883/200 : ℚ), (2491/200 : ℚ), (2981/200 : ℚ), (3589/200 : ℚ), (4079/200 : ℚ), (4687/200 : ℚ), (5177/200 : ℚ)]
def centreGaps : List ℚ := [(76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ), (76/25 : ℚ), (49/20 : ℚ)]
def cGaps : List ℚ := [(59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ), (49/20 : ℚ), (59/100 : ℚ), (93/50 : ℚ), (59/100 : ℚ)]
def devCentre : List ℚ := [(0 : ℚ), (59/225 : ℚ), (-59/900 : ℚ), (59/300 : ℚ), (413/900 : ℚ), (59/450 : ℚ), (59/150 : ℚ), (59/900 : ℚ), (59/180 : ℚ), (0 : ℚ), (59/225 : ℚ), (-59/900 : ℚ), (59/300 : ℚ), (413/900 : ℚ), (59/450 : ℚ), (59/150 : ℚ), (59/900 : ℚ), (59/180 : ℚ), (0 : ℚ)]
def chordC : List ℚ := [(-2441/100 : ℚ), (-42629/1850 : ℚ), (-80199/3700 : ℚ), (-3757/185 : ℚ), (-70081/3700 : ℚ), (-32511/1850 : ℚ), (-59963/3700 : ℚ), (-13726/925 : ℚ), (-9969/740 : ℚ), (-22393/1850 : ℚ), (-39727/3700 : ℚ), (-8667/925 : ℚ), (-29609/3700 : ℚ), (-491/74 : ℚ), (-19491/3700 : ℚ), (-3608/925 : ℚ), (-9373/3700 : ℚ), (-2157/1850 : ℚ), (149/740 : ℚ), (1451/925 : ℚ), (10863/3700 : ℚ), (7961/1850 : ℚ), (20981/3700 : ℚ), (1302/185 : ℚ), (31099/3700 : ℚ), (18079/1850 : ℚ), (41217/3700 : ℚ), (11569/925 : ℚ), (10267/740 : ℚ), (28197/1850 : ℚ), (61453/3700 : ℚ), (16628/925 : ℚ), (71571/3700 : ℚ), (7663/370 : ℚ), (81689/3700 : ℚ), (21687/925 : ℚ), (91807/3700 : ℚ), (1309/50 : ℚ)]
def devC : List ℚ := [(0 : ℚ), (-719/925 : ℚ), (113/370 : ℚ), (-873/1850 : ℚ), (77/3700 : ℚ), (-2799/3700 : ℚ), (1207/3700 : ℚ), (-1669/3700 : ℚ), (2337/3700 : ℚ), (-539/3700 : ℚ), (321/925 : ℚ), (-398/925 : ℚ), (1207/1850 : ℚ), (-231/1850 : ℚ), (1361/3700 : ℚ), (-303/740 : ℚ), (2491/3700 : ℚ), (-77/740 : ℚ), (719/1850 : ℚ), (-719/1850 : ℚ), (642/925 : ℚ), (-77/925 : ℚ), (303/740 : ℚ), (-1361/3700 : ℚ), (529/740 : ℚ), (-231/3700 : ℚ), (151/148 : ℚ), (899/3700 : ℚ), (1361/1850 : ℚ), (-77/1850 : ℚ), (963/925 : ℚ), (244/925 : ℚ), (2799/3700 : ℚ), (-77/3700 : ℚ), (3929/3700 : ℚ), (1053/3700 : ℚ), (719/925 : ℚ), (0 : ℚ)]

/-- Width tent `W(rho) = R_hi - R_lo` in its two linear pieces. -/
def W (rho : ℚ) : ℚ := if rho ≤ 50 / 9 then 41 * rho - 225 else 225 - 40 * rho

theorem binding_characterization :
    ((List.range 18).flatMap fun i => (List.range (i + 9)).map fun A => (i + 8, A)).filter
        (fun p => decide (|c100 p| ≤ 2622)) = binding ∧ binding.length = 38 := by
  decide +kernel

theorem sortedC_perm : List.Perm (binding.map (fun p => (c100 p : ℚ) / 100)) sortedC := by
  decide +kernel

theorem centres_eq :
    centres = (List.range 19).map (fun i => (sortedC[2 * i]?.getD 0 + sortedC[2 * i + 1]?.getD 0) / 2) := by
  decide +kernel

theorem centre_gaps_eq :
    centreGaps = (List.range 18).map (fun i => centres[i + 1]?.getD 0 - centres[i]?.getD 0) ∧
    centreGaps = [76/25, 49/20, 76/25, 76/25, 49/20, 76/25, 49/20, 76/25, 49/20,
                  76/25, 49/20, 76/25, 76/25, 49/20, 76/25, 49/20, 76/25, 49/20] := by
  decide +kernel

/-- Centre gap word is `LSLLSLSLS` twice (`L = 76/25`, `S = 49/20`),
with transition counts LS 8, SL 7, LL 2, SS 0. -/
theorem centre_gap_word :
    centreGaps.take 9 = centreGaps.drop 9 ∧
    (centreGaps.zip centreGaps.tail).count (76/25, 49/20) = 8 ∧
    (centreGaps.zip centreGaps.tail).count (49/20, 76/25) = 7 ∧
    (centreGaps.zip centreGaps.tail).count (76/25, 76/25) = 2 ∧
    (centreGaps.zip centreGaps.tail).count (49/20, 49/20) = 0 := by
  decide +kernel

/-- C gap counts: `59/100` x19, `49/20` x10, `93/50` x8 (period-18 word
plus the final `59/100`). -/
theorem c_gap_counts :
    cGaps = (List.range 37).map (fun i => sortedC[i + 1]?.getD 0 - sortedC[i]?.getD 0) ∧
    cGaps.count (59/100) = 19 ∧ cGaps.count (49/20) = 10 ∧ cGaps.count (93/50) = 8 ∧
    cGaps.take 18 = (cGaps.drop 18).take 18 := by
  decide +kernel

/-- Centre chord deviation: period 9, max `413/900`, min `-59/900`,
sum `177/50`, L1 `1711/450`, mean gap `25/9`. -/
theorem centre_ap_deviation :
    centres = List.zipWith (· + ·)
      ((List.range 19).map (fun j => (-4823/200 : ℚ) + (j : ℚ) * (25/9))) devCentre ∧
    devCentre.take 9 = (devCentre.drop 9).take 9 ∧
    devCentre.sum = 177/50 ∧ ((devCentre.map fun x => |x|).sum) = 1711/450 ∧
    (∀ x ∈ devCentre, x ≤ 413/900 ∧ -59/900 ≤ x) ∧
    (413/900 : ℚ) ∈ devCentre ∧ (-59/900 : ℚ) ∈ devCentre ∧
    (centres[18]?.getD 0 - centres[0]?.getD 0) / 18 = 25/9 := by
  refine ⟨by decide +kernel, by norm_num [devCentre],
    by norm_num [devCentre], by norm_num [devCentre], ?_,
    by norm_num [devCentre], by norm_num [devCentre], by norm_num [centres]⟩
  decide +kernel

/-- C chord deviation: max `3929/3700`, min `-719/925`, L1 `605/37`. -/
theorem c_ap_deviation :
    sortedC = List.zipWith (· + ·) chordC devC ∧
    ((devC.map fun x => |x|).sum) = 605/37 ∧
    (∀ x ∈ devC, x ≤ 3929/3700 ∧ -719/925 ≤ x) ∧
    (3929/3700 : ℚ) ∈ devC ∧ (-719/925 : ℚ) ∈ devC := by
  refine ⟨by
    apply List.ext_getElem
    · decide
    · intro i hi _
      have hi38 : i < 38 := by simpa [sortedC] using hi
      interval_cases i <;> simp [sortedC, chordC, devC] <;> norm_num,
    by norm_num [devC], ?_,
    by norm_num [devC], by norm_num [devC]⟩
  decide +kernel

theorem tent_pieces :
    (∀ rho : ℚ, 225/41 ≤ rho → rho ≤ 50/9 → W rho = 41 * rho - 225) ∧
    (∀ rho : ℚ, 50/9 ≤ rho → rho ≤ 45/8 → W rho = 225 - 40 * rho) ∧
    W (225/41) = 0 ∧ W (45/8) = 0 ∧ W (50/9) = 25/9 ∧
    (∀ rho : ℚ, W rho ≤ 25/9) ∧
    (1/2 : ℚ) * (45/8 - 225/41) * (25/9) = 125/656 := by
  refine ⟨fun rho _ h2 => by simp [W, h2], fun rho h1 _ => ?_,
    by norm_num [W], by norm_num [W], by norm_num [W], ?_, by norm_num⟩
  · by_cases h : rho ≤ 50 / 9
    · have : rho = 50 / 9 := le_antisymm h h1
      norm_num [W, this]
    · simp [W, h]
  · intro rho
    unfold W; split_ifs with h <;> linarith

theorem tent_table :
    W (27/5) = -18/5 ∧ W (109/20) = -31/20 ∧ W (549/100) = 9/100 ∧
    W (11/2) = 1/2 ∧ W (50/9) = 25/9 ∧ W (28/5) = 1 ∧ W (45/8) = 0 := by
  norm_num [W]

theorem at_peak :
    125 - 18 * (50/9 : ℚ) = 25 ∧ 18 * (50/9 : ℚ) - 75 = 25 ∧
    23 * (50/9 : ℚ) - 100 = 250/9 ∧ 100 - 13 * (50/9 : ℚ) = 250/9 ∧
    150 - 22 * (50/9 : ℚ) = 250/9 := by
  norm_num

end CollatzConjecture.BindingWidthTentGapWords
