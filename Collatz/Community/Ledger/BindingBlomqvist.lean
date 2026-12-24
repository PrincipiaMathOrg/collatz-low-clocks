import Mathlib.Tactic

set_option maxRecDepth 10000

/-!
# Binding Blomqvist / gamma / eta2 / joint / AUC / Bowley-Moors

Exact finite algebra for the 38 binding pairs `c = 25*A - 549*s/100`,
`s in [8,25]`, `A in [0,s]`, `|c| <= 1049/40`. Integer-scaled
(`c100 = 100*c`); eta2 from (count, sum100) strata. Abstract finite
statement only; no persistence/Gamma claim. Coverage blocker
lean-647421c29819.
-/

namespace BindingBlomqvist

@[reducible] def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

@[reducible] def allPairs : List (ℕ × ℕ) :=
  (List.range 18).flatMap fun i =>
    let s := i + 8
    (List.range (s + 1)).map fun A => (s, A)

@[reducible] def bindingPairs : List (ℕ × ℕ) :=
  allPairs.filter fun p => |c100 p| ≤ 2622

theorem bindingPairs_eq : bindingPairs = [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)] := by decide
theorem binding_length : bindingPairs.length = 38 := by decide

@[reducible] def sortedC100 : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]
theorem sortedC100_perm : (bindingPairs.map c100).Perm sortedC100 := by decide
theorem total100 : (bindingPairs.map c100).sum = 4071 := by decide
theorem median100 : sortedC100[18]! + sortedC100[19]! = 177 := by decide

/-- Quadrant counts vs medians: s median 33/2 (2*s vs 33), c median
177/200 (2*c100 vs 177); A median 4. -/
theorem quadrants_s :
    (bindingPairs.filter fun p => 2 * p.1 < 33 ∧ 2 * c100 p < 177).length = 10 ∧
    (bindingPairs.filter fun p => 2 * p.1 < 33 ∧ 177 < 2 * c100 p).length = 9 ∧
    (bindingPairs.filter fun p => 33 < 2 * p.1 ∧ 2 * c100 p < 177).length = 9 ∧
    (bindingPairs.filter fun p => 33 < 2 * p.1 ∧ 177 < 2 * c100 p).length = 10 := by
  decide

theorem quadrants_A :
    (bindingPairs.filter fun p => p.2 < 4 ∧ 2 * c100 p < 177).length = 12 ∧
    (bindingPairs.filter fun p => p.2 < 4 ∧ 177 < 2 * c100 p).length = 6 ∧
    (bindingPairs.filter fun p => 4 < p.2 ∧ 2 * c100 p < 177).length = 3 ∧
    (bindingPairs.filter fun p => 4 < p.2 ∧ 177 < 2 * c100 p).length = 8 ∧
    (bindingPairs.filter fun p => p.2 = 4).length = 9 := by
  decide

theorem blomqvist_beta : ((10 + 10 - 9 - 9 : ℚ) / 38 = 1 / 19) ∧
    ((12 + 8 - 6 - 3 : ℚ) / 29 = 11 / 29) := by norm_num

/-- Ordered-pair concordant/discordant counts (twice the i<j counts). -/
@[reducible] def conc (key : ℕ × ℕ → ℤ) : ℕ :=
  (bindingPairs.product bindingPairs).filter (fun pq =>
    (key pq.1 - key pq.2) * (c100 pq.1 - c100 pq.2) > 0) |>.length
@[reducible] def disc (key : ℕ × ℕ → ℤ) : ℕ :=
  (bindingPairs.product bindingPairs).filter (fun pq =>
    (key pq.1 - key pq.2) * (c100 pq.1 - c100 pq.2) < 0) |>.length

theorem gamma_s : conc (fun p => p.1) = 708 ∧ disc (fun p => p.1) = 654 := by decide
theorem gamma_A : conc (fun p => p.2) = 820 ∧ disc (fun p => p.2) = 330 := by decide
theorem gamma_2A_s : conc (fun p => 2 * p.2 - p.1) = 804 ∧
    disc (fun p => 2 * p.2 - p.1) = 512 := by decide

theorem gamma_values :
    ((708 - 654 : ℚ) / (708 + 654) = 9 / 227) ∧ ((708 - 654 : ℚ) / 1406 = 27 / 703) ∧
    ((820 - 330 : ℚ) / (820 + 330) = 49 / 115) ∧ ((820 - 330 : ℚ) / 1406 = 245 / 703) ∧
    ((804 - 512 : ℚ) / (804 + 512) = 73 / 329) ∧ ((804 - 512 : ℚ) / 1406 = 146 / 703) := by
  norm_num

/-- eta2 from (count, sum100) strata: SS_between / SS_total, scaled. -/
@[reducible] def eta2Of (st : List (ℕ × ℤ)) : ℚ :=
  ((st.map fun g => (g.2 : ℚ) ^ 2 / g.1).sum - 4071 ^ 2 / 38) /
    (3350081609 / 38)

@[reducible] def strata_s14 : List (ℕ × ℤ) := [(2, 2128), (2, 1030), (2, -68), (2, -1166), (3, 354), (2, 1638), (2, 540), (2, -558), (4, -2940), (5, 2423), (4, 2668), (4, 472), (2, -676), (2, -1774)]
theorem eta2_s14 : eta2Of strata_s14 = 2222570437 / 16750408045 := by norm_num [eta2Of, strata_s14]
@[reducible] def strata_s15 : List (ℕ × ℤ) := [(2, 1030), (2, -68), (2, -1166), (3, 354), (2, 1638), (2, 540), (2, -558), (2, -1656), (4, 962), (5, 1325), (4, 1570), (2, 422), (2, -676), (2, -1774), (2, 2128)]
theorem eta2_s15 : eta2Of strata_s15 = 49868607 / 478583087 := by norm_num [eta2Of, strata_s15]
@[reducible] def strata_s16 : List (ℕ × ℤ) := [(2, -68), (2, -1166), (3, 354), (2, 1638), (2, 540), (2, -558), (2, -1656), (2, 2246), (4, -136), (5, 227), (2, 1520), (2, 422), (2, -676), (2, -1774), (2, 2128), (2, 1030)]
theorem eta2_s16 : eta2Of strata_s16 = 2219199837 / 16750408045 := by norm_num [eta2Of, strata_s16]
@[reducible] def strata_s17 : List (ℕ × ℤ) := [(2, -1166), (3, 354), (2, 1638), (2, 540), (2, -558), (2, -1656), (2, 2246), (2, 1148), (4, -1234), (3, 177), (2, 1520), (2, 422), (2, -676), (2, -1774), (2, 2128), (2, 1030), (2, -68)]
theorem eta2_s17 : eta2Of strata_s17 = 483175827 / 3350081609 := by norm_num [eta2Of, strata_s17]
@[reducible] def strata_d3 : List (ℕ × ℤ) := [(12, 1847), (13, 3857), (13, -1633)]
theorem eta2_d3 : eta2Of strata_d3 = 3549756289 / 261306365502 := by norm_num [eta2Of, strata_d3]
@[reducible] def strata_d4 : List (ℕ × ℤ) := [(8, -2223), (8, 3140), (11, 4229), (11, -1075)]
theorem eta2_d4 : eta2Of strata_d4 = 751193427 / 21057655828 := by norm_num [eta2Of, strata_d4]
@[reducible] def strata_d5 : List (ℕ × ℤ) := [(7, -1429), (7, 2600), (8, 1924), (9, 150), (7, 826)]
theorem eta2_d5 : eta2Of strata_d5 = 368141811 / 23450571263 := by norm_num [eta2Of, strata_d5]
@[reducible] def strata_d6 : List (ℕ × ℤ) := [(7, 3267), (8, 2777), (7, -2341), (5, -1420), (5, 1080), (6, 708)]
theorem eta2_d6 : eta2Of strata_d6 = 3783148105 / 93802285052 := by norm_num [eta2Of, strata_d6]
@[reducible] def strata_jointA2 : List (ℕ × ℤ) := [(1, -1892), (1, -2441), (3, -1470), (3, -3117), (5, -930), (5, 1815), (5, 590), (4, 472), (4, 3884), (4, 1688), (1, 1824), (2, 3648)]
theorem eta2_jointA2 : eta2Of strata_jointA2 = 1082340485 / 3350081609 := by norm_num [eta2Of, strata_jointA2]
@[reducible] def strata_jointA4 : List (ℕ × ℤ) := [(1, -1892), (1, -2441), (2, -980), (2, -2078), (1, -490), (1, -1039), (2, -372), (3, 1089), (3, -558), (2, 726), (2, 236), (2, -862), (3, 354), (2, 1334), (2, 844), (2, -254), (2, 3040), (2, 1942), (1, 1824), (1, 1275), (1, 2373)]
theorem eta2_jointA4 : eta2Of strata_jointA4 = 1242685817 / 3350081609 := by norm_num [eta2Of, strata_jointA4]
@[reducible] def strata_A : List (ℕ × ℤ) := [(2, -4333), (6, -4587), (10, 885), (9, 1062), (8, 5572), (3, 5472)]
theorem eta2_A : eta2Of strata_A = 1007894438 / 3350081609 := by norm_num [eta2Of, strata_A]

theorem eta2_ordering :
    eta2Of strata_s15 < eta2Of strata_s16 ∧ eta2Of strata_s16 < eta2Of strata_s14 ∧
    eta2Of strata_s14 < eta2Of strata_s17 ∧ eta2Of strata_s17 < 3 / 20 := by
  rw [eta2_s15, eta2_s16, eta2_s14, eta2_s17]; norm_num

theorem eta2_d_ordering :
    eta2Of strata_d3 < eta2Of strata_d5 ∧ eta2Of strata_d5 < eta2Of strata_d4 ∧
    eta2Of strata_d4 < eta2Of strata_d6 ∧ eta2Of strata_d6 < 1 / 20 := by
  rw [eta2_d3, eta2_d5, eta2_d4, eta2_d6]; norm_num

theorem within_A_share : 1 - eta2Of strata_A = 2342187171 / 3350081609 := by
  rw [eta2_A]; norm_num

/-- Sign AUC doubled score: 2*sum over pos/neg pairs of [key pos > key neg]
+ [equal]; denominator 2*20*18 = 720. -/
@[reducible] def auc2 (key : ℕ × ℕ → ℤ) : ℕ :=
  ((bindingPairs.filter fun p => 0 < c100 p).product
    (bindingPairs.filter fun p => c100 p < 0)).map (fun pq =>
      if key pq.2 < key pq.1 then 2 else if key pq.1 = key pq.2 then 1 else 0) |>.sum

theorem auc_counts :
    auc2 (fun p => 2 * p.2 - p.1) = 506 ∧ auc2 (fun p => p.2) = 504 ∧
    auc2 (fun p => p.1 + p.2) = 383 ∧ auc2 (fun p => p.1) = 348 ∧
    auc2 (fun p => p.1 - p.2) = 294 := by decide

theorem auc_values :
    (506 : ℚ) / 720 = 253 / 360 ∧ (504 : ℚ) / 720 = 7 / 10 ∧
    (383 : ℚ) / 720 = 383 / 720 ∧ (348 : ℚ) / 720 = 29 / 60 ∧
    (294 : ℚ) / 720 = 49 / 120 := by norm_num

/-- Quartiles from pair means pm (200*pm list values): q1 = -2509/200,
median 177/200, q3 = 342/25 = 2736/200. -/
theorem bowley_moors :
    ((2736 - 2509 - 2 * 177 : ℚ) / (2736 + 2509) = -127 / 5245) ∧
    (2196 : ℚ) / 5245 = 2196 / 5245 := by norm_num

end BindingBlomqvist
