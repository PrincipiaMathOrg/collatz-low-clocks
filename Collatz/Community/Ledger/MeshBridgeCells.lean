/-! Mesh bridge cells (lean-d4432b120f05), source tcejvan19 n-7b5772317f.
Exact straight-cell contacts for R=27/81/9 on guarded Middle progressions.
Shield/Floor/Kept/Live/Checked/Six/Paid premises are NOT proved here;
crossed-cell clocks are not specified in the delegated goal and are not
invented. This is contact arithmetic only: no tile, callback, or Collatz
closure is claimed. -/
namespace CollatzConjecture.MeshBridgeCells

/-- Shortcut Collatz map. -/
def T (x : Nat) : Nat := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Iterated shortcut map, first step innermost. -/
def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem step_even {a s z : Nat} (ha : a % 2 = 0) (hs : s % 2 = 0) :
    T (a + s * z) = a / 2 + (s / 2) * z := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have h1 : (2 * a') / 2 = a' := by omega
  have h2 : (2 * s') / 2 = s' := by omega
  rw [h1, h2, Nat.mul_assoc 2 s' z]; generalize s' * z = w
  unfold T; rw [ite_eq_right (by omega)]; omega

theorem step_odd {a s z : Nat} (ha : a % 2 = 1) (hs : s % 2 = 0) :
    T (a + s * z) = (3 * a + 1) / 2 + (3 * s / 2) * z := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have h1 : (3 * (2 * a' + 1) + 1) / 2 = 3 * a' + 2 := by omega
  have h2 : 3 * (2 * s') / 2 = 3 * s' := by omega
  rw [h1, h2, Nat.mul_assoc 2 s' z, Nat.mul_assoc 3 s' z]
  generalize s' * z = w
  unfold T; rw [ite_eq_left (by omega)]; omega

theorem cell27_lower_B (z : Nat) : iter 14 (489999250 + 509607936 * z) = 7267445 + 7558272 * z := by
  have h1 : T (489999250 + 509607936 * z) = 244999625 + 254803968 * z := step_even (by decide) (by decide)
  have h2 : T (244999625 + 254803968 * z) = 367499438 + 382205952 * z := step_odd (by decide) (by decide)
  have h3 : T (367499438 + 382205952 * z) = 183749719 + 191102976 * z := step_even (by decide) (by decide)
  have h4 : T (183749719 + 191102976 * z) = 275624579 + 286654464 * z := step_odd (by decide) (by decide)
  have h5 : T (275624579 + 286654464 * z) = 413436869 + 429981696 * z := step_odd (by decide) (by decide)
  have h6 : T (413436869 + 429981696 * z) = 620155304 + 644972544 * z := step_odd (by decide) (by decide)
  have h7 : T (620155304 + 644972544 * z) = 310077652 + 322486272 * z := step_even (by decide) (by decide)
  have h8 : T (310077652 + 322486272 * z) = 155038826 + 161243136 * z := step_even (by decide) (by decide)
  have h9 : T (155038826 + 161243136 * z) = 77519413 + 80621568 * z := step_even (by decide) (by decide)
  have h10 : T (77519413 + 80621568 * z) = 116279120 + 120932352 * z := step_odd (by decide) (by decide)
  have h11 : T (116279120 + 120932352 * z) = 58139560 + 60466176 * z := step_even (by decide) (by decide)
  have h12 : T (58139560 + 60466176 * z) = 29069780 + 30233088 * z := step_even (by decide) (by decide)
  have h13 : T (29069780 + 30233088 * z) = 14534890 + 15116544 * z := step_even (by decide) (by decide)
  have h14 : T (14534890 + 15116544 * z) = 7267445 + 7558272 * z := step_even (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

theorem cell27_lower_c (z : Nat) : iter 14 (18148114 + 18874368 * z) = 7267445 + 7558272 * z := by
  have h1 : T (18148114 + 18874368 * z) = 9074057 + 9437184 * z := step_even (by decide) (by decide)
  have h2 : T (9074057 + 9437184 * z) = 13611086 + 14155776 * z := step_odd (by decide) (by decide)
  have h3 : T (13611086 + 14155776 * z) = 6805543 + 7077888 * z := step_even (by decide) (by decide)
  have h4 : T (6805543 + 7077888 * z) = 10208315 + 10616832 * z := step_odd (by decide) (by decide)
  have h5 : T (10208315 + 10616832 * z) = 15312473 + 15925248 * z := step_odd (by decide) (by decide)
  have h6 : T (15312473 + 15925248 * z) = 22968710 + 23887872 * z := step_odd (by decide) (by decide)
  have h7 : T (22968710 + 23887872 * z) = 11484355 + 11943936 * z := step_even (by decide) (by decide)
  have h8 : T (11484355 + 11943936 * z) = 17226533 + 17915904 * z := step_odd (by decide) (by decide)
  have h9 : T (17226533 + 17915904 * z) = 25839800 + 26873856 * z := step_odd (by decide) (by decide)
  have h10 : T (25839800 + 26873856 * z) = 12919900 + 13436928 * z := step_even (by decide) (by decide)
  have h11 : T (12919900 + 13436928 * z) = 6459950 + 6718464 * z := step_even (by decide) (by decide)
  have h12 : T (6459950 + 6718464 * z) = 3229975 + 3359232 * z := step_even (by decide) (by decide)
  have h13 : T (3229975 + 3359232 * z) = 4844963 + 5038848 * z := step_odd (by decide) (by decide)
  have h14 : T (4844963 + 5038848 * z) = 7267445 + 7558272 * z := step_odd (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

theorem cell27_upper_B (z : Nat) : iter 21 (4409993249 + 4586471424 * z) = 4598930 + 4782969 * z := by
  have h1 : T (4409993249 + 4586471424 * z) = 6614989874 + 6879707136 * z := step_odd (by decide) (by decide)
  have h2 : T (6614989874 + 6879707136 * z) = 3307494937 + 3439853568 * z := step_even (by decide) (by decide)
  have h3 : T (3307494937 + 3439853568 * z) = 4961242406 + 5159780352 * z := step_odd (by decide) (by decide)
  have h4 : T (4961242406 + 5159780352 * z) = 2480621203 + 2579890176 * z := step_even (by decide) (by decide)
  have h5 : T (2480621203 + 2579890176 * z) = 3720931805 + 3869835264 * z := step_odd (by decide) (by decide)
  have h6 : T (3720931805 + 3869835264 * z) = 5581397708 + 5804752896 * z := step_odd (by decide) (by decide)
  have h7 : T (5581397708 + 5804752896 * z) = 2790698854 + 2902376448 * z := step_even (by decide) (by decide)
  have h8 : T (2790698854 + 2902376448 * z) = 1395349427 + 1451188224 * z := step_even (by decide) (by decide)
  have h9 : T (1395349427 + 1451188224 * z) = 2093024141 + 2176782336 * z := step_odd (by decide) (by decide)
  have h10 : T (2093024141 + 2176782336 * z) = 3139536212 + 3265173504 * z := step_odd (by decide) (by decide)
  have h11 : T (3139536212 + 3265173504 * z) = 1569768106 + 1632586752 * z := step_even (by decide) (by decide)
  have h12 : T (1569768106 + 1632586752 * z) = 784884053 + 816293376 * z := step_even (by decide) (by decide)
  have h13 : T (784884053 + 816293376 * z) = 1177326080 + 1224440064 * z := step_odd (by decide) (by decide)
  have h14 : T (1177326080 + 1224440064 * z) = 588663040 + 612220032 * z := step_even (by decide) (by decide)
  have h15 : T (588663040 + 612220032 * z) = 294331520 + 306110016 * z := step_even (by decide) (by decide)
  have h16 : T (294331520 + 306110016 * z) = 147165760 + 153055008 * z := step_even (by decide) (by decide)
  have h17 : T (147165760 + 153055008 * z) = 73582880 + 76527504 * z := step_even (by decide) (by decide)
  have h18 : T (73582880 + 76527504 * z) = 36791440 + 38263752 * z := step_even (by decide) (by decide)
  have h19 : T (36791440 + 38263752 * z) = 18395720 + 19131876 * z := step_even (by decide) (by decide)
  have h20 : T (18395720 + 19131876 * z) = 9197860 + 9565938 * z := step_even (by decide) (by decide)
  have h21 : T (9197860 + 9565938 * z) = 4598930 + 4782969 * z := step_even (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]

theorem cell27_upper_c (z : Nat) : iter 21 (163333025 + 169869312 * z) = 4598930 + 4782969 * z := by
  have h1 : T (163333025 + 169869312 * z) = 244999538 + 254803968 * z := step_odd (by decide) (by decide)
  have h2 : T (244999538 + 254803968 * z) = 122499769 + 127401984 * z := step_even (by decide) (by decide)
  have h3 : T (122499769 + 127401984 * z) = 183749654 + 191102976 * z := step_odd (by decide) (by decide)
  have h4 : T (183749654 + 191102976 * z) = 91874827 + 95551488 * z := step_even (by decide) (by decide)
  have h5 : T (91874827 + 95551488 * z) = 137812241 + 143327232 * z := step_odd (by decide) (by decide)
  have h6 : T (137812241 + 143327232 * z) = 206718362 + 214990848 * z := step_odd (by decide) (by decide)
  have h7 : T (206718362 + 214990848 * z) = 103359181 + 107495424 * z := step_even (by decide) (by decide)
  have h8 : T (103359181 + 107495424 * z) = 155038772 + 161243136 * z := step_odd (by decide) (by decide)
  have h9 : T (155038772 + 161243136 * z) = 77519386 + 80621568 * z := step_even (by decide) (by decide)
  have h10 : T (77519386 + 80621568 * z) = 38759693 + 40310784 * z := step_even (by decide) (by decide)
  have h11 : T (38759693 + 40310784 * z) = 58139540 + 60466176 * z := step_odd (by decide) (by decide)
  have h12 : T (58139540 + 60466176 * z) = 29069770 + 30233088 * z := step_even (by decide) (by decide)
  have h13 : T (29069770 + 30233088 * z) = 14534885 + 15116544 * z := step_even (by decide) (by decide)
  have h14 : T (14534885 + 15116544 * z) = 21802328 + 22674816 * z := step_odd (by decide) (by decide)
  have h15 : T (21802328 + 22674816 * z) = 10901164 + 11337408 * z := step_even (by decide) (by decide)
  have h16 : T (10901164 + 11337408 * z) = 5450582 + 5668704 * z := step_even (by decide) (by decide)
  have h17 : T (5450582 + 5668704 * z) = 2725291 + 2834352 * z := step_even (by decide) (by decide)
  have h18 : T (2725291 + 2834352 * z) = 4087937 + 4251528 * z := step_odd (by decide) (by decide)
  have h19 : T (4087937 + 4251528 * z) = 6131906 + 6377292 * z := step_odd (by decide) (by decide)
  have h20 : T (6131906 + 6377292 * z) = 3065953 + 3188646 * z := step_even (by decide) (by decide)
  have h21 : T (3065953 + 3188646 * z) = 4598930 + 4782969 * z := step_odd (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]

theorem cell81_lower_B (z : Nat) : iter 15 (4281814738 + 6115295232 * z) = 95258879 + 136048896 * z := by
  have h1 : T (4281814738 + 6115295232 * z) = 2140907369 + 3057647616 * z := step_even (by decide) (by decide)
  have h2 : T (2140907369 + 3057647616 * z) = 3211361054 + 4586471424 * z := step_odd (by decide) (by decide)
  have h3 : T (3211361054 + 4586471424 * z) = 1605680527 + 2293235712 * z := step_even (by decide) (by decide)
  have h4 : T (1605680527 + 2293235712 * z) = 2408520791 + 3439853568 * z := step_odd (by decide) (by decide)
  have h5 : T (2408520791 + 3439853568 * z) = 3612781187 + 5159780352 * z := step_odd (by decide) (by decide)
  have h6 : T (3612781187 + 5159780352 * z) = 5419171781 + 7739670528 * z := step_odd (by decide) (by decide)
  have h7 : T (5419171781 + 7739670528 * z) = 8128757672 + 11609505792 * z := step_odd (by decide) (by decide)
  have h8 : T (8128757672 + 11609505792 * z) = 4064378836 + 5804752896 * z := step_even (by decide) (by decide)
  have h9 : T (4064378836 + 5804752896 * z) = 2032189418 + 2902376448 * z := step_even (by decide) (by decide)
  have h10 : T (2032189418 + 2902376448 * z) = 1016094709 + 1451188224 * z := step_even (by decide) (by decide)
  have h11 : T (1016094709 + 1451188224 * z) = 1524142064 + 2176782336 * z := step_odd (by decide) (by decide)
  have h12 : T (1524142064 + 2176782336 * z) = 762071032 + 1088391168 * z := step_even (by decide) (by decide)
  have h13 : T (762071032 + 1088391168 * z) = 381035516 + 544195584 * z := step_even (by decide) (by decide)
  have h14 : T (381035516 + 544195584 * z) = 190517758 + 272097792 * z := step_even (by decide) (by decide)
  have h15 : T (190517758 + 272097792 * z) = 95258879 + 136048896 * z := step_even (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem cell81_lower_c (z : Nat) : iter 15 (52861906 + 75497472 * z) = 95258879 + 136048896 * z := by
  have h1 : T (52861906 + 75497472 * z) = 26430953 + 37748736 * z := step_even (by decide) (by decide)
  have h2 : T (26430953 + 37748736 * z) = 39646430 + 56623104 * z := step_odd (by decide) (by decide)
  have h3 : T (39646430 + 56623104 * z) = 19823215 + 28311552 * z := step_even (by decide) (by decide)
  have h4 : T (19823215 + 28311552 * z) = 29734823 + 42467328 * z := step_odd (by decide) (by decide)
  have h5 : T (29734823 + 42467328 * z) = 44602235 + 63700992 * z := step_odd (by decide) (by decide)
  have h6 : T (44602235 + 63700992 * z) = 66903353 + 95551488 * z := step_odd (by decide) (by decide)
  have h7 : T (66903353 + 95551488 * z) = 100355030 + 143327232 * z := step_odd (by decide) (by decide)
  have h8 : T (100355030 + 143327232 * z) = 50177515 + 71663616 * z := step_even (by decide) (by decide)
  have h9 : T (50177515 + 71663616 * z) = 75266273 + 107495424 * z := step_odd (by decide) (by decide)
  have h10 : T (75266273 + 107495424 * z) = 112899410 + 161243136 * z := step_odd (by decide) (by decide)
  have h11 : T (112899410 + 161243136 * z) = 56449705 + 80621568 * z := step_even (by decide) (by decide)
  have h12 : T (56449705 + 80621568 * z) = 84674558 + 120932352 * z := step_odd (by decide) (by decide)
  have h13 : T (84674558 + 120932352 * z) = 42337279 + 60466176 * z := step_even (by decide) (by decide)
  have h14 : T (42337279 + 60466176 * z) = 63505919 + 90699264 * z := step_odd (by decide) (by decide)
  have h15 : T (63505919 + 90699264 * z) = 95258879 + 136048896 * z := step_odd (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem cell81_upper_B (z : Nat) : iter 23 (38536332641 + 55037657088 * z) = 90421514 + 129140163 * z := by
  have h1 : T (38536332641 + 55037657088 * z) = 57804498962 + 82556485632 * z := step_odd (by decide) (by decide)
  have h2 : T (57804498962 + 82556485632 * z) = 28902249481 + 41278242816 * z := step_even (by decide) (by decide)
  have h3 : T (28902249481 + 41278242816 * z) = 43353374222 + 61917364224 * z := step_odd (by decide) (by decide)
  have h4 : T (43353374222 + 61917364224 * z) = 21676687111 + 30958682112 * z := step_even (by decide) (by decide)
  have h5 : T (21676687111 + 30958682112 * z) = 32515030667 + 46438023168 * z := step_odd (by decide) (by decide)
  have h6 : T (32515030667 + 46438023168 * z) = 48772546001 + 69657034752 * z := step_odd (by decide) (by decide)
  have h7 : T (48772546001 + 69657034752 * z) = 73158819002 + 104485552128 * z := step_odd (by decide) (by decide)
  have h8 : T (73158819002 + 104485552128 * z) = 36579409501 + 52242776064 * z := step_even (by decide) (by decide)
  have h9 : T (36579409501 + 52242776064 * z) = 54869114252 + 78364164096 * z := step_odd (by decide) (by decide)
  have h10 : T (54869114252 + 78364164096 * z) = 27434557126 + 39182082048 * z := step_even (by decide) (by decide)
  have h11 : T (27434557126 + 39182082048 * z) = 13717278563 + 19591041024 * z := step_even (by decide) (by decide)
  have h12 : T (13717278563 + 19591041024 * z) = 20575917845 + 29386561536 * z := step_odd (by decide) (by decide)
  have h13 : T (20575917845 + 29386561536 * z) = 30863876768 + 44079842304 * z := step_odd (by decide) (by decide)
  have h14 : T (30863876768 + 44079842304 * z) = 15431938384 + 22039921152 * z := step_even (by decide) (by decide)
  have h15 : T (15431938384 + 22039921152 * z) = 7715969192 + 11019960576 * z := step_even (by decide) (by decide)
  have h16 : T (7715969192 + 11019960576 * z) = 3857984596 + 5509980288 * z := step_even (by decide) (by decide)
  have h17 : T (3857984596 + 5509980288 * z) = 1928992298 + 2754990144 * z := step_even (by decide) (by decide)
  have h18 : T (1928992298 + 2754990144 * z) = 964496149 + 1377495072 * z := step_even (by decide) (by decide)
  have h19 : T (964496149 + 1377495072 * z) = 1446744224 + 2066242608 * z := step_odd (by decide) (by decide)
  have h20 : T (1446744224 + 2066242608 * z) = 723372112 + 1033121304 * z := step_even (by decide) (by decide)
  have h21 : T (723372112 + 1033121304 * z) = 361686056 + 516560652 * z := step_even (by decide) (by decide)
  have h22 : T (361686056 + 516560652 * z) = 180843028 + 258280326 * z := step_even (by decide) (by decide)
  have h23 : T (180843028 + 258280326 * z) = 90421514 + 129140163 * z := step_even (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

theorem cell81_upper_c (z : Nat) : iter 23 (475757153 + 679477248 * z) = 90421514 + 129140163 * z := by
  have h1 : T (475757153 + 679477248 * z) = 713635730 + 1019215872 * z := step_odd (by decide) (by decide)
  have h2 : T (713635730 + 1019215872 * z) = 356817865 + 509607936 * z := step_even (by decide) (by decide)
  have h3 : T (356817865 + 509607936 * z) = 535226798 + 764411904 * z := step_odd (by decide) (by decide)
  have h4 : T (535226798 + 764411904 * z) = 267613399 + 382205952 * z := step_even (by decide) (by decide)
  have h5 : T (267613399 + 382205952 * z) = 401420099 + 573308928 * z := step_odd (by decide) (by decide)
  have h6 : T (401420099 + 573308928 * z) = 602130149 + 859963392 * z := step_odd (by decide) (by decide)
  have h7 : T (602130149 + 859963392 * z) = 903195224 + 1289945088 * z := step_odd (by decide) (by decide)
  have h8 : T (903195224 + 1289945088 * z) = 451597612 + 644972544 * z := step_even (by decide) (by decide)
  have h9 : T (451597612 + 644972544 * z) = 225798806 + 322486272 * z := step_even (by decide) (by decide)
  have h10 : T (225798806 + 322486272 * z) = 112899403 + 161243136 * z := step_even (by decide) (by decide)
  have h11 : T (112899403 + 161243136 * z) = 169349105 + 241864704 * z := step_odd (by decide) (by decide)
  have h12 : T (169349105 + 241864704 * z) = 254023658 + 362797056 * z := step_odd (by decide) (by decide)
  have h13 : T (254023658 + 362797056 * z) = 127011829 + 181398528 * z := step_even (by decide) (by decide)
  have h14 : T (127011829 + 181398528 * z) = 190517744 + 272097792 * z := step_odd (by decide) (by decide)
  have h15 : T (190517744 + 272097792 * z) = 95258872 + 136048896 * z := step_even (by decide) (by decide)
  have h16 : T (95258872 + 136048896 * z) = 47629436 + 68024448 * z := step_even (by decide) (by decide)
  have h17 : T (47629436 + 68024448 * z) = 23814718 + 34012224 * z := step_even (by decide) (by decide)
  have h18 : T (23814718 + 34012224 * z) = 11907359 + 17006112 * z := step_even (by decide) (by decide)
  have h19 : T (11907359 + 17006112 * z) = 17861039 + 25509168 * z := step_odd (by decide) (by decide)
  have h20 : T (17861039 + 25509168 * z) = 26791559 + 38263752 * z := step_odd (by decide) (by decide)
  have h21 : T (26791559 + 38263752 * z) = 40187339 + 57395628 * z := step_odd (by decide) (by decide)
  have h22 : T (40187339 + 57395628 * z) = 60281009 + 86093442 * z := step_odd (by decide) (by decide)
  have h23 : T (60281009 + 86093442 * z) = 90421514 + 129140163 * z := step_odd (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

theorem cell9_lower_B (z : Nat) : iter 17 (112511890 + 169869312 * z) = 625772 + 944784 * z := by
  have h1 : T (112511890 + 169869312 * z) = 56255945 + 84934656 * z := step_even (by decide) (by decide)
  have h2 : T (56255945 + 84934656 * z) = 84383918 + 127401984 * z := step_odd (by decide) (by decide)
  have h3 : T (84383918 + 127401984 * z) = 42191959 + 63700992 * z := step_even (by decide) (by decide)
  have h4 : T (42191959 + 63700992 * z) = 63287939 + 95551488 * z := step_odd (by decide) (by decide)
  have h5 : T (63287939 + 95551488 * z) = 94931909 + 143327232 * z := step_odd (by decide) (by decide)
  have h6 : T (94931909 + 143327232 * z) = 142397864 + 214990848 * z := step_odd (by decide) (by decide)
  have h7 : T (142397864 + 214990848 * z) = 71198932 + 107495424 * z := step_even (by decide) (by decide)
  have h8 : T (71198932 + 107495424 * z) = 35599466 + 53747712 * z := step_even (by decide) (by decide)
  have h9 : T (35599466 + 53747712 * z) = 17799733 + 26873856 * z := step_even (by decide) (by decide)
  have h10 : T (17799733 + 26873856 * z) = 26699600 + 40310784 * z := step_odd (by decide) (by decide)
  have h11 : T (26699600 + 40310784 * z) = 13349800 + 20155392 * z := step_even (by decide) (by decide)
  have h12 : T (13349800 + 20155392 * z) = 6674900 + 10077696 * z := step_even (by decide) (by decide)
  have h13 : T (6674900 + 10077696 * z) = 3337450 + 5038848 * z := step_even (by decide) (by decide)
  have h14 : T (3337450 + 5038848 * z) = 1668725 + 2519424 * z := step_even (by decide) (by decide)
  have h15 : T (1668725 + 2519424 * z) = 2503088 + 3779136 * z := step_odd (by decide) (by decide)
  have h16 : T (2503088 + 3779136 * z) = 1251544 + 1889568 * z := step_even (by decide) (by decide)
  have h17 : T (1251544 + 1889568 * z) = 625772 + 944784 * z := step_even (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell9_lower_c (z : Nat) : iter 17 (12501298 + 18874368 * z) = 625772 + 944784 * z := by
  have h1 : T (12501298 + 18874368 * z) = 6250649 + 9437184 * z := step_even (by decide) (by decide)
  have h2 : T (6250649 + 9437184 * z) = 9375974 + 14155776 * z := step_odd (by decide) (by decide)
  have h3 : T (9375974 + 14155776 * z) = 4687987 + 7077888 * z := step_even (by decide) (by decide)
  have h4 : T (4687987 + 7077888 * z) = 7031981 + 10616832 * z := step_odd (by decide) (by decide)
  have h5 : T (7031981 + 10616832 * z) = 10547972 + 15925248 * z := step_odd (by decide) (by decide)
  have h6 : T (10547972 + 15925248 * z) = 5273986 + 7962624 * z := step_even (by decide) (by decide)
  have h7 : T (5273986 + 7962624 * z) = 2636993 + 3981312 * z := step_even (by decide) (by decide)
  have h8 : T (2636993 + 3981312 * z) = 3955490 + 5971968 * z := step_odd (by decide) (by decide)
  have h9 : T (3955490 + 5971968 * z) = 1977745 + 2985984 * z := step_even (by decide) (by decide)
  have h10 : T (1977745 + 2985984 * z) = 2966618 + 4478976 * z := step_odd (by decide) (by decide)
  have h11 : T (2966618 + 4478976 * z) = 1483309 + 2239488 * z := step_even (by decide) (by decide)
  have h12 : T (1483309 + 2239488 * z) = 2224964 + 3359232 * z := step_odd (by decide) (by decide)
  have h13 : T (2224964 + 3359232 * z) = 1112482 + 1679616 * z := step_even (by decide) (by decide)
  have h14 : T (1112482 + 1679616 * z) = 556241 + 839808 * z := step_even (by decide) (by decide)
  have h15 : T (556241 + 839808 * z) = 834362 + 1259712 * z := step_odd (by decide) (by decide)
  have h16 : T (834362 + 1259712 * z) = 417181 + 629856 * z := step_even (by decide) (by decide)
  have h17 : T (417181 + 629856 * z) = 625772 + 944784 * z := step_odd (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

theorem cell9_upper_B (z : Nat) : iter 21 (1012607009 + 1528823808 * z) = 1055990 + 1594323 * z := by
  have h1 : T (1012607009 + 1528823808 * z) = 1518910514 + 2293235712 * z := step_odd (by decide) (by decide)
  have h2 : T (1518910514 + 2293235712 * z) = 759455257 + 1146617856 * z := step_even (by decide) (by decide)
  have h3 : T (759455257 + 1146617856 * z) = 1139182886 + 1719926784 * z := step_odd (by decide) (by decide)
  have h4 : T (1139182886 + 1719926784 * z) = 569591443 + 859963392 * z := step_even (by decide) (by decide)
  have h5 : T (569591443 + 859963392 * z) = 854387165 + 1289945088 * z := step_odd (by decide) (by decide)
  have h6 : T (854387165 + 1289945088 * z) = 1281580748 + 1934917632 * z := step_odd (by decide) (by decide)
  have h7 : T (1281580748 + 1934917632 * z) = 640790374 + 967458816 * z := step_even (by decide) (by decide)
  have h8 : T (640790374 + 967458816 * z) = 320395187 + 483729408 * z := step_even (by decide) (by decide)
  have h9 : T (320395187 + 483729408 * z) = 480592781 + 725594112 * z := step_odd (by decide) (by decide)
  have h10 : T (480592781 + 725594112 * z) = 720889172 + 1088391168 * z := step_odd (by decide) (by decide)
  have h11 : T (720889172 + 1088391168 * z) = 360444586 + 544195584 * z := step_even (by decide) (by decide)
  have h12 : T (360444586 + 544195584 * z) = 180222293 + 272097792 * z := step_even (by decide) (by decide)
  have h13 : T (180222293 + 272097792 * z) = 270333440 + 408146688 * z := step_odd (by decide) (by decide)
  have h14 : T (270333440 + 408146688 * z) = 135166720 + 204073344 * z := step_even (by decide) (by decide)
  have h15 : T (135166720 + 204073344 * z) = 67583360 + 102036672 * z := step_even (by decide) (by decide)
  have h16 : T (67583360 + 102036672 * z) = 33791680 + 51018336 * z := step_even (by decide) (by decide)
  have h17 : T (33791680 + 51018336 * z) = 16895840 + 25509168 * z := step_even (by decide) (by decide)
  have h18 : T (16895840 + 25509168 * z) = 8447920 + 12754584 * z := step_even (by decide) (by decide)
  have h19 : T (8447920 + 12754584 * z) = 4223960 + 6377292 * z := step_even (by decide) (by decide)
  have h20 : T (4223960 + 6377292 * z) = 2111980 + 3188646 * z := step_even (by decide) (by decide)
  have h21 : T (2111980 + 3188646 * z) = 1055990 + 1594323 * z := step_even (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]

theorem cell9_upper_c (z : Nat) : iter 21 (112511681 + 169869312 * z) = 1055990 + 1594323 * z := by
  have h1 : T (112511681 + 169869312 * z) = 168767522 + 254803968 * z := step_odd (by decide) (by decide)
  have h2 : T (168767522 + 254803968 * z) = 84383761 + 127401984 * z := step_even (by decide) (by decide)
  have h3 : T (84383761 + 127401984 * z) = 126575642 + 191102976 * z := step_odd (by decide) (by decide)
  have h4 : T (126575642 + 191102976 * z) = 63287821 + 95551488 * z := step_even (by decide) (by decide)
  have h5 : T (63287821 + 95551488 * z) = 94931732 + 143327232 * z := step_odd (by decide) (by decide)
  have h6 : T (94931732 + 143327232 * z) = 47465866 + 71663616 * z := step_even (by decide) (by decide)
  have h7 : T (47465866 + 71663616 * z) = 23732933 + 35831808 * z := step_even (by decide) (by decide)
  have h8 : T (23732933 + 35831808 * z) = 35599400 + 53747712 * z := step_odd (by decide) (by decide)
  have h9 : T (35599400 + 53747712 * z) = 17799700 + 26873856 * z := step_even (by decide) (by decide)
  have h10 : T (17799700 + 26873856 * z) = 8899850 + 13436928 * z := step_even (by decide) (by decide)
  have h11 : T (8899850 + 13436928 * z) = 4449925 + 6718464 * z := step_even (by decide) (by decide)
  have h12 : T (4449925 + 6718464 * z) = 6674888 + 10077696 * z := step_odd (by decide) (by decide)
  have h13 : T (6674888 + 10077696 * z) = 3337444 + 5038848 * z := step_even (by decide) (by decide)
  have h14 : T (3337444 + 5038848 * z) = 1668722 + 2519424 * z := step_even (by decide) (by decide)
  have h15 : T (1668722 + 2519424 * z) = 834361 + 1259712 * z := step_even (by decide) (by decide)
  have h16 : T (834361 + 1259712 * z) = 1251542 + 1889568 * z := step_odd (by decide) (by decide)
  have h17 : T (1251542 + 1889568 * z) = 625771 + 944784 * z := step_even (by decide) (by decide)
  have h18 : T (625771 + 944784 * z) = 938657 + 1417176 * z := step_odd (by decide) (by decide)
  have h19 : T (938657 + 1417176 * z) = 1407986 + 2125764 * z := step_odd (by decide) (by decide)
  have h20 : T (1407986 + 2125764 * z) = 703993 + 1062882 * z := step_even (by decide) (by decide)
  have h21 : T (703993 + 1062882 * z) = 1055990 + 1594323 * z := step_odd (by decide) (by decide)
  simp only [iter]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]

/-- R=27 straight cell: B = 489999250 mod 509607936, c = (B-172)/27,
contacts at clocks 14 (lower) and 21 (upper). -/
theorem cell27_contact (z : Nat) :
    iter 14 (489999250 + 509607936 * z) =
      iter 14 (18148114 + 18874368 * z) ∧
    iter 21 (9 * (489999250 + 509607936 * z) - 1) =
      iter 21 (9 * (18148114 + 18874368 * z) - 1) := by
  constructor
  · rw [cell27_lower_B, cell27_lower_c]
  · have hB : 9 * (489999250 + 509607936 * z) - 1 =
        4409993249 + 4586471424 * z := by omega
    have hc : 9 * (18148114 + 18874368 * z) - 1 =
        163333025 + 169869312 * z := by omega
    rw [hB, hc, cell27_upper_B, cell27_upper_c]

/-- R=81 straight cell: B = 4281814738 mod 6115295232, c = (B-352)/81,
contacts at clocks 15 and 23. -/
theorem cell81_contact (z : Nat) :
    iter 15 (4281814738 + 6115295232 * z) =
      iter 15 (52861906 + 75497472 * z) ∧
    iter 23 (9 * (4281814738 + 6115295232 * z) - 1) =
      iter 23 (9 * (52861906 + 75497472 * z) - 1) := by
  constructor
  · rw [cell81_lower_B, cell81_lower_c]
  · have hB : 9 * (4281814738 + 6115295232 * z) - 1 =
        38536332641 + 55037657088 * z := by omega
    have hc : 9 * (52861906 + 75497472 * z) - 1 =
        475757153 + 679477248 * z := by omega
    rw [hB, hc, cell81_upper_B, cell81_upper_c]

/-- R=9 straight cell: B = 112511890 mod 169869312, c = (B-208)/9,
contacts at clocks 17 and 21. -/
theorem cell9_contact (z : Nat) :
    iter 17 (112511890 + 169869312 * z) =
      iter 17 (12501298 + 18874368 * z) ∧
    iter 21 (9 * (112511890 + 169869312 * z) - 1) =
      iter 21 (9 * (12501298 + 18874368 * z) - 1) := by
  constructor
  · rw [cell9_lower_B, cell9_lower_c]
  · have hB : 9 * (112511890 + 169869312 * z) - 1 =
        1012607009 + 1528823808 * z := by omega
    have hc : 9 * (12501298 + 18874368 * z) - 1 =
        112511681 + 169869312 * z := by omega
    rw [hB, hc, cell9_upper_B, cell9_upper_c]

/-- Parent/helper arithmetic for the three straight cells: B = 82 + 288h
with h even (R=27), c = 82 mod 288, and B = R*c + intercept. -/
theorem cell27_forms (z : Nat) :
    489999250 + 509607936 * z = 82 + 288 * (1701386 + 1769472 * z) ∧
    (1701386 + 1769472 * z) % 2 = 0 ∧
    (18148114 + 18874368 * z) % 288 = 82 ∧
    489999250 + 509607936 * z = 27 * (18148114 + 18874368 * z) + 172 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem cell81_forms (z : Nat) :
    4281814738 + 6115295232 * z = 82 + 288 * (14867412 + 21233664 * z) ∧
    (52861906 + 75497472 * z) % 288 = 82 ∧
    4281814738 + 6115295232 * z = 81 * (52861906 + 75497472 * z) + 352 := by
  refine ⟨by omega, by omega, by omega⟩

theorem cell9_forms (z : Nat) :
    112511890 + 169869312 * z = 82 + 288 * (390666 + 589824 * z) ∧
    (12501298 + 18874368 * z) % 288 = 82 ∧
    112511890 + 169869312 * z = 9 * (12501298 + 18874368 * z) + 208 := by
  refine ⟨by omega, by omega, by omega⟩

/-- Crossed R=27 arithmetic form only (clocks unspecified in goal):
c = 82 + 288k, B = 27c + 460 gives parent height h = 9 + 27k;
h = 7 mod 8 iff k = 2 mod 8. No contact clock is asserted. -/
theorem crossed27_form (k : Nat) :
    27 * (82 + 288 * k) + 460 = 82 + 288 * (9 + 27 * k) ∧
    ((9 + 27 * k) % 8 = 7 ↔ k % 8 = 2) := by
  constructor <;> omega

/-- Crossed R=81 arithmetic form only: B = 81c + 352, h = 24 + 81k,
h even iff k even. No contact clock is asserted. -/
theorem crossed81_form (k : Nat) :
    81 * (82 + 288 * k) + 352 = 82 + 288 * (24 + 81 * k) ∧
    ((24 + 81 * k) % 2 = 0 ↔ k % 2 = 0) := by
  constructor <;> omega

/-- Mesh encoding arithmetic: if B0 = 172 + 27d and B = 27v + B0,
then c = v + d satisfies B = 27c + 172 (extra-arm slopes 27 and 243
are the multipliers in B = 27c + 172 and 9B - 1 = 243c + 1547). -/
theorem mesh_encoding (v d : Nat) :
    27 * v + (172 + 27 * d) = 27 * (v + d) + 172 ∧
    9 * (27 * v + (172 + 27 * d)) - 1 = 243 * (v + d) + 1547 := by
  constructor <;> omega

end CollatzConjecture.MeshBridgeCells
