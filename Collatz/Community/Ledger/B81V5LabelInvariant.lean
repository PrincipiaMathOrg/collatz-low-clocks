import Collatz.Ledger.MixedResiduesMore

set_option maxHeartbeats 8000000

namespace CollatzConjecture.B81V5LabelInvariant

/-- Step lemma for `shortcutStep` on even inputs. -/
theorem sstep_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have he : Even n := Nat.even_iff.mpr h
  unfold shortcutStep
  rw [if_pos he]

/-- Step lemma for `shortcutStep` on odd inputs. -/
theorem sstep_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have hne : ¬Even n := by
    rw [Nat.even_iff]
    omega
  unfold shortcutStep
  rw [if_neg hne]

theorem lower_label (w : ℕ) :
    shortcutStep^[26] (3262650918149458 + 4874877920083968*(5+16*w)) = 656580468277439 + 3^32*w := by
  have st0 : shortcutStep (3262650918149458 + 4874877920083968*(5+16*w)) = (13818520259284649 + 38999023360671744*w) := by
    rw [sstep_even (by omega)]; omega
  have st1 : shortcutStep ((13818520259284649 + 38999023360671744*w)) = (20727780388926974 + 58498535041007616*w) := by
    rw [sstep_odd (by omega)]; omega
  have st2 : shortcutStep ((20727780388926974 + 58498535041007616*w)) = (10363890194463487 + 29249267520503808*w) := by
    rw [sstep_even (by omega)]; omega
  have st3 : shortcutStep ((10363890194463487 + 29249267520503808*w)) = (15545835291695231 + 43873901280755712*w) := by
    rw [sstep_odd (by omega)]; omega
  have st4 : shortcutStep ((15545835291695231 + 43873901280755712*w)) = (23318752937542847 + 65810851921133568*w) := by
    rw [sstep_odd (by omega)]; omega
  have st5 : shortcutStep ((23318752937542847 + 65810851921133568*w)) = (34978129406314271 + 98716277881700352*w) := by
    rw [sstep_odd (by omega)]; omega
  have st6 : shortcutStep ((34978129406314271 + 98716277881700352*w)) = (52467194109471407 + 148074416822550528*w) := by
    rw [sstep_odd (by omega)]; omega
  have st7 : shortcutStep ((52467194109471407 + 148074416822550528*w)) = (78700791164207111 + 222111625233825792*w) := by
    rw [sstep_odd (by omega)]; omega
  have st8 : shortcutStep ((78700791164207111 + 222111625233825792*w)) = (118051186746310667 + 333167437850738688*w) := by
    rw [sstep_odd (by omega)]; omega
  have st9 : shortcutStep ((118051186746310667 + 333167437850738688*w)) = (177076780119466001 + 499751156776108032*w) := by
    rw [sstep_odd (by omega)]; omega
  have st10 : shortcutStep ((177076780119466001 + 499751156776108032*w)) = (265615170179199002 + 749626735164162048*w) := by
    rw [sstep_odd (by omega)]; omega
  have st11 : shortcutStep ((265615170179199002 + 749626735164162048*w)) = (132807585089599501 + 374813367582081024*w) := by
    rw [sstep_even (by omega)]; omega
  have st12 : shortcutStep ((132807585089599501 + 374813367582081024*w)) = (199211377634399252 + 562220051373121536*w) := by
    rw [sstep_odd (by omega)]; omega
  have st13 : shortcutStep ((199211377634399252 + 562220051373121536*w)) = (99605688817199626 + 281110025686560768*w) := by
    rw [sstep_even (by omega)]; omega
  have st14 : shortcutStep ((99605688817199626 + 281110025686560768*w)) = (49802844408599813 + 140555012843280384*w) := by
    rw [sstep_even (by omega)]; omega
  have st15 : shortcutStep ((49802844408599813 + 140555012843280384*w)) = (74704266612899720 + 210832519264920576*w) := by
    rw [sstep_odd (by omega)]; omega
  have st16 : shortcutStep ((74704266612899720 + 210832519264920576*w)) = (37352133306449860 + 105416259632460288*w) := by
    rw [sstep_even (by omega)]; omega
  have st17 : shortcutStep ((37352133306449860 + 105416259632460288*w)) = (18676066653224930 + 52708129816230144*w) := by
    rw [sstep_even (by omega)]; omega
  have st18 : shortcutStep ((18676066653224930 + 52708129816230144*w)) = (9338033326612465 + 26354064908115072*w) := by
    rw [sstep_even (by omega)]; omega
  have st19 : shortcutStep ((9338033326612465 + 26354064908115072*w)) = (14007049989918698 + 39531097362172608*w) := by
    rw [sstep_odd (by omega)]; omega
  have st20 : shortcutStep ((14007049989918698 + 39531097362172608*w)) = (7003524994959349 + 19765548681086304*w) := by
    rw [sstep_even (by omega)]; omega
  have st21 : shortcutStep ((7003524994959349 + 19765548681086304*w)) = (10505287492439024 + 29648323021629456*w) := by
    rw [sstep_odd (by omega)]; omega
  have st22 : shortcutStep ((10505287492439024 + 29648323021629456*w)) = (5252643746219512 + 14824161510814728*w) := by
    rw [sstep_even (by omega)]; omega
  have st23 : shortcutStep ((5252643746219512 + 14824161510814728*w)) = (2626321873109756 + 7412080755407364*w) := by
    rw [sstep_even (by omega)]; omega
  have st24 : shortcutStep ((2626321873109756 + 7412080755407364*w)) = (1313160936554878 + 3706040377703682*w) := by
    rw [sstep_even (by omega)]; omega
  have st25 : shortcutStep ((1313160936554878 + 3706040377703682*w)) = 656580468277439 + 3^32*w := by
    rw [sstep_even (by omega)]; omega
  have hfin : shortcutStep^[26] (3262650918149458 + 4874877920083968*(5+16*w)) = 656580468277439 + 3^32*w := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14, st15, st16, st17, st18, st19, st20, st21, st22, st23, st24, st25]
  exact hfin

theorem upper_label (w : ℕ) :
    shortcutStep^[26] (9*(3262650918149458 + 4874877920083968*(5+16*w)) - 1) = 1435941484122758809 + 3^39*w := by
  have st0 : shortcutStep (9*(3262650918149458 + 4874877920083968*(5+16*w)) - 1) = (373100047000685522 + 1052973630738137088*w) := by
    rw [sstep_odd (by omega)]; omega
  have st1 : shortcutStep ((373100047000685522 + 1052973630738137088*w)) = (186550023500342761 + 526486815369068544*w) := by
    rw [sstep_even (by omega)]; omega
  have st2 : shortcutStep ((186550023500342761 + 526486815369068544*w)) = (279825035250514142 + 789730223053602816*w) := by
    rw [sstep_odd (by omega)]; omega
  have st3 : shortcutStep ((279825035250514142 + 789730223053602816*w)) = (139912517625257071 + 394865111526801408*w) := by
    rw [sstep_even (by omega)]; omega
  have st4 : shortcutStep ((139912517625257071 + 394865111526801408*w)) = (209868776437885607 + 592297667290202112*w) := by
    rw [sstep_odd (by omega)]; omega
  have st5 : shortcutStep ((209868776437885607 + 592297667290202112*w)) = (314803164656828411 + 888446500935303168*w) := by
    rw [sstep_odd (by omega)]; omega
  have st6 : shortcutStep ((314803164656828411 + 888446500935303168*w)) = (472204746985242617 + 1332669751402954752*w) := by
    rw [sstep_odd (by omega)]; omega
  have st7 : shortcutStep ((472204746985242617 + 1332669751402954752*w)) = (708307120477863926 + 1999004627104432128*w) := by
    rw [sstep_odd (by omega)]; omega
  have st8 : shortcutStep ((708307120477863926 + 1999004627104432128*w)) = (354153560238931963 + 999502313552216064*w) := by
    rw [sstep_even (by omega)]; omega
  have st9 : shortcutStep ((354153560238931963 + 999502313552216064*w)) = (531230340358397945 + 1499253470328324096*w) := by
    rw [sstep_odd (by omega)]; omega
  have st10 : shortcutStep ((531230340358397945 + 1499253470328324096*w)) = (796845510537596918 + 2248880205492486144*w) := by
    rw [sstep_odd (by omega)]; omega
  have st11 : shortcutStep ((796845510537596918 + 2248880205492486144*w)) = (398422755268798459 + 1124440102746243072*w) := by
    rw [sstep_even (by omega)]; omega
  have st12 : shortcutStep ((398422755268798459 + 1124440102746243072*w)) = (597634132903197689 + 1686660154119364608*w) := by
    rw [sstep_odd (by omega)]; omega
  have st13 : shortcutStep ((597634132903197689 + 1686660154119364608*w)) = (896451199354796534 + 2529990231179046912*w) := by
    rw [sstep_odd (by omega)]; omega
  have st14 : shortcutStep ((896451199354796534 + 2529990231179046912*w)) = (448225599677398267 + 1264995115589523456*w) := by
    rw [sstep_even (by omega)]; omega
  have st15 : shortcutStep ((448225599677398267 + 1264995115589523456*w)) = (672338399516097401 + 1897492673384285184*w) := by
    rw [sstep_odd (by omega)]; omega
  have st16 : shortcutStep ((672338399516097401 + 1897492673384285184*w)) = (1008507599274146102 + 2846239010076427776*w) := by
    rw [sstep_odd (by omega)]; omega
  have st17 : shortcutStep ((1008507599274146102 + 2846239010076427776*w)) = (504253799637073051 + 1423119505038213888*w) := by
    rw [sstep_even (by omega)]; omega
  have st18 : shortcutStep ((504253799637073051 + 1423119505038213888*w)) = (756380699455609577 + 2134679257557320832*w) := by
    rw [sstep_odd (by omega)]; omega
  have st19 : shortcutStep ((756380699455609577 + 2134679257557320832*w)) = (1134571049183414366 + 3202018886335981248*w) := by
    rw [sstep_odd (by omega)]; omega
  have st20 : shortcutStep ((1134571049183414366 + 3202018886335981248*w)) = (567285524591707183 + 1601009443167990624*w) := by
    rw [sstep_even (by omega)]; omega
  have st21 : shortcutStep ((567285524591707183 + 1601009443167990624*w)) = (850928286887560775 + 2401514164751985936*w) := by
    rw [sstep_odd (by omega)]; omega
  have st22 : shortcutStep ((850928286887560775 + 2401514164751985936*w)) = (1276392430331341163 + 3602271247127978904*w) := by
    rw [sstep_odd (by omega)]; omega
  have st23 : shortcutStep ((1276392430331341163 + 3602271247127978904*w)) = (1914588645497011745 + 5403406870691968356*w) := by
    rw [sstep_odd (by omega)]; omega
  have st24 : shortcutStep ((1914588645497011745 + 5403406870691968356*w)) = (2871882968245517618 + 8105110306037952534*w) := by
    rw [sstep_odd (by omega)]; omega
  have st25 : shortcutStep ((2871882968245517618 + 8105110306037952534*w)) = 1435941484122758809 + 3^39*w := by
    rw [sstep_even (by omega)]; omega
  have hfin : shortcutStep^[26] (9*(3262650918149458 + 4874877920083968*(5+16*w)) - 1) = 1435941484122758809 + 3^39*w := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14, st15, st16, st17, st18, st19, st20, st21, st22, st23, st24, st25]
  exact hfin

/-- Strict monotonicity of powers of three, by induction. -/
theorem three_pow_lt {j i : ℕ} (h : j < i) : 3 ^ j < 3 ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - j - 1, by omega⟩
  induction k with
  | zero =>
    have hpos : 0 < 3 ^ j := pow_pos (by norm_num) j
    show 3 ^ j < 3 ^ (j + 1)
    rw [pow_succ]
    omega
  | succ k ih =>
    have hpos : 0 < 3 ^ (j + 1 + k) := pow_pos (by norm_num) _
    have e : j + 1 + (k + 1) = (j + 1 + k) + 1 := by omega
    rw [e, pow_succ]
    omega

/-- Strict monotonicity of powers of two, by induction. -/
theorem two_pow_lt {j i : ℕ} (h : j < i) : 2 ^ j < 2 ^ i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - j - 1, by omega⟩
  induction k with
  | zero =>
    have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
    show 2 ^ j < 2 ^ (j + 1)
    rw [pow_succ]
    omega
  | succ k ih =>
    have hpos : 0 < 2 ^ (j + 1 + k) := pow_pos (by norm_num) _
    have e : j + 1 + (k + 1) = (j + 1 + k) + 1 := by omega
    rw [e, pow_succ]
    omega

/-- Joining algebra for the b81 v=5 forced labels.

If an affine helper `c(w) = a + s*w` has a shortcut word ending exactly on the
lower label `656580468277439 + 3^32*w` (i1 odd steps, t1 total steps, word
constant δ1) and a shortcut word from `9*c(w) - 1` ending exactly on the upper
label `1435941484122758809 + 3^39*w` (i2 odd steps, t2 total steps, word
constant δ2), then the exponents and intercepts are forced: `i1 ≤ 32`,
`t2 = t1`, `i2 = i1 + 5`, `s = 2^t1 * 3^(32 - i1)`, and the intercept invariant
`284 * 2^t1 = 2187 * δ1 + 3^(i1+5) - δ2` holds, where
`284 = 2187 * 656580468277439 - 1435941484122758809`. -/
theorem join_conditions {a s i1 t1 i2 t2 : ℕ} {δ1 δ2 : ℤ}
    (hS1 : 3 ^ i1 * s = 2 ^ t1 * 3 ^ 32)
    (hS2 : 9 * (3 ^ i2 * s) = 2 ^ t2 * 3 ^ 39)
    (hI1 : (3 : ℤ) ^ i1 * (a : ℤ) + δ1 = 2 ^ t1 * 656580468277439)
    (hI2 : (3 : ℤ) ^ i2 * (9 * (a : ℤ) - 1) + δ2 = 2 ^ t2 * 1435941484122758809) :
    i1 ≤ 32 ∧ t2 = t1 ∧ i2 = i1 + 5 ∧ s = 2 ^ t1 * 3 ^ (32 - i1) ∧
    (284 : ℤ) * 2 ^ t1 = 2187 * δ1 + 3 ^ (i1 + 5) - δ2 ∧
    (3 : ℤ) ^ i1 * (a : ℤ) = 2 ^ t1 * 656580468277439 - δ1 := by
  have hdvd3 : 3 ^ i1 ∣ 3 ^ 32 := by
    have hd : 3 ^ i1 ∣ 2 ^ t1 * 3 ^ 32 := ⟨s, hS1.symm⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left
      (((by norm_num : Nat.Coprime 3 2).pow_left i1).pow_right t1) hd
  have hi1 : i1 ≤ 32 := by
    by_contra hcon
    push_neg at hcon
    have hlt : 3 ^ 32 < 3 ^ i1 := three_pow_lt hcon
    have hle : 3 ^ i1 ≤ 3 ^ 32 := Nat.le_of_dvd (pow_pos (by norm_num) 32) hdvd3
    omega
  have hs : s = 2 ^ t1 * 3 ^ (32 - i1) := by
    have hpos : (0 : ℕ) < 3 ^ i1 := pow_pos (by norm_num) i1
    have heq : 3 ^ i1 * s = 3 ^ i1 * (2 ^ t1 * 3 ^ (32 - i1)) := by
      rw [hS1]
      calc 2 ^ t1 * 3 ^ 32 = 2 ^ t1 * (3 ^ i1 * 3 ^ (32 - i1)) := by
            rw [← pow_add, Nat.add_sub_cancel' hi1]
        _ = 3 ^ i1 * (2 ^ t1 * 3 ^ (32 - i1)) := by ring
    exact mul_left_cancel₀ (ne_of_gt hpos) heq
  rw [hs] at hS2
  have hS2' : 2 ^ t1 * 3 ^ (i2 + 2 + (32 - i1)) = 2 ^ t2 * 3 ^ 39 := by
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9] at hS2
    calc 2 ^ t1 * 3 ^ (i2 + 2 + (32 - i1))
        = 3 ^ 2 * (3 ^ i2 * (2 ^ t1 * 3 ^ (32 - i1))) := by
          rw [pow_add (3 : ℕ) (i2 + 2) (32 - i1), pow_add (3 : ℕ) i2 2]; ring
      _ = 2 ^ t2 * 3 ^ 39 := hS2
  have ht2le : t2 ≤ t1 := by
    have hd : 2 ^ t2 ∣ 2 ^ t1 * 3 ^ (i2 + 2 + (32 - i1)) :=
      ⟨3 ^ 39, by linear_combination hS2'⟩
    have hd2 : 2 ^ t2 ∣ 2 ^ t1 := Nat.Coprime.dvd_of_dvd_mul_right
      (((by norm_num : Nat.Coprime 2 3).pow_left t2).pow_right (i2 + 2 + (32 - i1))) hd
    by_contra hcon
    push_neg at hcon
    have hlt : 2 ^ t1 < 2 ^ t2 := two_pow_lt hcon
    have hle : 2 ^ t2 ≤ 2 ^ t1 := Nat.le_of_dvd (pow_pos (by norm_num) t1) hd2
    omega
  have ht1le : t1 ≤ t2 := by
    have hd : 2 ^ t1 ∣ 2 ^ t2 * 3 ^ 39 :=
      ⟨3 ^ (i2 + 2 + (32 - i1)), by linear_combination hS2'.symm⟩
    have hd2 : 2 ^ t1 ∣ 2 ^ t2 := Nat.Coprime.dvd_of_dvd_mul_right
      (((by norm_num : Nat.Coprime 2 3).pow_left t1).pow_right 39) hd
    by_contra hcon
    push_neg at hcon
    have hlt : 2 ^ t2 < 2 ^ t1 := two_pow_lt hcon
    have hle : 2 ^ t1 ≤ 2 ^ t2 := Nat.le_of_dvd (pow_pos (by norm_num) t2) hd2
    omega
  have ht2 : t2 = t1 := by omega
  have hE39 : i2 + 2 + (32 - i1) = 39 := by
    have hdle : 39 ≤ i2 + 2 + (32 - i1) := by
      have hd : 3 ^ 39 ∣ 2 ^ t1 * 3 ^ (i2 + 2 + (32 - i1)) :=
        ⟨2 ^ t2, by linear_combination hS2'⟩
      have hd2 : 3 ^ 39 ∣ 3 ^ (i2 + 2 + (32 - i1)) := Nat.Coprime.dvd_of_dvd_mul_left
        (((by norm_num : Nat.Coprime 3 2).pow_left 39).pow_right t1) hd
      by_contra hcon
      push_neg at hcon
      have hlt : 3 ^ (i2 + 2 + (32 - i1)) < 3 ^ 39 := three_pow_lt hcon
      have hle : 3 ^ 39 ≤ 3 ^ (i2 + 2 + (32 - i1)) :=
        Nat.le_of_dvd (pow_pos (by norm_num) _) hd2
      omega
    have hdge : i2 + 2 + (32 - i1) ≤ 39 := by
      have hd : 3 ^ (i2 + 2 + (32 - i1)) ∣ 2 ^ t2 * 3 ^ 39 :=
        ⟨2 ^ t1, by linear_combination hS2'.symm⟩
      have hd2 : 3 ^ (i2 + 2 + (32 - i1)) ∣ 3 ^ 39 := Nat.Coprime.dvd_of_dvd_mul_left
        (((by norm_num : Nat.Coprime 3 2).pow_left (i2 + 2 + (32 - i1))).pow_right t2) hd
      by_contra hcon
      push_neg at hcon
      have hlt : 3 ^ 39 < 3 ^ (i2 + 2 + (32 - i1)) := three_pow_lt hcon
      have hle : 3 ^ (i2 + 2 + (32 - i1)) ≤ 3 ^ 39 :=
        Nat.le_of_dvd (pow_pos (by norm_num) 39) hd2
      omega
    omega
  have hi2 : i2 = i1 + 5 := by omega
  rw [ht2, hi2] at hI2
  refine ⟨hi1, ht2, hi2, hs, ?_, by linarith [hI1]⟩
  have h3 : (3 : ℤ) ^ (i1 + 5) = 243 * (3 : ℤ) ^ i1 := by
    have h35 : (3 : ℤ) ^ 5 = 243 := by norm_num
    rw [pow_add, h35]
    ring
  rw [h3] at hI2 ⊢
  linear_combination hI2 - 2187 * hI1

/-- Consequence for genuine shortcut words (word constants are nonnegative):
a joining helper needs `δ2 = 2187 * δ1 + 3^(i1+5) - 284 * 2^t1` with
`2187 * δ1 + 3^(i1+5) ≥ 284 * 2^t1`. -/
theorem join_needs_nonneg {a s i1 t1 i2 t2 : ℕ} {δ1 δ2 : ℤ}
    (hS1 : 3 ^ i1 * s = 2 ^ t1 * 3 ^ 32)
    (hS2 : 9 * (3 ^ i2 * s) = 2 ^ t2 * 3 ^ 39)
    (hI1 : (3 : ℤ) ^ i1 * (a : ℤ) + δ1 = 2 ^ t1 * 656580468277439)
    (hI2 : (3 : ℤ) ^ i2 * (9 * (a : ℤ) - 1) + δ2 = 2 ^ t2 * 1435941484122758809)
    (_hδ1 : 0 ≤ δ1) (hδ2 : 0 ≤ δ2) :
    i1 ≤ 32 ∧ t2 = t1 ∧ i2 = i1 + 5 ∧ s = 2 ^ t1 * 3 ^ (32 - i1) ∧
    δ2 = 2187 * δ1 + 3 ^ (i1 + 5) - 284 * 2 ^ t1 ∧
    (284 : ℤ) * 2 ^ t1 ≤ 2187 * δ1 + 3 ^ (i1 + 5) := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := join_conditions hS1 hS2 hI1 hI2
  refine ⟨h1, h2, h3, h4, by linarith [h5], by linarith [h5, hδ2]⟩

end CollatzConjecture.B81V5LabelInvariant
