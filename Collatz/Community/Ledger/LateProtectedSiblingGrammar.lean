import Collatz.Community.Ledger.ProtectedSiblingFamily
import Collatz.Community.Ledger.LaterSiblingBarrier
import Collatz.Community.Ledger.InitialSiblingDepth

/-! Actual clocks and a complete no-go for late protected sibling words. Early protected targets and other grammars remain open. -/


namespace CollatzConjecture.LaterSiblingClocks

open Function

/-- Extend the last odd-step division without changing the preceding word. -/
theorem affineWord_add_last {v : List ℕ} {a d x z : ℕ}
    (hw : AffineWord (v ++ [a]) x (2 ^ d * z)) :
    AffineWord (v ++ [a + d]) x z := by
  apply affineWord_of_formula
  have hs : (v ++ [a + d]).sum = (v ++ [a]).sum + d := by simp; omega
  have hl : (v ++ [a + d]).length = (v ++ [a]).length := by simp
  have hn : wordNumerator (v ++ [a + d]) = wordNumerator (v ++ [a]) := by
    simp [wordNumerator_append, wordNumerator]
  rw [hs, hl, hn, pow_add]
  simpa only [mul_assoc] using affineWord_formula hw

/-- The visitor word adjusted to the actual next odd gap of the later target. -/
def laterSiblingWord (s t a : ℕ) : List ℕ :=
  List.replicate (t - 3) 1 ++ [2, 1, 2 * s + a - 2]

theorem laterSiblingWord_length (s t a : ℕ) (ht : 3 ≤ t) :
    (laterSiblingWord s t a).length = t := by simp [laterSiblingWord]; omega

theorem laterSiblingWord_sum (s t a : ℕ) (hs : 1 ≤ s) (ht : 3 ≤ t) (ha : 1 ≤ a) :
    (laterSiblingWord s t a).sum = t + 2 * s + a - 2 := by
  simp [laterSiblingWord]
  omega

theorem laterSiblingWord_positive (s t a : ℕ) (hs : 1 ≤ s) (ha : 1 ≤ a) :
    ∀ b ∈ laterSiblingWord s t a, 0 < b := by
  intro b hb
  simp [laterSiblingWord] at hb
  omega

/-- An actual affine edge identifies the remaining even halvings after the shortcut. -/
theorem shortcut_of_odd_edge {a y z : ℕ} (ha : 1 ≤ a) (hy : ¬Even y)
    (hedge : 2 ^ a * z = 3 * y + 1) :
    shortcutStep y = 2 ^ (a - 1) * z := by
  have he : a = (a - 1) + 1 := by omega
  have hpair : 2 * (2 ^ (a - 1) * z) = 3 * y + 1 := by
    calc
      2 * (2 ^ (a - 1) * z) = 2 ^ ((a - 1) + 1) * z := by rw [pow_succ]; ring
      _ = 2 ^ a * z := by rw [← he]
      _ = _ := hedge
  rw [shortcutStep, ite_eq_right hy]
  omega

/-- Reuse the initial-sibling certificate at the later actual state.
The final gap is enlarged when that state's first shortcut output is even. -/
theorem later_sibling_affineWord {s t q a y u z : ℕ}
    (hs : 1 ≤ s) (ht : 3 ≤ t) (ha : 1 ≤ a) (hy : ¬Even y)
    (hshape : u + 1 = 2 ^ (t - 2) * q)
    (hidentity : 3 ^ t * q + 1 = 4 ^ s * (3 * y + 1))
    (hedge : 2 ^ a * z = 3 * y + 1) :
    AffineWord (laterSiblingWord s t a) u z := by
  let v := List.replicate (t - 3) 1 ++ [2, 1]
  have hhalf := shortcut_of_odd_edge ha hy hedge
  have hbase : AffineWord (v ++ [2 * s - 1]) u (2 ^ (a - 1) * z) := by
    simpa only [v, InitialSiblingMerger.siblingWord, List.append_assoc,
      List.cons_append, List.nil_append, hhalf] using
      InitialSiblingMerger.initial_sibling_affineWord hs ht hy hshape hidentity
  have hnew := affineWord_add_last hbase
  have he : (2 * s - 1) + (a - 1) = 2 * s + a - 2 := by omega
  simpa only [v, he, laterSiblingWord, List.append_assoc,
    List.cons_append, List.nil_append] using hnew

/-- Exact shortcut and ordinary merger clocks from the original start.
No comparison merely with the larger later state is substituted for u<n. -/
theorem later_sibling_clocks {v : List ℕ} {n y z s t q a u : ℕ}
    (hpath : AffineWord v n y) (hv : ∀ b ∈ v, 0 < b)
    (hs : 1 ≤ s) (ht : 3 ≤ t) (ha : 1 ≤ a) (hy : ¬Even y)
    (hshape : u + 1 = 2 ^ (t - 2) * q)
    (hidentity : 3 ^ t * q + 1 = 4 ^ s * (3 * y + 1))
    (hedge : 2 ^ a * z = 3 * y + 1) :
    shortcutStep^[v.sum + a] n = shortcutStep^[t + 2 * s + a - 2] u ∧
    collatzStep^[v.length + v.sum + a + 1] n =
      collatzStep^[2 * t + 2 * s + a - 2] u := by
  have hw := later_sibling_affineWord hs ht ha hy hshape hidentity hedge
  have hwpos := laterSiblingWord_positive s t a hs ha
  have hvisS := InitialSiblingMerger.shortcut_of_affineWord hw hwpos
  rw [laterSiblingWord_sum s t a hs ht ha] at hvisS
  have htarS : shortcutStep^[v.sum + a] n = z := by
    rw [Nat.add_comm v.sum a, iterate_add_apply,
      InitialSiblingMerger.shortcut_of_affineWord hpath hv]
    exact InitialSiblingMerger.shortcut_of_affine_step (by omega) hedge
  have hvisO := iterate_of_affineWord hw hwpos
  rw [laterSiblingWord_length s t a ht, laterSiblingWord_sum s t a hs ht ha] at hvisO
  have hvisClock : t + (t + 2 * s + a - 2) = 2 * t + 2 * s + a - 2 := by omega
  rw [hvisClock] at hvisO
  have htarO : collatzStep^[v.length + v.sum + a + 1] n = z := by
    rw [show v.length + v.sum + a + 1 = (a + 1) + (v.length + v.sum) by omega,
      iterate_add_apply, iterate_of_affineWord hpath hv]
    exact iterate_collatzStep_of_odd_affine hy hedge.symm
  exact ⟨htarS.trans hvisS.symm, htarO.trans hvisO.symm⟩

/-- A genuine later-sibling certificate supplies the original smaller-start predicate. -/
theorem meetsSmaller_of_later_sibling {v : List ℕ} {n y z s t q a u : ℕ}
    (hpath : AffineWord v n y) (hv : ∀ b ∈ v, 0 < b)
    (hs : 1 ≤ s) (ht : 3 ≤ t) (ha : 1 ≤ a) (hq : 0 < q) (hy : ¬Even y)
    (hshape : u + 1 = 2 ^ (t - 2) * q)
    (hidentity : 3 ^ t * q + 1 = 4 ^ s * (3 * y + 1))
    (hedge : 2 ^ a * z = 3 * y + 1) (hsmall : u < n) : MeetsSmaller n := by
  obtain ⟨hu, _⟩ := InitialSiblingMerger.sibling_start_positive_odd ht hq hshape
  have hclocks := later_sibling_clocks hpath hv hs ht ha hy hshape hidentity hedge
  exact ⟨u, v.length + v.sum + a + 1, 2 * t + 2 * s + a - 2,
    hu, hsmall, hclocks.2⟩

/-- Original-start smallness forces a power gap incorporating the entire
protected prefix. The strict offset is retained even at h=0. -/
theorem original_start_power_gap {n y h s t q : ℕ} (hs : 1 ≤ s)
    (hshift : 2 ^ h * (y + 1) = 3 ^ h * (n + 1))
    (hidentity : 4 ^ s * (3 * y + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) :
    3 ^ (h + 1) * 4 ^ s * 2 ^ (t - 2) < 3 ^ t * 2 ^ h := by
  have hfour : 4 ≤ (4 : ℕ) ^ s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hs
  have hratio : (2 : ℕ) ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by decide) h
  have hheight : 3 ^ h * n ≤ 2 ^ h * y := by nlinarith
  have hstrict : 3 * 4 ^ s * y < 3 ^ t * q := by nlinarith
  have hscaled := Nat.mul_lt_mul_of_pos_left hstrict
    (by positivity : 0 < (2 : ℕ) ^ h)
  have hmul : (3 ^ (h + 1) * 4 ^ s * 2 ^ (t - 2)) * q <
      (3 ^ t * 2 ^ h) * q := by
    calc
      _ = (3 * 4 ^ s) * (3 ^ h * (2 ^ (t - 2) * q)) := by rw [pow_succ]; ring
      _ ≤ (3 * 4 ^ s) * (3 ^ h * n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsmall)
      _ ≤ (3 * 4 ^ s) * (2 ^ h * y) := Nat.mul_le_mul_left _ hheight
      _ < _ := by nlinarith [hscaled]
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Every descending visitor has at least three additional odd steps over
the protected prefix, even for the exceptional smallest sibling index. -/
theorem original_start_depth_gap {n y h s t q : ℕ} (hs : 1 ≤ s) (ht : 3 ≤ t)
    (hshift : 2 ^ h * (y + 1) = 3 ^ h * (n + 1))
    (hidentity : 4 ^ s * (3 * y + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) : h + 2 < t := by
  have hg := original_start_power_gap hs hshift hidentity hsmall
  have hgQ : (3 : ℚ) ^ (h + 1) * 4 ^ s * 2 ^ (t - 2) <
      3 ^ t * 2 ^ h := by exact_mod_cast hg
  have htwo : (2 : ℚ) ^ t = 4 * 2 ^ (t - 2) := by
    have he : t = (t - 2) + 2 := by omega
    calc
      (2 : ℚ) ^ t = 2 ^ ((t - 2) + 2) := by rw [← he]
      _ = _ := by rw [pow_add]; norm_num; ring
  have hfrac : ((3 : ℚ) * 4 ^ s * 3 ^ h) / (4 * 2 ^ h) <
      (3 : ℚ) ^ t / 2 ^ t := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    rw [htwo, pow_succ] at *
    nlinarith only [hgQ]
  have hcost : (3 / 4 : ℚ) * 4 ^ s * (3 / 2 : ℚ) ^ h < (3 / 2 : ℚ) ^ t := by
    simp only [div_pow]
    convert hfrac using 1
    field_simp
  by_contra! hnot
  have hupper := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3 / 2) hnot
  have hfour : (4 : ℚ) ≤ 4 ^ s := by
    exact_mod_cast (show (4 : ℕ) ≤ 4 ^ s from
      by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hs)
  have hrpos : (0 : ℚ) < (3 / 2 : ℚ) ^ h := by positivity
  have hlast : (3 / 2 : ℚ) ^ (h + 2) <
      (3 / 4 : ℚ) * 4 ^ s * (3 / 2 : ℚ) ^ h := by
    rw [pow_add]
    norm_num
    nlinarith only [hfour, hrpos]
  exact (not_lt_of_ge (hcost.le.trans hupper)) hlast

#print axioms later_sibling_affineWord
#print axioms later_sibling_clocks
#print axioms meetsSmaller_of_later_sibling
#print axioms original_start_power_gap
#print axioms original_start_depth_gap

end CollatzConjecture.LaterSiblingClocks



namespace CollatzConjecture.LateProtectedSiblingGrammar

open ProtectedSiblingFamily LaterSiblingClocks

def nextGap (J h : ℕ) : ℕ := if h < depthClock J - 1 then 1 else 2
def target (J h : ℕ) : ℕ :=
  if h < depthClock J - 1 then phase J (h + 1) else endpoint J

/-- The complete late protected sibling-word grammar. No index or depth cap is used. -/
def Admissible (J h s t q u : ℕ) : Prop :=
  J ≤ h ∧ h < depthClock J ∧ 0 < s ∧ 3 ≤ t ∧ 0 < q ∧
    4 ^ s * (3 * phase J h + 1) = 3 ^ t * q + 1 ∧
    u + 1 = 2 ^ (t - 2) * q

theorem target_edge {J h : ℕ} (hJ : 0 < J) (heven : Even J)
    (hh : h < depthClock J) :
    1 ≤ nextGap J h ∧ ¬Even (phase J h) ∧ ¬Even (target J h) ∧
      2 ^ nextGap J h * target J h = 3 * phase J h + 1 := by
  have hy := phase_not_even hJ hh
  by_cases hpre : h < depthClock J - 1
  · simp only [nextGap, target, ite_eq_left hpre]
    exact ⟨by decide, hy, phase_not_even hJ (by omega), by simpa using phase_next hJ hh⟩
  · have he : h = depthClock J - 1 := by omega
    simp only [nextGap, target, ite_eq_right hpre]
    exact ⟨by decide, hy, endpoint_not_even hJ heven,
      by simpa only [he, show (2 : ℕ) ^ 2 = 4 by decide] using last_odd_edge hJ heven⟩

/-- Every admissible arithmetic witness is a genuine positive odd visitor with
the actual odd endpoint and both exact clocks, including the gap-two boundary. -/
theorem admissible_actual_clocks {J h s t q u : ℕ}
    (hJ : 8 ≤ J) (heven : Even J) (ha : Admissible J h s t q u) :
    0 < u ∧ ¬Even u ∧
      AffineWord (laterSiblingWord s t (nextGap J h)) u (target J h) ∧
      shortcutStep^[h + nextGap J h] (start J) =
        shortcutStep^[t + 2 * s + nextGap J h - 2] u ∧
      collatzStep^[2 * h + nextGap J h + 1] (start J) =
        collatzStep^[2 * t + 2 * s + nextGap J h - 2] u := by
  obtain ⟨_, hh, hs, ht, hq, hV, hshape⟩ := ha
  have hJpos : 0 < J := by omega
  obtain ⟨ha1, hy, _, hedge⟩ := target_edge hJpos heven hh
  obtain ⟨hu, huodd⟩ := InitialSiblingMerger.sibling_start_positive_odd ht hq hshape
  have hw := later_sibling_affineWord (by omega : 1 ≤ s) ht ha1 hy hshape hV.symm hedge
  have hcl := later_sibling_clocks (prefix_affineWord hJpos hh.le)
    (by intro b hb; simpa using (List.eq_of_mem_replicate hb ▸ Nat.zero_lt_one))
    (by omega : 1 ≤ s) ht ha1 hy hshape hV.symm hedge
  refine ⟨hu, huodd, hw, ?_, ?_⟩
  · simpa using hcl.1
  · simpa [two_mul] using hcl.2

/-- This grammar never produces a visitor below the ORIGINAL protected start. -/
theorem original_start_le_visitor {J h s t q u : ℕ}
    (hJ : 8 ≤ J) (ha : Admissible J h s t q u) : start J ≤ u := by
  obtain ⟨hhlo, hh, hs, ht, hq, hV, hshape⟩ := ha
  have hJpos : 0 < J := by omega
  have hyshape : phase J h + 1 =
      2 ^ (3 ^ J - 1 - h) * 3 ^ h * (3 ^ J - 2) := by
    simpa only [depthClock, coefficient] using phase_add_one (f := h) hJpos
  have hny : 2 ^ (3 ^ J - 1) * (3 ^ J - 2) - 1 ≤ phase J h := by
    simpa only [start, depthClock, coefficient] using phase_ge_start hJpos hh.le
  have hbad := LaterSiblingBarrier.no_late_switch_for_family hJ hhlo
    (by simpa only [depthClock] using hh) hyshape hny hs ht hq hV
  by_contra hn
  have hsmall : 2 ^ (t - 2) * q ≤ start J := by omega
  exact hbad (by simpa only [start, depthClock, coefficient] using hsmall)

theorem no_smaller_visitor {J : ℕ} (hJ : 8 ≤ J) :
    ¬ ∃ h s t q u : ℕ, Admissible J h s t q u ∧ u < start J := by
  rintro ⟨h, s, t, q, u, ha, hlt⟩
  exact (not_lt_of_ge (original_start_le_visitor hJ ha)) hlt

/-- The late window exists at every requested scale, rather than being empty. -/
theorem late_window_nonempty {J : ℕ} (hJ : 8 ≤ J) : J < depthClock J := by
  have hp := LaterSiblingBarrier.three_pow_height_budget J (by omega)
  unfold depthClock
  omega

/-- There is a legal visitor in the grammar at every late target; the theorem
above proves that it is too large. This witness is not a hypothetical trajectory. -/
theorem admissible_witness {J h : ℕ} (hJ : 8 ≤ J)
    (hhlo : J ≤ h) (hh : h < depthClock J) :
    ∃ q u : ℕ, Admissible J h 4 3 q u := by
  have hJpos : 0 < J := by omega
  have hdiv : 27 ∣ phase J h + 1 := by
    have hd : 3 ^ h ∣ phase J h + 1 := by
      rw [phase_add_one hJpos]
      exact ⟨2 ^ (depthClock J - h) * coefficient J, by ring⟩
    exact (pow_dvd_pow (3 : ℕ) (show 3 ≤ h by omega)).trans hd
  obtain ⟨r, hr⟩ := hdiv
  have hrpos : 0 < r := by omega
  let q := 768 * r - 19
  let u := 2 * q - 1
  have hq : 0 < q := by dsimp [q]; omega
  have hqeq : q + 19 = 768 * r := by dsimp [q]; omega
  have hueq : u + 1 = 2 * q := by dsimp [u]; omega
  refine ⟨q, u, hhlo, hh, by decide, by decide, hq, ?_, ?_⟩
  · norm_num
    nlinarith
  · simpa using hueq

#print axioms admissible_actual_clocks
#print axioms original_start_le_visitor
#print axioms no_smaller_visitor
#print axioms late_window_nonempty
#print axioms admissible_witness

end CollatzConjecture.LateProtectedSiblingGrammar
