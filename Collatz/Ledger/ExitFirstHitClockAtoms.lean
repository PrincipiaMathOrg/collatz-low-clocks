import Collatz.Ledger.MatchedFirstHitClock
import Collatz.Ledger.MatchedClockSourceSpan
import Collatz.Ledger.HighInverseEscapeCriterion
import Collatz.Ledger.ShortcutCriticalFork
import Collatz.Ledger.ShortcutFirstHitProfile

/-! # A first-hit clock atom criterion for last exits -/

namespace CollatzConjecture

open Finset Filter Function
open scoped Classical

noncomputable def oddFirstHitClockCell (X z h : ℕ) : Finset ℕ :=
  (Ioc (X/2) X).filter (fun n => Odd n ∧ ShortcutFirstHitAt z n h)

noncomputable def oddFirstHitMatchedCell (X z h k : ℕ) : Finset ℕ :=
  (oddFirstHitClockCell X z h).filter (fun n => shortcutOddCount h n = k)

/-- On a factor-two shell and under the stated correction cap, a clock cell
either is empty or has a single odd count throughout. -/
theorem oddFirstHitClockCell_eq_matched_of_correction (X z h : ℕ)
    (hc : ∀ n ∈ oddFirstHitClockCell X z h, matchedClockCorrection h n ≤ Real.log (4/3 : ℝ)) :
    ∃ k, oddFirstHitClockCell X z h = oddFirstHitMatchedCell X z h k := by
  by_cases hne : (oddFirstHitClockCell X z h).Nonempty
  · obtain ⟨a,ha⟩ := hne
    refine ⟨shortcutOddCount h a, ?_⟩
    ext b
    simp only [oddFirstHitMatchedCell, mem_filter]
    refine ⟨fun hb => ⟨hb,?_⟩, fun h => h.1⟩
    have ha' : a ∈ Ioc (X/2) X ∧ Odd a ∧ ShortcutFirstHitAt z a h := mem_filter.mp ha
    have hb' : b ∈ Ioc (X/2) X ∧ Odd b ∧ ShortcutFirstHitAt z b h := mem_filter.mp hb
    have haShell := mem_Ioc.mp ha'.1
    have hbShell := mem_Ioc.mp hb'.1
    exact shortcutOddCount_eq_of_common_clock_in_dyadic_shell (X := X)
      (by omega) hbShell.2 (by omega) haShell.2 (hb'.2.2.1.trans ha'.2.2.1.symm) (hc b hb) (hc a ha)
  · have hzero := not_nonempty_iff_eq_empty.mp hne
    exact ⟨0, by simp [oddFirstHitMatchedCell,hzero]⟩

/-- Translating a first-hit clock along an escaping continuation keeps
every source in the first-hit cell. -/
theorem oddFirstHitClockCell_card_le_of_append {a z j : ℕ}
    (hz : HasUnboundedOrbit z) (hit : shortcutStep^[j] a = z) (X h : ℕ) :
    (oddFirstHitClockCell X a h).card ≤ (oddFirstHitClockCell X z (h+j)).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hs,ho,hf⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs,ho,hf.append_of_unbounded hit hz⟩

/-- Source spacing bounds the cardinality of any subset of a matched cell
with a common upper bound on its prefix corrections. -/
theorem oddFirstHitMatchedCell_card_le_of_commonCorrection {X z h k : ℕ} (S : Finset ℕ)
    (hs : S ⊆ oddFirstHitMatchedCell X z h k) {cap : ℝ} (hc : 0 ≤ cap)
    (hcor : ∀ n ∈ S, matchedClockCorrection h n ≤ cap) :
    (S.card : ℝ) ≤ 1 + (X : ℝ)*(Real.exp cap-1) := by
  by_cases hne : S.Nonempty
  · let u := S.min' hne
    let v := S.max' hne
    have hu : u ∈ S := min'_mem _ _
    have hv : v ∈ S := max'_mem _ _
    have huv : u ≤ v := min'_le _ _ hv
    have hsub : S ⊆ Icc u v := fun n hn => mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
    have hcard : S.card ≤ v+1-u := by simpa [Nat.card_Icc] using card_le_card hsub
    have hu' : u ∈ oddFirstHitClockCell X z h ∧ shortcutOddCount h u = k := mem_filter.mp (hs hu)
    have hv' : v ∈ oddFirstHitClockCell X z h ∧ shortcutOddCount h v = k := mem_filter.mp (hs hv)
    have huf : u ∈ Ioc (X/2) X ∧ Odd u ∧ ShortcutFirstHitAt z u h := mem_filter.mp hu'.1
    have hvf : v ∈ Ioc (X/2) X ∧ Odd v ∧ ShortcutFirstHitAt z v h := mem_filter.mp hv'.1
    have hspan := matchedClock_source_span_le huf.2.1.pos hvf.2.1.pos
      (mem_Ioc.mp huf.1).2 (mem_Ioc.mp hvf.1).2 hc (huf.2.2.1.trans hvf.2.2.1.symm)
      (hu'.2.trans hv'.2.symm) (hcor u hu) (hcor v hv)
    have hcardR : (S.card : ℝ) ≤ ((v+1-u : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega : u ≤ v+1), Nat.cast_add, Nat.cast_one] at hcardR
    linarith only [hcardR,(abs_le.mp hspan).1]
  · have hc' : 0 ≤ Real.exp cap-1 := sub_nonneg.mpr (Real.one_le_exp hc)
    have hzero := not_nonempty_iff_eq_empty.mp hne
    rw [hzero, card_empty, Nat.cast_zero]
    positivity

/-- Histories staying throughout above a dyadic height have a short source
span at fixed exact clock and odd count, by the checked packing bound. -/
theorem oddFirstHitMatchedCell_card_le_of_high_prefix {X z h k a : ℕ} (S : Finset ℕ)
    (hs : S ⊆ oddFirstHitMatchedCell X z h k) (hz : HasUnboundedOrbit z)
    (hhigh : ∀ n ∈ S, ∀ i < h, 2^a ≤ shortcutStep^[i] n) :
    (S.card : ℝ) ≤ 1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^a)-1) := by
  apply oddFirstHitMatchedCell_card_le_of_commonCorrection S hs (by positivity)
  intro n hn
  have hcell : n ∈ oddFirstHitClockCell X z h ∧ shortcutOddCount h n = k := mem_filter.mp (hs hn)
  have hmem : n ∈ Ioc (X/2) X ∧ Odd n ∧ ShortcutFirstHitAt z n h := mem_filter.mp hcell.1
  have hdata := hmem.2
  have hsame := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := h) (u := 0) (n := n) (r := z)
    (by simpa using hdata.2.1)
  have hnu : HasUnboundedOrbit n := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2
    (fun h => (hasUnboundedOrbit_iff_not_hasBoundedOrbit z).1 hz (hsame.1 h))
  exact shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hdata.1.pos hnu (hhigh n hn)

/-- If a high endpoint is reached without a low odd input, the entire
prefix is high, because every intervening even input is halved. -/
theorem shortcut_high_prefix_of_no_low_odd {n h R : ℕ}
    (hend : R ≤ shortcutStep^[h] n) (hodd : ∀ i < h, Odd (shortcutStep^[i] n) → R ≤ shortcutStep^[i] n) :
    ∀ i ≤ h, R ≤ shortcutStep^[i] n := by
  have hback (d i : ℕ) (hdi : i+d = h) : R ≤ shortcutStep^[i] n := by
    induction d generalizing i with
    | zero =>
      rw [show i = h by omega]
      exact hend
    | succ d ih =>
      by_cases he : Even (shortcutStep^[i] n)
      · have hnext := ih (i+1) (by omega)
        rw [iterate_succ_apply', shortcutStep, ite_eq_left he] at hnext
        omega
      · exact hodd i (by omega) (Nat.not_even_iff_odd.mp he)
  intro i hi
  exact hback (h-i) i (Nat.add_sub_of_le hi)

/-- Each fixed escaping unit anchor has a positive mass in a clock window
with at most `D X` possible integer clocks. A timed first-hit law can
provide this input with `D X` of order `sqrt (log X)`. -/
def TimedOddAnchorFloor (D : ℕ → ℝ) : Prop :=
  ∀ a, Odd a → ¬3 ∣ a → HasUnboundedOrbit a → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X in atTop, ∃ W : Finset ℕ, (W.card : ℝ) ≤ D X ∧
      c * (X : ℝ) ≤ ∑ h ∈ W, ((oddFirstHitClockCell X a h).card : ℝ)

noncomputable def oddFirstHitLowClockCell (X z h R : ℕ) : Finset ℕ :=
  (oddFirstHitClockCell X z h).filter (fun n =>
    ∃ i < h, Odd (shortcutStep^[i] n) ∧ shortcutStep^[i] n < R)

/-- At a high escaping endpoint, a clock cell's starts without a low odd visit
have bounded cardinality. The bound uses only their own correction estimates. -/
theorem oddFirstHitClockHighPart_card_le {X z h a : ℕ} (hz : HasUnboundedOrbit z)
    (hza : 2^a ≤ z) (hcap : 300*(99/50 : ℝ)^10*(99/100 : ℝ)^a ≤ Real.log (4/3 : ℝ)) :
    ((oddFirstHitClockCell X z h).card : ℝ) ≤ ((oddFirstHitLowClockCell X z h (2^a)).card : ℝ) +
      (1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^a)-1)) := by
  let Q (n : ℕ) := ∃ i < h, Odd (shortcutStep^[i] n) ∧ shortcutStep^[i] n < 2^a
  let S := (oddFirstHitClockCell X z h).filter (fun n => ¬Q n)
  have hhigh : ∀ n ∈ S, ∀ i < h, 2^a ≤ shortcutStep^[i] n := by
    intro n hn i hi
    have hn' : n ∈ oddFirstHitClockCell X z h ∧ ¬Q n := mem_filter.mp hn
    have hf : n ∈ Ioc (X/2) X ∧ Odd n ∧ ShortcutFirstHitAt z n h := mem_filter.mp hn'.1
    have hlast : 2^a ≤ shortcutStep^[h] n := hf.2.2.1.symm ▸ hza
    apply shortcut_high_prefix_of_no_low_odd hlast _ i hi.le
    intro j hj ho
    exact Nat.le_of_not_gt (fun hl => hn'.2 ⟨j,hj,ho,hl⟩)
  have hbound : ∀ n ∈ S, matchedClockCorrection h n ≤ 300*(99/50 : ℝ)^10*(99/100 : ℝ)^a := by
    intro n hn
    have hn' : n ∈ oddFirstHitClockCell X z h ∧ ¬Q n := mem_filter.mp hn
    have hf : n ∈ Ioc (X/2) X ∧ Odd n ∧ ShortcutFirstHitAt z n h := mem_filter.mp hn'.1
    have hsame := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := h) (u := 0) (n := n) (r := z)
      (by simpa using hf.2.2.1)
    have hnu : HasUnboundedOrbit n := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2
      (fun hb => (hasUnboundedOrbit_iff_not_hasBoundedOrbit z).1 hz (hsame.1 hb))
    exact shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower hf.2.1.pos hnu (hhigh n hn)
  have hS : (S.card : ℝ) ≤ 1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^a)-1) := by
    by_cases hne : S.Nonempty
    · obtain ⟨m,hm⟩ := hne
      refine oddFirstHitMatchedCell_card_le_of_commonCorrection (z := z) (k := shortcutOddCount h m) S ?_
        (by positivity) hbound
      intro n hn
      have hm' : m ∈ oddFirstHitClockCell X z h ∧ ¬Q m := mem_filter.mp hm
      have hn' : n ∈ oddFirstHitClockCell X z h ∧ ¬Q n := mem_filter.mp hn
      have hmf : m ∈ Ioc (X/2) X ∧ Odd m ∧ ShortcutFirstHitAt z m h := mem_filter.mp hm'.1
      have hnf : n ∈ Ioc (X/2) X ∧ Odd n ∧ ShortcutFirstHitAt z n h := mem_filter.mp hn'.1
      have hms := mem_Ioc.mp hmf.1
      have hns := mem_Ioc.mp hnf.1
      exact mem_filter.mpr ⟨hn'.1, shortcutOddCount_eq_of_common_clock_in_dyadic_shell
        (X := X) (by omega) hns.2 (by omega) hms.2 (hnf.2.2.1.trans hmf.2.2.1.symm)
        ((hbound n hn).trans hcap) ((hbound m hm).trans hcap)⟩
    · have he : 0 ≤ Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^a)-1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      positivity
  have hc : (oddFirstHitLowClockCell X z h (2^a)).card + S.card = (oddFirstHitClockCell X z h).card :=
    card_filter_add_card_filter_not Q
  have hcr : ((oddFirstHitLowClockCell X z h (2^a)).card : ℝ) + (S.card : ℝ) =
      ((oddFirstHitClockCell X z h).card : ℝ) := by exact_mod_cast hc
  linarith only [hcr,hS]

/-- The inherited cohort rules out uniformly small first-hit clock atoms
on the actual exit candidates of any positive escaping orbit. -/
theorem noDivergentOrbit_of_cofinal_small_firstHitClockAtoms (D : ℕ → ℝ) (H : ℕ → ℕ)
    (hD : ∀ X, 0 < D X) (htimed : TimedOddAnchorFloor D)
    (hsmall : ∀ e : ℝ, 0 < e → ∀ R, ∃ X ≥ R, ∀ z h,
      ExitCandidate X (H X) z → HasUnboundedOrbit z →
        ((oddFirstHitClockCell X z h).card : ℝ) * D X ≤ e * (X : ℝ)) :
    NoDivergentOrbit := by
  intro n hn
  by_contra! hu
  obtain ⟨j, hao, hau, _, _⟩ := exists_odd_unit_after_shortcut_last_exit hn le_rfl hu
  let a := shortcutStep^[j] n
  have haU : HasUnboundedOrbit a := by
    have he := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := j) (u := 0) (n := n) (r := a) (by simp [a])
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).2 (fun hb =>
      (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).1 hu (he.2 hb))
  obtain ⟨c,hc,hW⟩ := htimed a hao hau haU
  obtain ⟨N,hN⟩ := eventually_atTop.1 hW
  obtain ⟨X,hX,hcap⟩ := hsmall (c/2) (by positivity) (max a N)
  have haX : a ≤ X := (le_max_left _ _).trans hX
  have hXp : 0 < X := hao.pos.trans_le haX
  obtain ⟨W,hWD,hWL⟩ := hN X ((le_max_right _ _).trans hX)
  obtain ⟨s,hs,hlast⟩ := exists_last_visit_of_unbounded haX haU
  let z := collatzStep^[s] a
  have hzc : ExitCandidate X (H X) z := by
    apply exitCandidate_of_lastExit hXp hs
    intro k
    rw [← iterate_add_apply]
    exact hlast _ (by omega)
  have hzo : Odd z := Nat.odd_iff.mpr (by have h := hzc.2.1; omega)
  have hzU : HasUnboundedOrbit z := (hasUnboundedOrbit_iff_not_hasBoundedOrbit z).2 (fun h =>
    (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 haU ((hasBoundedOrbit_iterate_iff a s).1 h))
  obtain ⟨q,hq⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hzo).2 ⟨s,rfl⟩
  have hsum : (c*(X : ℝ)) * D X ≤ D X * ((c/2)*(X : ℝ)) := calc
    _ ≤ (∑ h ∈ W, ((oddFirstHitClockCell X a h).card : ℝ)) * D X :=
      mul_le_mul_of_nonneg_right hWL (hD X).le
    _ = ∑ h ∈ W, ((oddFirstHitClockCell X a h).card : ℝ) * D X := by rw [sum_mul]
    _ ≤ ∑ _h ∈ W, (c/2)*(X : ℝ) := by
      apply sum_le_sum
      intro h _
      have hb : ((oddFirstHitClockCell X a h).card : ℝ) ≤ (oddFirstHitClockCell X z (h+q)).card := by
        exact_mod_cast oddFirstHitClockCell_card_le_of_append hzU hq X h
      exact (mul_le_mul_of_nonneg_right hb (hD X).le).trans (hcap z (h+q) hzc hzU)
    _ = (W.card : ℝ) * ((c/2)*(X : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hWD (by positivity)
  have hXR : (0 : ℝ) < X := by exact_mod_cast hXp
  have hpos : 0 < (c/2)*(X : ℝ)*D X := mul_pos (mul_pos (div_pos hc (by norm_num)) hXR) (hD X)
  nlinarith only [hsum,hpos]

/-- A cofinal upper on exact matched gain atoms suffices under the timed
anchor floor and the stated correction cap for the tested exits. -/
theorem noDivergentOrbit_of_cofinal_small_matchedAtoms (D : ℕ → ℝ) (H : ℕ → ℕ)
    (hD : ∀ X, 0 < D X) (htimed : TimedOddAnchorFloor D)
    (hc : ∀ X z h, ExitCandidate X (H X) z → ∀ n ∈ oddFirstHitClockCell X z h,
      matchedClockCorrection h n ≤ Real.log (4/3 : ℝ))
    (hsmall : ∀ e : ℝ, 0 < e → ∀ R, ∃ X ≥ R, ∀ z h k,
      ExitCandidate X (H X) z → ((oddFirstHitMatchedCell X z h k).card : ℝ) * D X ≤ e * (X : ℝ)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_cofinal_small_firstHitClockAtoms D H hD htimed
  intro e he R
  obtain ⟨X,hX,hupper⟩ := hsmall e he R
  refine ⟨X,hX,fun z h hz _ => ?_⟩
  obtain ⟨k,hk⟩ := oddFirstHitClockCell_eq_matched_of_correction X z h (hc X z h hz)
  rw [hk]
  exact hupper z h k hz

/-- After paying the explicit high-prefix error, it suffices to cap the starts
at exact first-hit clocks whose history contains a low odd value. -/
theorem noDivergentOrbit_of_cofinal_small_lowClockAtoms (D : ℕ → ℝ) (H a : ℕ → ℕ)
    (hD : ∀ X, 0 < D X) (htimed : TimedOddAnchorFloor D)
    (hheight : ∀ᶠ X in atTop, 2*2^(a X) ≤ X)
    (hcorr : ∀ᶠ X in atTop, 300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X) ≤ Real.log (4/3 : ℝ))
    (hhigh : ∀ e : ℝ, 0 < e → ∀ᶠ X : ℕ in atTop,
      (1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X))-1))*D X ≤ e*(X : ℝ))
    (hlow : ∀ e : ℝ, 0 < e → ∀ R, ∃ X ≥ R, ∀ z h,
      ExitCandidate X (H X) z → ((oddFirstHitLowClockCell X z h (2^(a X))).card : ℝ)*D X ≤ e*(X : ℝ)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_cofinal_small_firstHitClockAtoms D H hD htimed
  intro e he R
  have hv := hheight.and (hcorr.and (hhigh (e/2) (by positivity)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv
  obtain ⟨X,hX,hL⟩ := hlow (e/2) (by positivity) (max R N)
  obtain ⟨hh,hc,hU⟩ := hN X ((le_max_right _ _).trans hX)
  refine ⟨X,(le_max_left _ _).trans hX,fun z h hz hzu => ?_⟩
  have hza : 2^(a X) ≤ z := by have h := hz.2.2.1; omega
  have hb := mul_le_mul_of_nonneg_right (oddFirstHitClockHighPart_card_le (X := X) (h := h) hzu hza hc) (hD X).le
  rw [add_mul] at hb
  linarith only [hb,hU,hL z h hz]

#print axioms oddFirstHitClockCell_eq_matched_of_correction
#print axioms oddFirstHitClockCell_card_le_of_append
#print axioms oddFirstHitMatchedCell_card_le_of_commonCorrection
#print axioms oddFirstHitMatchedCell_card_le_of_high_prefix
#print axioms shortcut_high_prefix_of_no_low_odd
#print axioms oddFirstHitClockHighPart_card_le
#print axioms noDivergentOrbit_of_cofinal_small_firstHitClockAtoms
#print axioms noDivergentOrbit_of_cofinal_small_matchedAtoms
#print axioms noDivergentOrbit_of_cofinal_small_lowClockAtoms

end CollatzConjecture
