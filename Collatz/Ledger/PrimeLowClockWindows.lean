import Collatz.Ledger.ExitFirstHitClockAtoms

/-! # Transport of heavy first-hit clocks through a source comparison -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Classical

/-- A fixed escaping anchor provides a common clock window at an actual
last departure, with the same cardinality as its incoming window. -/
theorem eventually_exists_exitClockWindow_of_unbounded (D : ℕ → ℝ) (H : ℕ → ℕ)
    (htimed : TimedOddAnchorFloor D) {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∃ (z : ℕ) (W : Finset ℕ),
      0 < X ∧ ExitCandidate X (H X) z ∧ HasUnboundedOrbit z ∧ (W.card : ℝ) ≤ D X ∧
      c * (X : ℝ) ≤ ∑ h ∈ W, ((oddFirstHitClockCell X z h).card : ℝ) := by
  obtain ⟨j, hao, hau, _, _⟩ := exists_odd_unit_after_shortcut_last_exit hn le_rfl hu
  let a := shortcutStep^[j] n
  obtain ⟨t, ht⟩ := exists_collatzIterate_eq_shortcutIterate j n
  have haU : HasUnboundedOrbit a := by
    change HasUnboundedOrbit (shortcutStep^[j] n)
    rw [← ht]
    exact hasUnboundedOrbit_iterate hu t
  obtain ⟨c,hc,hW⟩ := htimed a hao hau haU
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop a,hW] with X haX hWX
  have hXp : 0 < X := hao.pos.trans_le haX
  obtain ⟨W,hWD,hWL⟩ := hWX
  obtain ⟨s,hs,hlast⟩ := exists_last_visit_of_unbounded haX haU
  let z := collatzStep^[s] a
  have hzc : ExitCandidate X (H X) z := by
    apply exitCandidate_of_lastExit hXp hs
    intro k
    rw [← iterate_add_apply]
    exact hlast _ (by omega)
  have hzo : Odd z := Nat.odd_iff.mpr (by have h := hzc.2.1; omega)
  have hzU : HasUnboundedOrbit z := hasUnboundedOrbit_iterate haU s
  obtain ⟨q,hq⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hzo).2 ⟨s,rfl⟩
  let shift : ℕ ↪ ℕ := ⟨fun h => h+q, fun _ _ same => Nat.add_right_cancel same⟩
  refine ⟨z,W.map shift,hXp,hzc,hzU,by simpa using hWD,?_⟩
  rw [sum_map]
  apply hWL.trans
  apply sum_le_sum
  intro h _
  exact_mod_cast oddFirstHitClockCell_card_le_of_append hzU hq X h

/-- Under a per-clock integer cap, few heavy comparison clocks and a small
total absolute discrepancy force small integer mass on the whole window. -/
theorem clockWindow_mass_le_of_few_heavy (W : Finset ℕ) (w p : ℕ → ℝ)
    {D X B η τ e : ℝ} (hD : 0 < D) (hX : 0 ≤ X) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hsize : (W.card : ℝ) ≤ D)
    (hcap : ∀ h ∈ W, w h * D ≤ B * X)
    (hcount : ((W.filter fun h => τ * X < p h * D).card : ℝ) ≤ η * D)
    (hvariation : ∑ h ∈ W, |w h-p h| ≤ e*X) :
    ∑ h ∈ W, w h ≤ (B*η+τ+e)*X := by
  let heavy (h : ℕ) : Prop := τ * X < p h * D
  have hlight : ((W.filter fun h => ¬heavy h).card : ℝ) ≤ D := by
    apply le_trans _ hsize
    exact_mod_cast card_filter_le W (fun h => ¬heavy h)
  apply (le_of_mul_le_mul_right ?_ hD)
  calc
    (∑ h ∈ W, w h) * D = ∑ h ∈ W, w h * D := sum_mul _ _ _
    _ ≤ ∑ h ∈ W, ((if heavy h then B*X else τ*X) + |w h-p h| * D) := by
      apply sum_le_sum
      intro h hh
      by_cases hp : heavy h
      · rw [ite_eq_left hp]
        exact (hcap h hh).trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hD.le))
      · rw [ite_eq_right hp]
        have hpp : p h * D ≤ τ*X := le_of_not_gt hp
        have habs := mul_le_mul_of_nonneg_right (le_abs_self (w h-p h)) hD.le
        linarith only [hpp,habs]
    _ = ((W.filter heavy).card : ℝ)*(B*X) +
        ((W.filter fun h => ¬heavy h).card : ℝ)*(τ*X) + (∑ h ∈ W, |w h-p h|)*D := by
      let u (h : ℕ) := if heavy h then B*X else τ*X
      have hU : ∑ h ∈ W.filter heavy, u h = ((W.filter heavy).card : ℝ)*(B*X) := calc
        _ = ∑ _h ∈ W.filter heavy, B*X := sum_congr rfl (fun h hh => ite_eq_left (mem_filter.mp hh).2)
        _ = _ := by simp [nsmul_eq_mul]
      have hL : ∑ h ∈ W.filter (fun h => ¬heavy h), u h =
          ((W.filter fun h => ¬heavy h).card : ℝ)*(τ*X) := calc
        _ = ∑ _h ∈ W.filter (fun h => ¬heavy h), τ*X :=
          sum_congr rfl (fun h hh => ite_eq_right (mem_filter.mp hh).2)
        _ = _ := by simp [nsmul_eq_mul]
      change (∑ h ∈ W, (u h + |w h-p h| * D)) = _
      rw [sum_add_distrib, ← sum_mul, ← sum_filter_add_sum_filter_not W heavy u, hU, hL]
    _ ≤ (η*D)*(B*X) + D*(τ*X) + (e*X)*D := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcount (mul_nonneg hB hX))
        (mul_le_mul_of_nonneg_right hlight (mul_nonneg hτ hX))) (mul_le_mul_of_nonneg_right hvariation hD.le)
    _ = ((B*η+τ+e)*X)*D := by ring

/-- A whole-window prime comparison suffices at absolute error \(o(X)\)
when the prime-side estimate controls the number of large low-visit cells.
The comparison, timed floor and per-clock integer upper are hypotheses. -/
theorem noDivergentOrbit_of_cofinal_few_prime_lowClocks (D : ℕ → ℝ) (H a : ℕ → ℕ)
    (p : ℕ → ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ X, 0 < D X) (htimed : TimedOddAnchorFloor D)
    (hheight : ∀ᶠ X in atTop, 2*2^(a X) ≤ X)
    (hcorr : ∀ᶠ X in atTop, 300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X) ≤ Real.log (4/3 : ℝ))
    (hhigh : ∀ e : ℝ, 0 < e → ∀ᶠ X : ℕ in atTop,
      (1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X))-1))*D X ≤ e*(X : ℝ))
    (hcap : ∀ᶠ X : ℕ in atTop, ∀ z h, ExitCandidate X (H X) z → HasUnboundedOrbit z →
      ((oddFirstHitLowClockCell X z h (2^(a X))).card : ℝ)*D X ≤ B*(X : ℝ))
    (hvariation : ∀ e : ℝ, 0 < e → ∀ᶠ X : ℕ in atTop, ∀ z (W : Finset ℕ),
      ExitCandidate X (H X) z → HasUnboundedOrbit z → (W.card : ℝ) ≤ D X →
      ∑ h ∈ W, |((oddFirstHitLowClockCell X z h (2^(a X))).card : ℝ)-p X z h| ≤ e*(X : ℝ))
    (hfew : ∀ τ η : ℝ, 0 < τ → 0 < η → ∀ N, ∃ X ≥ N, ∀ z (W : Finset ℕ),
      ExitCandidate X (H X) z → HasUnboundedOrbit z → (W.card : ℝ) ≤ D X →
      ((W.filter fun h => τ*(X : ℝ) < p X z h * D X).card : ℝ) ≤ η * D X) :
    NoDivergentOrbit := by
  intro n hn
  by_contra! hu
  obtain ⟨c,hc,hwindow⟩ := eventually_exists_exitClockWindow_of_unbounded D H htimed hn hu
  let e := c/8
  let η := e/(B+1)
  have he : 0 < e := by dsimp [e]; positivity
  have hη : 0 < η := by dsimp [η]; exact div_pos he (by positivity)
  have hηB : B*η ≤ e := by
    calc
      B*η ≤ (B+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = e := by
        have hne : B+1 ≠ 0 := by positivity
        dsimp [η]
        field_simp
  have hall := hwindow.and (hheight.and (hcorr.and ((hhigh e he).and (hcap.and (hvariation e he)))))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hall
  obtain ⟨X,hX,hfewX⟩ := hfew e η he hη N
  obtain ⟨⟨z,W,hXp,hz,hzu,hW,hmass⟩,hHt,hcX,hhi,hcapX,hvarX⟩ := hN X hX
  let w (h : ℕ) := ((oddFirstHitLowClockCell X z h (2^(a X))).card : ℝ)
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hXp
  have hlo : ∑ h ∈ W, w h ≤ (B*η+e+e)*(X : ℝ) :=
    clockWindow_mass_le_of_few_heavy W w (p X z) (hD X) hXR.le hB he.le hW
      (fun h _ => hcapX z h hz hzu) (hfewX z W hz hzu hW) (hvarX z W hz hzu hW)
  let err := 1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X))-1)
  have hza : 2^(a X) ≤ z := by have h := hz.2.2.1; omega
  have herr (h : ℕ) : ((oddFirstHitClockCell X z h).card : ℝ) ≤ w h + err :=
    oddFirstHitClockHighPart_card_le hzu hza hcX
  have heR : 0 ≤ err := by
    have hnonneg : 0 ≤ Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X))-1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    dsimp [err]
    positivity
  have herrsum : (W.card : ℝ)*err ≤ e*(X : ℝ) :=
    (mul_le_mul_of_nonneg_right hW heR).trans (by simpa only [err,mul_comm] using hhi)
  have hblock : c*(X : ℝ) ≤ (B*η+e+e)*(X : ℝ)+e*(X : ℝ) := calc
    _ ≤ ∑ h ∈ W, ((oddFirstHitClockCell X z h).card : ℝ) := hmass
    _ ≤ ∑ h ∈ W, (w h + err) := sum_le_sum (fun h _ => herr h)
    _ = (∑ h ∈ W, w h) + (W.card : ℝ)*err := by simp [sum_add_distrib,nsmul_eq_mul]
    _ ≤ _ := add_le_add hlo herrsum
  have hleft : 0 < c*(X : ℝ) := mul_pos hc hXR
  have hηBX := mul_le_mul_of_nonneg_right hηB hXR.le
  dsimp [e] at hblock hηBX
  linarith only [hleft,hblock,hηBX]

#print axioms eventually_exists_exitClockWindow_of_unbounded
#print axioms clockWindow_mass_le_of_few_heavy
#print axioms noDivergentOrbit_of_cofinal_few_prime_lowClocks

end CollatzConjecture
