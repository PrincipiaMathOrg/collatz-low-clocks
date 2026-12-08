import Collatz.Ledger.PrimeLowClockWindows

/-! # Reverse smoothing at one clock cell -/

namespace CollatzConjecture

open Finset
open scoped Classical

/-- The weight of shifts declared bad at a point in the integer cell. -/
noncomputable def markedShiftWeight (J : Finset ℕ) (bad : ℕ → ℕ → Prop)
    (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ J.filter (bad m), w (m-j)

/-- Reverse smoothing on a finite cell loses only the weights of bad shifts
from points inside that same cell. The successful shift is injective. -/
theorem reverseSmoothing_sum_le_cell_add_marked (A J : Finset ℕ)
    (bad : ℕ → ℕ → Prop) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (horder : ∀ m ∈ A, ∀ j ∈ J, j ≤ m)
    (hgood : ∀ m ∈ A, ∀ j ∈ J, ¬bad m j → m-j ∈ A) :
    (∑ m ∈ A, ∑ j ∈ J, w (m-j)) ≤
      (J.card : ℝ)*(∑ m ∈ A, w m) + ∑ m ∈ A, markedShiftWeight J bad w m := by
  have hterm (j : ℕ) (hj : j ∈ J) :
      (∑ m ∈ A, w (m-j)) ≤ (∑ m ∈ A, w m) +
        ∑ m ∈ A.filter (fun m => bad m j), w (m-j) := by
    let G := A.filter (fun m => ¬bad m j)
    have hsub : G.image (fun m => m-j) ⊆ A := by
      intro u hu
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
      exact hgood m (mem_filter.mp hm).1 j hj (mem_filter.mp hm).2
    have hi : Set.InjOn (fun m : ℕ => m-j) G := by
      intro m hm n hn he
      have hma : m ∈ A := (mem_filter.mp hm).1
      have hna : n ∈ A := (mem_filter.mp hn).1
      have hmj := horder m hma j hj
      have hnj := horder n hna j hj
      change m-j = n-j at he
      omega
    have hbound : (∑ m ∈ G, w (m-j)) ≤ ∑ m ∈ A, w m := by
      rw [← sum_image hi]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw m)
    have hpart := sum_filter_add_sum_filter_not A (fun m => bad m j) (fun m => w (m-j))
    change (∑ m ∈ A.filter (fun m => bad m j), w (m-j)) +
        (∑ m ∈ G, w (m-j)) = _ at hpart
    rw [← hpart, add_comm]
    exact add_le_add hbound le_rfl
  have hcomm :
      (∑ j ∈ J, ∑ m ∈ A.filter (fun m => bad m j), w (m-j)) =
        ∑ m ∈ A, markedShiftWeight J bad w m := by
    simp only [markedShiftWeight, sum_filter]
    exact sum_comm
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ J, ((∑ m ∈ A, w m) + ∑ m ∈ A.filter (fun m => bad m j), w (m-j)) :=
      sum_le_sum hterm
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcomm]

/-- A lower approximation by the short prime average turns the reverse
smoothing identity into a one-sided estimate of the integer cell. -/
theorem card_le_weightedCell_of_reverseSmoothing (A J : Finset ℕ) (hJ : J.Nonempty)
    (bad : ℕ → ℕ → Prop) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (E : ℝ)
    (horder : ∀ m ∈ A, ∀ j ∈ J, j ≤ m)
    (hgood : ∀ m ∈ A, ∀ j ∈ J, ¬bad m j → m-j ∈ A)
    (happrox : (J.card : ℝ)*(A.card : ℝ) ≤
      (∑ m ∈ A, ∑ j ∈ J, w (m-j))+(J.card : ℝ)*E) :
    (A.card : ℝ) ≤ (∑ m ∈ A, w m)+E+(∑ m ∈ A, markedShiftWeight J bad w m)/(J.card : ℝ) := by
  have hJpos : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hJ
  have hsum := reverseSmoothing_sum_le_cell_add_marked A J bad w hw horder hgood
  apply le_of_mul_le_mul_left ?_ hJpos
  calc
    _ ≤ (∑ m ∈ A, ∑ j ∈ J, w (m-j)) + (J.card : ℝ)*E := happrox
    _ ≤ _ := add_le_add hsum le_rfl
    _ = _ := by
      field_simp [hJpos.ne']
      ring

/-- A relative cardinality bound for one row of a clock cell combines
with a second moment on the entire row to bound its marked weight. -/
theorem sum_markedWeight_le_of_row_secondMoment (A R : Finset ℕ) (hsub : A ⊆ R)
    (w : ℕ → ℝ) {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hA : (A.card : ℝ) ≤ κ*(R.card : ℝ))
    (hsecond : (∑ m ∈ R, w m ^ 2) ≤ L*(R.card : ℝ)) :
    (∑ m ∈ A, w m) ≤ Real.sqrt (κ*L)*(R.card : ℝ) := by
  have hsum := sum_mul_sq_le_sq_mul_sq A w (fun _ => (1 : ℝ))
  have hcs : (∑ m ∈ A, w m)^2 ≤ (∑ m ∈ A, w m^2)*(A.card : ℝ) := by
    simpa [nsmul_eq_mul] using hsum
  have hpart : (∑ m ∈ A, w m^2) ≤ ∑ m ∈ R, w m^2 :=
    sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => sq_nonneg (w m))
  have hnonneg : 0 ≤ Real.sqrt (κ*L)*(R.card : ℝ) := by positivity
  have hbound : (∑ m ∈ A, w m)^2 ≤ (Real.sqrt (κ*L)*(R.card : ℝ))^2 := calc
    _ ≤ (∑ m ∈ A, w m^2)*(A.card : ℝ) := hcs
    _ ≤ (L*(R.card : ℝ))*(κ*(R.card : ℝ)) :=
      mul_le_mul (hpart.trans hsecond) hA (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hκ hL)]; ring
  by_contra! hfail
  have hsq := mul_self_lt_mul_self hnonneg hfail
  nlinarith only [hsq,hbound]

/-- A one-sided prime upper on each low-visit cell suffices for excluding
divergence under the timed floor, high-prefix error, and arithmetic comparison. -/
theorem noDivergentOrbit_of_cofinal_small_prime_lowClockAtoms (D : ℕ → ℝ) (H a : ℕ → ℕ)
    (p : ℕ → ℕ → ℕ → ℝ) (hD : ∀ X, 0 < D X) (htimed : TimedOddAnchorFloor D)
    (hheight : ∀ᶠ X in Filter.atTop, 2*2^(a X) ≤ X)
    (hcorr : ∀ᶠ X in Filter.atTop,
      300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X) ≤ Real.log (4/3 : ℝ))
    (hhigh : ∀ e : ℝ, 0 < e → ∀ᶠ X : ℕ in Filter.atTop,
      (1+(X : ℝ)*(Real.exp (300*(99/50 : ℝ)^10*(99/100 : ℝ)^(a X))-1))*D X ≤ e*(X : ℝ))
    (hcompare : ∀ e : ℝ, 0 < e → ∀ᶠ X : ℕ in Filter.atTop, ∀ z h,
      ExitCandidate X (H X) z → HasUnboundedOrbit z →
      ((oddFirstHitLowClockCell X z h (2^(a X))).card : ℝ)*D X ≤
        p X z h * D X + e*(X : ℝ))
    (hprime : ∀ e : ℝ, 0 < e → ∀ R, ∃ X ≥ R, ∀ z h,
      ExitCandidate X (H X) z → HasUnboundedOrbit z → p X z h * D X ≤ e*(X : ℝ)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_cofinal_small_firstHitClockAtoms D H hD htimed
  intro e he R
  have hthird : 0 < e/3 := by positivity
  have hv := hheight.and (hcorr.and ((hhigh (e/3) hthird).and (hcompare (e/3) hthird)))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hv
  obtain ⟨X,hX,hP⟩ := hprime (e/3) hthird (max R N)
  obtain ⟨hheightX,hcorX,hhighX,hcompareX⟩ := hN X ((le_max_right _ _).trans hX)
  refine ⟨X,(le_max_left _ _).trans hX,fun z h hz hzu => ?_⟩
  have hza : 2^(a X) ≤ z := by have h := hz.2.2.1; omega
  have hb := mul_le_mul_of_nonneg_right
    (oddFirstHitClockHighPart_card_le (X := X) (h := h) hzu hza hcorX) (hD X).le
  rw [add_mul] at hb
  linarith only [hb,hhighX,hcompareX z h hz hzu,hP z h hz hzu]

#print axioms reverseSmoothing_sum_le_cell_add_marked
#print axioms card_le_weightedCell_of_reverseSmoothing
#print axioms sum_markedWeight_le_of_row_secondMoment
#print axioms noDivergentOrbit_of_cofinal_small_prime_lowClockAtoms

end CollatzConjecture
