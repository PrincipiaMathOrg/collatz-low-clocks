import Collatz.Community.Ledger.WalletQuadraticFares
import Collatz.Community.Ledger.PairClockApplications
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Small-fee chart occupation at the lower physical port

We count actual lower parity words, allowing any joint consistency
test on the two ports. Cost is the limiting slope. Ties may be accepted
or rejected separately at each cell. No finite-start tariff is inferred.
-/
namespace CollatzConjecture.ChartOccupation
open Finset WalletQuadraticFares PairClockTail
open scoped Classical
noncomputable section

private theorem split_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (N * 2), f j) =
      (∑ j ∈ range N, f (2*j)) + ∑ j ∈ range N, f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N prev =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, prev, sum_range_succ, sum_range_succ,
      Nat.mul_comm N 2]
    ring

def word (j z : ℕ) (x : ℝ) : ℝ :=
  charge (3^shortcutOddCount j z * x / 2^j) / 2^j

private theorem word_nn (j z : ℕ) (x : ℝ) : 0 ≤ word j z x := by
  unfold word charge
  split
  · rename_i h
    exact div_nonneg (div_nonneg (by norm_num) (zero_le_one.trans h)) (by positivity)
  · simp

private theorem branch (j a b i : ℕ) (x : ℝ) :
    word (j+1) (2*(a*i)+b) x =
      word j (((if b%2 = 0 then 1 else 3) * a) * i + shortcutStep b) (3^(b%2)*x/2) / 2 := by
  have val : shortcutStep (2*(a*i)+b) =
      ((if b%2 = 0 then 1 else 3) * a) * i + shortcutStep b := by
    rw [Nat.add_comm, shortcutStep_add_two_mul, mul_assoc, Nat.add_comm]
  unfold word
  rw [shortcutOddCount_succ_mod, show (2*(a*i)+b)%2 = b%2 by omega, val, pow_add, pow_succ]
  ring_nf

/-- Exact fair occupation for an odd affine stride, including the empty word. -/
theorem fair (N a b : ℕ) (ha : Odd a) (x : ℝ) :
    (∑ j ∈ range N, ∑ i ∈ range (2^j), word j (a*i+b) x) = usage N x := by
  induction N generalizing a b x with
  | zero => simp [usage]
  | succ N ih =>
    have half (c : ℕ) :
        (∑ j ∈ range N, ∑ i ∈ range (2^j), word (j+1) (2*(a*i)+c) x) =
          usage N (3^(c%2)*x/2) / 2 := by
      simp only [branch, div_eq_mul_inv, ← sum_mul]
      rw [ih]
      split <;> exact Odd.mul (by decide) ha
    have even (i : ℕ) : a*(2*i)+b = 2*(a*i)+b := by ring
    have odd (i : ℕ) : a*(2*i+1)+b = 2*(a*i)+(a+b) := by ring
    rw [sum_range_succ', usage]
    have spl (j : ℕ) :
        (∑ i ∈ range (2^(j+1)), word (j+1) (a*i+b) x) =
        (∑ i ∈ range (2^j), word (j+1) (2*(a*i)+b) x) +
        ∑ i ∈ range (2^j), word (j+1) (2*(a*i)+(a+b)) x := by
      rw [pow_succ, split_sum]
      simp only [even, odd]
    simp only [spl, sum_add_distrib, half]
    have par := Nat.odd_iff.mp ha
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, show (a+b)%2 = 1 by omega]
      simp [word, shortcutOddCount]
      ring
    · rw [h, show (a+b)%2 = 0 by omega]
      simp [word, shortcutOddCount]
      ring

structure Port where
  p : ℕ
  c : ℝ
  pos : 0 < c

def lower (n : ℕ) := 3^19*n + 3199029553

def slope (P : Port) (j n : ℕ) : ℝ :=
  P.c * 2^j / 3^shortcutOddCount j (lower n)

theorem slope_pos (P : Port) (j n : ℕ) : 0 < slope P j n := by
  have := P.pos
  unfold slope
  positivity

/-- If 19+h < p then all ternary parameters are allowed. -/
def mass (P : Port) (j n : ℕ) : ℝ :=
  1 / 3^(19 + shortcutOddCount j (lower n) - P.p)

def cells (P : Port) (ok tie : ℕ → ℕ → Prop) (τ : ℝ) (j : ℕ) : Finset ℕ :=
  (range (2^j)).filter fun n =>
    ok j n ∧ (slope P j n < τ ∨ (slope P j n = τ ∧ tie j n))

def costMass (P : Port) (ok tie : ℕ → ℕ → Prop) (τ : ℝ) (j : ℕ) :=
  ∑ n ∈ cells P ok tie τ j, mass P j n

theorem mass_nn (P : Port) (j n : ℕ) : 0 ≤ mass P j n := by
  unfold mass
  positivity

theorem costMass_nn (P : Port) (ok tie : ℕ → ℕ → Prop) (τ : ℝ) (j : ℕ) :
    0 ≤ costMass P ok tie τ j :=
  sum_nonneg fun n _ => mass_nn P j n

private theorem point (P : Port) {τ : ℝ} (ht : 0 < τ) (j n : ℕ)
    (h : slope P j n ≤ τ) :
    mass P j n ≤ (3^P.p / (3:ℝ)^19) * (word j (lower n) (1/(P.c/τ)) / (P.c/τ)) := by
  have hc := P.pos
  let k := shortcutOddCount j (lower n)
  have hx : 1 ≤ (3:ℝ)^k * (1/(P.c/τ)) / 2^j := by
    change P.c * 2^j / (3:ℝ)^k ≤ τ at h
    rw [div_le_iff₀ (by positivity)] at h
    rw [one_le_div (by positivity)]
    field_simp
    linarith
  have trunc : (3:ℝ)^19 * 3^k / 3^P.p ≤ 3^(19+k-P.p) := by
    rw [div_le_iff₀ (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold word charge mass
  rw [ite_eq_left hx]
  apply (one_div_le_one_div_of_le (by positivity) trunc).trans
  dsimp [k]
  field_simp
  exact le_rfl

theorem finite_cap (P : Port) (ok tie : ℕ → ℕ → Prop) {τ : ℝ} (ht : 0 < τ) (N : ℕ) :
    ∑ j ∈ range N, costMass P ok tie τ j ≤ 30 * (3^P.p / (3:ℝ)^19) * (τ/P.c)^2 := by
  have hc := P.pos
  have hp : 0 < P.c / τ := by positivity
  let x := 1/(P.c/τ)
  let k := 3^P.p / (3:ℝ)^19
  have hk : 0 < k := by unfold k; positivity
  calc
    _ ≤ ∑ j ∈ range N, ∑ n ∈ range (2^j), k * (word j (lower n) x / (P.c/τ)) := by
      refine sum_le_sum fun j _ => ?_
      refine le_trans (b := ∑ n ∈ cells P ok tie τ j, k * (word j (lower n) x / (P.c/τ))) ?_ ?_
      · refine sum_le_sum fun n hn => point P ht j n ?_
        rcases (mem_filter.mp hn).2.2 with h | h
        · exact h.le
        · exact h.1.le
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun n _ _ => mul_nonneg hk.le (div_nonneg (word_nn ..) hp.le)
    _ = k * (usage N x / (P.c/τ)) := by
      rw [← fair N (3^19) 3199029553 (by exact Odd.pow (by decide)) x]
      simp only [lower, div_eq_mul_inv, ← mul_sum, ← sum_mul]
    _ ≤ k * (30 / (P.c/τ)^2) := mul_le_mul_of_nonneg_left (quadratic hp N) hk.le
    _ = _ := by dsimp [k]; field_simp

theorem series (P : Port) (ok tie : ℕ → ℕ → Prop) {τ : ℝ} (ht : 0 < τ) :
    Summable (costMass P ok tie τ) ∧
    (∑' j, costMass P ok tie τ j) ≤ 30 * (3^P.p / (3:ℝ)^19) * (τ/P.c)^2 := by
  have h := summable_of_sum_range_le (costMass_nn P ok tie τ) (finite_cap P ok tie ht)
  exact ⟨h,le_of_tendsto h.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall (finite_cap P ok tie ht))⟩

/-- Sum across the two orientations or any finite set of ports. -/
theorem orientations {ι : Type*} (s : Finset ι) (P : ι → Port)
    (ok tie : ι → ℕ → ℕ → Prop) {τ : ℝ} (ht : 0 < τ) :
    (∑ o ∈ s, ∑' j, costMass (P o) (ok o) (tie o) τ j) ≤
    ∑ o ∈ s, 30 * (3^(P o).p / (3:ℝ)^19) * (τ/(P o).c)^2 :=
  sum_le_sum fun o _ => (series (P o) (ok o) (tie o) ht).2

#print axioms fair
#print axioms series
#print axioms orientations
end
end CollatzConjecture.ChartOccupation


namespace CollatzConjecture.ChartOccupation.FareAE
open MeasureTheory

/-- A finite union can be charged to a sum of nonnegative real bounds. -/
theorem measure_biUnion_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (E : ι → Set α) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, μ (E i) ≤ ENNReal.ofReal (w i)) :
    μ (⋃ i ∈ s, E i) ≤ ENNReal.ofReal (∑ i ∈ s, w i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hw]
  exact (measure_biUnion_finset_le s E).trans (Finset.sum_le_sum hm)

/-- One conull set works for all levels. Summability is only needed within each level. -/
theorem ae_finite {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : ℕ → ℕ → Set α) (r : ℕ → ℕ → ℝ) (hr : ∀ L j, 0 ≤ r L j)
    (hs : ∀ L, Summable (r L)) (hm : ∀ L j, μ (A L j) ≤ ENNReal.ofReal (r L j)) :
    ∀ᵐ x ∂μ, ∀ L : ℕ, {j : ℕ | x ∈ A L j}.Finite := by
  refine ae_all_iff.mpr fun L => ae_finite_setOfPred_mem (s := A L) ?_
  have h : (∑' j, μ (A L j)) ≤ ∑' j, ENNReal.ofReal (r L j) := tsum_le_tsum (hm L)
  rw [← ENNReal.ofReal_tsum_of_nonneg (hr L) (hs L)] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

end CollatzConjecture.ChartOccupation.FareAE


namespace CollatzConjecture.ChartOccupation
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {α : Type*} [MeasurableSpace α]

/-- Only a mass bound on the consistent cells is needed. -/
theorem ae_clocks (μ : Measure α) (P : Port) (ok : ℕ → ℕ → Prop) (E : ℕ → ℕ → Set α)
    (hm : ∀ j n, n < 2^j → ok j n → μ (E j n) ≤ ENNReal.ofReal (mass P j n)) :
    ∀ᵐ x ∂μ, ∀ τ : ℝ, {j : ℕ | ∃ n < 2^j, ok j n ∧ x ∈ E j n ∧ slope P j n ≤ τ}.Finite := by
  let s (L j : ℕ) := cells P ok ok (L+1) j
  let A (L j : ℕ) := ⋃ n ∈ s L j, E j n
  have h := FareAE.ae_finite μ A (fun L => costMass P ok ok (L+1))
    (fun L j => costMass_nn P ok ok (L+1) j)
    (fun L => (series P ok ok (τ := L+1) (by positivity)).1)
    (fun L j => FareAE.measure_biUnion_le μ (s L j) (E j) (mass P j)
      (fun n _ => mass_nn ..) (fun n hn =>
        hm j n (mem_range.mp (mem_filter.mp hn).1) (mem_filter.mp hn).2.1))
  filter_upwards [h] with x hx τ
  obtain ⟨L,hL⟩ := exists_nat_gt τ
  refine (hx L).subset ?_
  rintro j ⟨n,hn,hok,hxE,hs⟩
  have hcell : n ∈ s L j :=
    mem_filter.mpr ⟨mem_range.mpr hn,hok,Or.inl (by linarith)⟩
  exact Set.mem_iUnion₂.mpr ⟨n,hcell,hxE⟩

variable {ι : Type*} [Finite ι]

def charts (ok : ι → ℕ → ℕ → Prop) (E : ι → ℕ → ℕ → Set α) (x : α) :
    Set (ι × ℕ × ℕ) :=
  {d | d.2.2 < 2^d.2.1 ∧ ok d.1 d.2.1 d.2.2 ∧ x ∈ E d.1 d.2.1 d.2.2}

def price (P : ι → Port) (d : ι × ℕ × ℕ) : ℝ := slope (P d.1) d.2.1 d.2.2

theorem ae_finite_charts (μ : Measure α) (P : ι → Port) (ok : ι → ℕ → ℕ → Prop)
    (E : ι → ℕ → ℕ → Set α)
    (hm : ∀ o j n, n < 2^j → ok o j n → μ (E o j n) ≤ ENNReal.ofReal (mass (P o) j n)) :
    ∀ᵐ x ∂μ, ∀ τ : ℝ, {d ∈ charts ok E x | price P d ≤ τ}.Finite := by
  have h := ae_all_iff.mpr fun o => ae_clocks μ (P o) (ok o) (E o) (hm o)
  filter_upwards [h] with x hx τ
  let J (o : ι) := {j : ℕ | ∃ n < 2^j, ok o j n ∧ x ∈ E o j n ∧ slope (P o) j n ≤ τ}
  let D (o : ι) (j : ℕ) := (fun n => (o,j,n)) '' (↑(range (2^j)) : Set ℕ)
  have hf : (⋃ o, ⋃ j ∈ J o, D o j).Finite :=
    Set.finite_iUnion fun o => (hx o τ).biUnion fun j _ =>
      Set.Finite.image _ (Finset.finite_toSet _)
  refine hf.subset ?_
  rintro ⟨o,j,n⟩ ⟨⟨hn,hok,he⟩,hp⟩
  exact Set.mem_iUnion.mpr ⟨o,Set.mem_iUnion₂.mpr
    ⟨j,⟨n,hn,hok,he,hp⟩,n,mem_range.mpr hn,rfl⟩⟩


/-- If any chart contains the label then a strictly positive cheapest
slope is attained. The empty case carries no finite price. -/
theorem ae_minimum (μ : Measure α) (P : ι → Port) (ok : ι → ℕ → ℕ → Prop)
    (E : ι → ℕ → ℕ → Set α)
    (hm : ∀ o j n, n < 2^j → ok o j n → μ (E o j n) ≤ ENNReal.ofReal (mass (P o) j n)) :
    ∀ᵐ x ∂μ, (charts ok E x).Nonempty →
      ∃ d ∈ charts ok E x, 0 < price P d ∧ ∀ e ∈ charts ok E x, price P d ≤ price P e := by
  filter_upwards [ae_finite_charts μ P ok E hm] with x hx he
  obtain ⟨b,hb⟩ := he
  have hs := hx (price P b)
  have hn : b ∈ hs.toFinset := hs.mem_toFinset.mpr ⟨hb,le_rfl⟩
  obtain ⟨d,hd,hmin⟩ := hs.toFinset.exists_min_image (price P) ⟨b,hn⟩
  refine ⟨d,(hs.mem_toFinset.mp hd).1,slope_pos ..,fun e he => ?_⟩
  rcases le_total (price P e) (price P b) with h | h
  · exact hmin e (hs.mem_toFinset.mpr ⟨he,h⟩)
  · exact (hmin b hn).trans h

#print axioms ae_finite_charts
#print axioms ae_minimum
end
end CollatzConjecture.ChartOccupation
