import Collatz.Community.Ledger.HeightGapBasinFloor

/-!
# cycmin-cells: Theorem D reads self-cells only at descending units

Refines lean-66 (SelfCellDiagonal). The hypothesis of Theorem D is only ever used at rungs
`y > R ≥ a` of `a`, and every such rung has `y ≡ 1 (mod 4)`, `y > 1` (`rung_desc`). So the
cell constant `A = (256/15)·B` follows from self-cell floors at descending units alone; `y = 1`
and cycle minima (whose odd successor is larger, cf. `desc_drops`) need no hypothesis.
-/

namespace CollatzConjecture.Ceiling.CycMinCells

open Filter Topology Function
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloor

/-- The self-cell condition: the self-cell of every unit `y` has lower density `≥ 1/(B·y)`. -/
def SelfCellBound (B : ℝ) : Prop :=
  0 < B ∧ ∀ y : ℕ, Odd y → ¬3 ∣ y →
    1 / (B * y) ≤ liminf (positiveStartsFraction (fun x => firstOddLanding y x = some y)) atTop

private lemma step_odd'' {x : ℕ} (h : Odd x) : collatzStep x = 3 * x + 1 := by
  have e : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl
  rw [e, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

lemma halve_pow (a e j : ℕ) (h : j ≤ e) : collatzStep^[j] (2 ^ e * a) = 2 ^ (e - j) * a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega),
      show e - j = (e - (j + 1)) + 1 by omega, pow_succ, mul_comm (2 ^ (e - (j + 1))) 2,
      mul_assoc, step_double]

lemma parent_odd {a y : ℕ} (hp : ParentOf a y) : Odd y := by
  obtain ⟨e, he, h⟩ := hp
  have : 2 ∣ 2 ^ e * a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) a
  rw [← h] at this
  rw [Nat.odd_iff]; omega

/-- The orbit of a rung `y` (`3y+1 = 2^e·a`): `2^(e+1-j)·a` at step `j ∈ [1, e+1]`. -/
lemma rung_iter {a y e : ℕ} (h : 3 * y + 1 = 2 ^ e * a) (hy : Odd y) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ e + 1) : collatzStep^[j] y = 2 ^ (e + 1 - j) * a := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [iterate_succ_apply, step_odd'' hy, h, halve_pow a e j (by omega)]
  congr 2; omega

lemma rung_even {a y e : ℕ} (h : 3 * y + 1 = 2 ^ e * a) (hy : Odd y) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ e) : Even (collatzStep^[j] y) := by
  rw [rung_iter h hy j h1 (by omega), show e + 1 - j = (e - j) + 1 by omega, pow_succ]
  exact ⟨2 ^ (e - j) * a, by ring⟩

/-- **Lemma 2.1 (containment).** The self-cell of a rung `y > R` of `a ≤ R` lies in the landing
cell of `a` at cutoff `R`. -/
theorem rung_landing {a y R n : ℕ} (hao : Odd a) (ha : a ≤ R) (hR : R < y) (hp : ParentOf a y)
    (hl : firstOddLanding y n = some y) : firstOddLanding R n = some a := by
  classical
  obtain ⟨e, he0, he⟩ := hp
  have hy := parent_odd ⟨e, he0, he⟩
  obtain ⟨k, hk, hmin⟩ := landing_first hl
  have va : collatzStep^[e + 1 + k] n = a := by
    rw [iterate_add_apply, hk, rung_iter he hy (e + 1) (by omega) le_rfl]; simp
  have ex : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n) :=
    ⟨e + 1 + k, by rw [va]; exact ⟨ha, hao⟩⟩
  have eq : firstOddLanding R n = (by
      classical
      exact if h : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n)
        then some (collatzStep^[Nat.find h] n) else none) := rfl
  rw [eq, dite_eq_left ex, Option.some.injEq]
  have hle : Nat.find ex ≤ e + 1 + k :=
    Nat.find_min' ex ⟨by rw [va]; exact ha, by rw [va]; exact hao⟩
  obtain ⟨s1, s2⟩ := Nat.find_spec ex
  have hkm : k ≤ Nat.find ex := hmin _ (by omega) s2
  rcases Nat.eq_or_lt_of_le hle with h | h
  · rw [h, va]
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + k := ⟨Nat.find ex - k, by omega⟩
    rw [hj, iterate_add_apply, hk] at s1 s2
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; rw [iterate_zero_apply] at s1; omega
    · exact (Nat.not_even_iff_odd.mpr s2) (rung_even he hy j h0 (by omega))

/-- **Lemma 2.1 (disjointness).** -/
theorem rung_disjoint {a y y' R n : ℕ} (hao : Odd a) (ha : a ≤ R) (hR : R < y)
    (hp : ParentOf a y) (hp' : ParentOf a y') (hle : y ≤ y')
    (hl : firstOddLanding y n = some y) (hl' : firstOddLanding y' n = some y') : y = y' := by
  obtain ⟨e', he0, he'⟩ := hp'
  have hy := parent_odd hp
  have hy' := parent_odd ⟨e', he0, he'⟩
  obtain ⟨k, hk, hmin⟩ := landing_first hl
  obtain ⟨k', hk', hmin'⟩ := landing_first hl'
  have h1 : k' ≤ k := hmin' k (by rw [hk]; exact hle) (by rw [hk]; exact hy)
  have va : collatzStep^[e' + 1 + k'] n = a := by
    rw [iterate_add_apply, hk', rung_iter he' hy' (e' + 1) (by omega) le_rfl]; simp
  have h2 : k ≤ e' + 1 + k' := hmin _ (by rw [va]; omega) (by rw [va]; exact hao)
  have h3 : k ≠ e' + 1 + k' := by intro h; rw [h, va] at hk; omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + k' := ⟨k - k', by omega⟩
  rw [iterate_add_apply, hk'] at hk
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp at hk; exact hk.symm
  · exfalso
    have := rung_even he' hy' j h0 (by omega)
    rw [hk] at this
    exact (Nat.not_even_iff_odd.mpr hy) this

/-- **Rung sum.** Over any finite set of rungs `y > R` of `a ≤ R`, `Σ w(y,y) ≤ w(R,a)`. -/
theorem rung_sum {w : ℕ → ℕ → ℝ}
    (hw : ∀ R a, Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a))
      atTop (𝓝 (w R a)))
    {a R : ℕ} (hao : Odd a) (ha : a ≤ R) (s : Finset ℕ) (hs : ∀ y ∈ s, ParentOf a y ∧ R < y) :
    ∑ y ∈ s, w y y ≤ w R a := by
  have t : Tendsto (fun N => ∑ y ∈ s, positiveStartsFraction
      (fun n => firstOddLanding y n = some y) N) atTop (𝓝 (∑ y ∈ s, w y y)) :=
    tendsto_finsetSum _ fun y _ => hw y y
  refine le_of_tendsto_of_tendsto' t (hw R a) fun N => sum_fraction_le _ _ _ ?_ ?_ N
  · intro y hy n hn
    exact rung_landing hao ha (hs y hy).2 (hs y hy).1 hn
  · intro y hy y' hy' n h h'
    rcases le_total y y' with hle | hle
    · exact rung_disjoint hao ha (hs y hy).2 (hs y hy).1 (hs y' hy').1 hle h h'
    · exact (rung_disjoint hao ha (hs y' hy').2 (hs y' hy').1 (hs y hy).1 hle h' h).symm


/-- A rung `y > R ≥ a` of `a` (`3y+1 = 2^e·a`) is *descending*: `y ≡ 1 (mod 4)` and `y > 1`.
In particular it is never `1` and never the least odd point of a cycle (whose odd successor
is larger). -/
lemma rung_desc {a y R : ℕ} (hp : ParentOf a y) (hpos : 0 < a) (ha : a ≤ R) (hR : R < y) :
    y % 4 = 1 ∧ 1 < y := by
  obtain ⟨e, he, h⟩ := hp
  rcases e with _ | _ | e
  · omega
  · simp at h; omega
  · have : 3 * y + 1 = 4 * (2 ^ e * a) := by rw [h]; ring
    omega


/-- A rung of `a ≤ R` in `(R, 4R+1]`. -/
theorem exists_rung {a R : ℕ} (hpos : 0 < a) (hu : ¬3 ∣ a) (ha : a ≤ R) :
    ∃ y, ParentOf a y ∧ R < y ∧ y ≤ 4 * R + 1 := by
  obtain ⟨r, hr, hp⟩ := small_parent hpos hu
  suffices H : ∀ d x, R + 1 - x = d → ParentOf a x → x ≤ 4 * R + 1 →
      ∃ y, ParentOf a y ∧ R < y ∧ y ≤ 4 * R + 1 from H _ r rfl hp (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x hd hx hx4
    by_cases h : R < x
    · exact ⟨x, hx, h, hx4⟩
    · exact ih (R + 1 - (4 * x + 1)) (by omega) (4 * x + 1) rfl (grow_parent hx) (by omega)

private lemma key_ineq (R : ℝ) (hR : 1 ≤ R) :
    15 ≤ 256 * R * (1 / (16 * R + 5) + 1 / (64 * R + 21)) := by
  rw [div_add_div _ _ (by positivity) (by positivity), mul_div_assoc',
    le_div_iff₀ (by positivity)]
  nlinarith

/-- From `1 ≤ B·z·w` with `z ≤ c` (all positive) get `1/c ≤ B·w`. -/
private lemma recip_bound {B w z c : ℝ} (_hB : 0 < B) (hz : 0 < z) (hzc : z ≤ c)
    (h : 1 ≤ B * z * w) : 1 / c ≤ B * w := by
  have hBw : 0 < B * w := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hn]
  have hc : 0 < c := lt_of_lt_of_le hz hzc
  rw [div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hzc hBw.le]

/-- **Theorem D (descending form).** If `1 ≤ B·y·w(y,y)` for every unit `y ≡ 1 (mod 4)`, `y > 1`, then `1 ≤ (256/15)·B·R·w(R,a)` for
every `R` and every unit `a ≤ R`. -/
theorem cellConstant_of_descDiagonal {w : ℕ → ℕ → ℝ}
    (hw : ∀ R a, Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a))
      atTop (𝓝 (w R a)))
    {B : ℝ} (hB : 0 < B) (hd : ∀ y : ℕ, Odd y → ¬3 ∣ y → y % 4 = 1 → 1 < y → 1 ≤ B * y * w y y)
    {R a : ℕ} (hao : Odd a) (hu : ¬3 ∣ a) (ha : a ≤ R) :
    1 ≤ (256 / 15 * B) * R * w R a := by
  have hpos : 0 < a := hao.pos
  obtain ⟨y, hp, hRy, hy4⟩ := exists_rung hpos hu ha
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  by_cases h3 : y % 3 = 0
  · -- the live rungs are `4y+1` and `16y+5`
    have hp1 : ParentOf a (4 * y + 1) := grow_parent hp
    have hp2 : ParentOf a (16 * y + 5) := by
      have := grow_parent hp1
      rwa [show 4 * (4 * y + 1) + 1 = 16 * y + 5 by ring] at this
    have hs := rung_sum hw hao ha {4 * y + 1, 16 * y + 5} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hp1, by omega⟩
      · exact ⟨hp2, by omega⟩)
    rw [Finset.sum_pair (by omega)] at hs
    have d1 := hd (4 * y + 1) (parent_odd hp1) (by omega) (rung_desc hp1 hpos ha (by omega)).1 (rung_desc hp1 hpos ha (by omega)).2
    have d2 := hd (16 * y + 5) (parent_odd hp2) (by omega) (rung_desc hp2 hpos ha (by omega)).1 (rung_desc hp2 hpos ha (by omega)).2
    have c1 : ((4 * y + 1 : ℕ) : ℝ) ≤ 16 * R + 5 := by
      have : 4 * y + 1 ≤ 16 * R + 5 := by omega
      exact_mod_cast this
    have c2 : ((16 * y + 5 : ℕ) : ℝ) ≤ 64 * R + 21 := by
      have : 16 * y + 5 ≤ 64 * R + 21 := by omega
      exact_mod_cast this
    have f1 := recip_bound hB (by positivity) c1 d1
    have f2 := recip_bound hB (by positivity) c2 d2
    have k := key_ineq (R : ℝ) hR1
    have hBw : B * w (4 * y + 1) (4 * y + 1) + B * w (16 * y + 5) (16 * y + 5) ≤ B * w R a := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hs hB.le
    have : 256 * R * (1 / (16 * R + 5) + 1 / (64 * R + 21)) ≤ 256 * (R : ℝ) * (B * w R a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    nlinarith
  · -- `y` itself is live
    have hs := rung_sum hw hao ha {y} (by
      intro z hz; rw [Finset.mem_singleton] at hz; subst hz; exact ⟨hp, hRy⟩)
    rw [Finset.sum_singleton] at hs
    have d := hd y (parent_odd hp) (by omega) (rung_desc hp hpos ha hRy).1 (rung_desc hp hpos ha hRy).2
    have cy : (y : ℝ) ≤ 5 * R := by
      have : y ≤ 5 * R := by omega
      exact_mod_cast this
    have y0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    have f := recip_bound hB y0 cy d
    have : B * w y y ≤ B * w R a := mul_le_mul_of_nonneg_left hs hB.le
    have g : 1 / (5 * R) ≤ B * w R a := f.trans this
    rw [div_le_iff₀ (by positivity)] at g
    nlinarith


/-- The descending self-cell condition. -/
def DescSelfCellBound (B : ℝ) : Prop :=
  0 < B ∧ ∀ y : ℕ, Odd y → ¬3 ∣ y → y % 4 = 1 → 1 < y →
    1 / (B * y) ≤ liminf (positiveStartsFraction (fun x => firstOddLanding y x = some y)) atTop

/-- **Packaged.** `DescSelfCellBound B` gives a `CellConstant` with `A = (256/15)·B`. -/
theorem cellConstant_of_descSelfCell {B : ℝ} (h : DescSelfCellBound B) :
    ∃ w, CellConstant (256 / 15 * B) w := by
  obtain ⟨hB, hsc⟩ := h
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  refine ⟨w, by positivity, fun R a => ⟨(hA.2 R a).1, (hA.2 R a).2.1, fun hao hu ha => ?_⟩⟩
  refine cellConstant_of_descDiagonal (fun R a => (hA.2 R a).1) hB (fun y hy hu h4 h1 => ?_) hao hu ha
  have l := hsc y hy hu h4 h1
  rw [((hA.2 y y).1).liminf_eq] at l
  have y0 : (0 : ℝ) < y := by exact_mod_cast hy.pos
  rw [div_le_iff₀ (by positivity)] at l
  linarith

/-- **Self-cells at `1` and at cycle minima are not an extra hypothesis.** Under the descending
bound, every unit `y` (in particular `y = 1` and the least point of any cycle) has
`1 ≤ (256/15)·B·y·w(y,y)`. -/
theorem selfCell_all_of_desc {w : ℕ → ℕ → ℝ}
    (hw : ∀ R a, Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a))
      atTop (𝓝 (w R a)))
    {B : ℝ} (hB : 0 < B) (hd : ∀ y : ℕ, Odd y → ¬3 ∣ y → y % 4 = 1 → 1 < y → 1 ≤ B * y * w y y)
    {y : ℕ} (hy : Odd y) (hu : ¬3 ∣ y) : 1 ≤ (256 / 15 * B) * y * w y y :=
  cellConstant_of_descDiagonal hw hB hd hy hu le_rfl

/-- The odd successor of a descending unit is smaller: `y % 4 = 1`, `y > 1` ⇒ two steps of
`collatzStep` reach `(3y+1)/4 < y`. Hence `y` is not the least point of a cycle. -/
theorem desc_drops {y : ℕ} (hy : Odd y) (h4 : y % 4 = 1) (h1 : 1 < y) :
    collatzStep^[3] y = (3 * y + 1) / 4 ∧ (3 * y + 1) / 4 < y := by
  obtain ⟨m, rfl⟩ : ∃ m, y = 4 * m + 1 := ⟨y / 4, by omega⟩
  refine ⟨?_, by omega⟩
  have e1 : collatzStep (4 * m + 1) = 2 * (2 * (3 * m + 1)) := by rw [step_odd'' hy]; ring
  simp only [iterate_succ_apply', iterate_zero_apply]
  rw [e1, step_double, step_double]; omega

end CollatzConjecture.Ceiling.CycMinCells

#print axioms CollatzConjecture.Ceiling.CycMinCells.cellConstant_of_descSelfCell
#print axioms CollatzConjecture.Ceiling.CycMinCells.selfCell_all_of_desc
#print axioms CollatzConjecture.Ceiling.CycMinCells.desc_drops
