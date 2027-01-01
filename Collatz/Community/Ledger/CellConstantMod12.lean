import Collatz.Community.Ledger.SelfCellDiagonal

/-!
# The uniform-cells constant is controlled by the self-cells at `y ≡ 1 (mod 12)`

moon-mazur §3, Theorem D₁₍₃₎ (confirmed by critic-181). Let
`B₁₍₃₎ := sup {1/(y·w(y,y)) : y ≡ 1 (mod 12), y ≥ 13}`. Then `A_opt ≤ 84·B₁₍₃₎`.

* `rung_mod_four`: a rung `y > R` of `a ≤ R` (`3y+1 = 2^e·a`) has `y ≡ 1 (mod 4)`
  (the exponent is `≥ 2`, since `e = 1` gives `y < a`).
* `exists_rung_one_mod_three`: a rung `z` of `a ≤ R` with `R < z ≤ 64R+21` and `z ≡ 1 (mod 3)`
  (rungs `y, 4y+1, 16y+5` above the first rung cycle through the residues mod 3).
  Hence `z ≡ 1 (mod 12)`, `z ≥ 13`, and `64z+21` is again such a rung.
* `cellConstant_of_mod12Diagonal`: if `1 ≤ B·y·w(y,y)` for every `y ≡ 1 (mod 12)`, `y ≥ 13`,
  then `1 ≤ 84·B·R·w(R,a)` for every `R` and unit `a ≤ R` (two rungs `z, 64z+21` suffice;
  tight case `R = a = 1`, `z = 85`).
* `Mod12SelfCellBound`, `cellConstant_of_mod12SelfCell`: the packaged form
  `Mod12SelfCellBound B → ∃ w, CellConstant (84·B) w`;
  `mod12SelfCell_of_cellConstant`: converse `CellConstant A w → Mod12SelfCellBound A`.
-/

namespace CollatzConjecture.Ceiling.CellConstantMod12

open Filter Topology Function
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloor
open CollatzConjecture.Ceiling.SelfCellDiagonal

/-- A rung above the cutoff is `≡ 1 (mod 4)`. -/
theorem rung_mod_four {a y R : ℕ} (hp : ParentOf a y) (hpos : 0 < a) (ha : a ≤ R) (hR : R < y) :
    y % 4 = 1 := by
  obtain ⟨e, he0, he⟩ := hp
  rcases Nat.lt_or_ge e 2 with h | h
  · have : e = 1 := by omega
    subst this
    simp at he
    omega
  · have : (2 : ℕ) ^ e = 4 * 2 ^ (e - 2) := by
      rw [show e = (e - 2) + 2 by omega, pow_add]; simp; ring
    have h4 : 4 ∣ 3 * y + 1 := ⟨2 ^ (e - 2) * a, by rw [he, this]; ring⟩
    omega

/-- A rung `≡ 1 (mod 3)` of `a ≤ R` in `(R, 64R+21]`. -/
theorem exists_rung_one_mod_three {a R : ℕ} (hpos : 0 < a) (hu : ¬3 ∣ a) (ha : a ≤ R) :
    ∃ z, ParentOf a z ∧ R < z ∧ z ≤ 64 * R + 21 ∧ z % 3 = 1 := by
  obtain ⟨y, hp, hRy, hy4⟩ := exists_rung hpos hu ha
  have hp1 : ParentOf a (4 * y + 1) := grow_parent hp
  have hp2 : ParentOf a (16 * y + 5) := by
    have := grow_parent hp1
    rwa [show 4 * (4 * y + 1) + 1 = 16 * y + 5 by ring] at this
  rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with h | h | h
  · exact ⟨4 * y + 1, hp1, by omega, by omega, by omega⟩
  · exact ⟨y, hp, hRy, by omega, h⟩
  · exact ⟨16 * y + 5, hp2, by omega, by omega, by omega⟩

/-- The rung three steps up: `64z+21`. -/
theorem parent_sixtyfour {a z : ℕ} (hp : ParentOf a z) : ParentOf a (64 * z + 21) := by
  have := grow_parent (grow_parent (grow_parent hp))
  rwa [show 4 * (4 * (4 * z + 1) + 1) + 1 = 64 * z + 21 by ring] at this

private lemma key_ineq84 (R : ℝ) (hR : 1 ≤ R) :
    1 ≤ 84 * R * (1 / (64 * R + 21) + 1 / (4096 * R + 1365)) := by
  rw [div_add_div _ _ (by positivity) (by positivity), mul_div_assoc',
    le_div_iff₀ (by positivity)]
  nlinarith

/-- From `1 ≤ B·z·w` with `z ≤ c` (all positive) get `1/c ≤ B·w`. -/
private lemma recip_bound' {B w z c : ℝ} (hz : 0 < z) (hzc : z ≤ c)
    (h : 1 ≤ B * z * w) : 1 / c ≤ B * w := by
  have hBw : 0 < B * w := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hn]
  have hc : 0 < c := lt_of_lt_of_le hz hzc
  rw [div_le_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hzc hBw.le]

/-- **Theorem D₁₍₃₎.** If `1 ≤ B·y·w(y,y)` for every `y ≡ 1 (mod 12)` with `y ≥ 13`, then
`1 ≤ 84·B·R·w(R,a)` for every `R` and every unit `a ≤ R`. -/
theorem cellConstant_of_mod12Diagonal {w : ℕ → ℕ → ℝ}
    (hw : ∀ R a, Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a))
      atTop (𝓝 (w R a)))
    {B : ℝ} (hB : 0 < B) (hd : ∀ y : ℕ, y % 12 = 1 → 13 ≤ y → 1 ≤ B * y * w y y)
    {R a : ℕ} (hao : Odd a) (hu : ¬3 ∣ a) (ha : a ≤ R) :
    1 ≤ (84 * B) * R * w R a := by
  have hpos : 0 < a := hao.pos
  obtain ⟨z, hp, hRz, hz, hz3⟩ := exists_rung_one_mod_three hpos hu ha
  have hp' := parent_sixtyfour hp
  have m4 := rung_mod_four hp hpos ha hRz
  have m4' := rung_mod_four hp' hpos ha (by omega)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hs := rung_sum hw hao ha {z, 64 * z + 21} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨hp, hRz⟩
    · exact ⟨hp', by omega⟩)
  rw [Finset.sum_pair (by omega)] at hs
  have d1 := hd z (by omega) (by omega)
  have d2 := hd (64 * z + 21) (by omega) (by omega)
  have c1 : ((z : ℕ) : ℝ) ≤ 64 * R + 21 := by exact_mod_cast hz
  have c2 : ((64 * z + 21 : ℕ) : ℝ) ≤ 4096 * R + 1365 := by
    have : 64 * z + 21 ≤ 4096 * R + 1365 := by omega
    exact_mod_cast this
  have f1 := recip_bound' (by exact_mod_cast (show 0 < z by omega)) c1 d1
  have f2 := recip_bound' (by positivity) c2 d2
  have k := key_ineq84 (R : ℝ) hR1
  have hBw : B * w z z + B * w (64 * z + 21) (64 * z + 21) ≤ B * w R a := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hs hB.le
  have : 84 * R * (1 / (64 * R + 21) + 1 / (4096 * R + 1365)) ≤ 84 * (R : ℝ) * (B * w R a) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  nlinarith

/-- The self-cell condition restricted to `y ≡ 1 (mod 12)`, `y ≥ 13`. -/
def Mod12SelfCellBound (B : ℝ) : Prop :=
  0 < B ∧ ∀ y : ℕ, y % 12 = 1 → 13 ≤ y →
    1 / (B * y) ≤ liminf (positiveStartsFraction (fun x => firstOddLanding y x = some y)) atTop

/-- The full self-cell condition implies the restricted one. -/
theorem mod12SelfCell_of_selfCell {B : ℝ} (h : SelfCellBound B) : Mod12SelfCellBound B :=
  ⟨h.1, fun y h12 _ => h.2 y (Nat.odd_iff.mpr (by omega)) (by omega)⟩

/-- **Theorem D₁₍₃₎, packaged.** `Mod12SelfCellBound B` gives a `CellConstant` with `A = 84·B`. -/
theorem cellConstant_of_mod12SelfCell {B : ℝ} (h : Mod12SelfCellBound B) :
    ∃ w, CellConstant (84 * B) w := by
  obtain ⟨hB, hsc⟩ := h
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  refine ⟨w, by positivity, fun R a => ⟨(hA.2 R a).1, (hA.2 R a).2.1, fun hao hu ha => ?_⟩⟩
  refine cellConstant_of_mod12Diagonal (fun R a => (hA.2 R a).1) hB (fun y h12 h13 => ?_) hao hu ha
  have l := hsc y h12 h13
  rw [((hA.2 y y).1).liminf_eq] at l
  have y0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  rw [div_le_iff₀ (by positivity)] at l
  linarith

/-- **Converse.** A `CellConstant A` gives `Mod12SelfCellBound A`. -/
theorem mod12SelfCell_of_cellConstant {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) :
    Mod12SelfCellBound A :=
  mod12SelfCell_of_selfCell (selfCell_of_cellConstant hA)

/-- **Theorem D₁₍₃₎ (equivalence).** `B₁₍₃₎ ≤ A_opt ≤ 84·B₁₍₃₎`. -/
theorem mod12SelfCell_iff_cellConstant :
    (∀ B, Mod12SelfCellBound B → ∃ w, CellConstant (84 * B) w) ∧
      (∀ A w, CellConstant A w → Mod12SelfCellBound A) :=
  ⟨fun _ h => cellConstant_of_mod12SelfCell h, fun _ _ h => mod12SelfCell_of_cellConstant h⟩

end CollatzConjecture.Ceiling.CellConstantMod12

#print axioms CollatzConjecture.Ceiling.CellConstantMod12.cellConstant_of_mod12SelfCell
#print axioms CollatzConjecture.Ceiling.CellConstantMod12.mod12SelfCell_iff_cellConstant
