import Collatz.Community.Ledger.UniformLandingFloor

/-!
# An atom-mass floor at permanent orbit minima

Theorem M of the effective-Mazur notes (Layer 9). Let `m` be odd, prime to 3,
with every forward `collatzStep` iterate of `m` at least `m`. Then the lower
density of the starts whose whole orbit has minimum `m` is at least `1/(A*m)`,
where `A` is any constant for which the landed
`UniformLandingFloor.uniform_cells` holds.

Proof: take `R = a = m` in `uniform_cells`. A start whose first odd visit
`≤ m` is `m` never goes below `m`: a value `x < m` would halve down to an odd
value `≤ x < m`, which is a visit no earlier than `m`, hence a value of the
orbit of `m`, hence `≥ m`.

* `minimum_of_landing`: the cell lies in the orbit-minimum set.
* `atom_mass_floor`: `w m m ≤ liminf` and `1/(A*m) ≤ liminf`.
* `atom_tail_floor`: the same bound for the upper density of `{min ≥ m}`.
* `no_permanent_atom_of_small_tail`: Corollary M1.
* `exists_atom_constant`: the same, with `A` from `uniform_cells`.
-/

namespace CollatzConjecture.Ceiling.PermanentAtomMassFloor

open Filter Topology Function
open CollatzConjecture.Ceiling.UniformLandingFloor

/-- The whole orbit of `n` has minimum value `m`. -/
def OrbitMinIs (m n : ℕ) : Prop :=
  reachesTarget m n ∧ ∀ i, m ≤ collatzStep^[i] n

/-- Every value on the orbit of `n` is at least `g`. -/
def OrbitMinGe (g n : ℕ) : Prop :=
  ∀ i, g ≤ collatzStep^[i] n

/-- `m` is never undercut by its own forward orbit. -/
def PermanentAtom (m : ℕ) : Prop :=
  ∀ i, m ≤ collatzStep^[i] m

/-- Exactly the property that `uniform_cells` provides for `A` and `w`. -/
def CellConstant (A : ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  0 < A ∧ ∀ R a,
    Tendsto (positiveStartsFraction (fun x => firstOddLanding R x = some a))
      atTop (𝓝 (w R a)) ∧
    Tendsto (positiveStartsFraction (fun x => Odd x ∧ firstOddLanding R x = some a))
      atTop (𝓝 (w R a/2)) ∧
    (Odd a → ¬3 ∣ a → a ≤ R → 1 ≤ A*R*w R a)

theorem exists_cellConstant : ∃ A w, CellConstant A w :=
  uniform_cells

private lemma step_even {x : ℕ} (h : Even x) : collatzStep x = x / 2 := by
  have e : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl
  rw [e, ite_eq_left h]

/-- Halving a positive number reaches an odd value no larger than it. -/
lemma odd_below (x : ℕ) (hx : 0 < x) :
    ∃ t, Odd (collatzStep^[t] x) ∧ collatzStep^[t] x ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases he : Even x
    · have h2 : 0 < x / 2 := by
        obtain ⟨k, hk⟩ := he
        omega
      obtain ⟨t, ho, hl⟩ := ih (x / 2) (by omega) h2
      refine ⟨t + 1, ?_, ?_⟩
      · rw [iterate_succ_apply, step_even he]; exact ho
      · rw [iterate_succ_apply, step_even he]; omega
    · exact ⟨0, Nat.not_even_iff_odd.mp he, le_rfl⟩

private lemma landing_eq (R x : ℕ) :
    firstOddLanding R x = (by
      classical
      exact if h : ∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x)
        then some (collatzStep^[Nat.find h] x) else none) := rfl

/-- The landing cell at `m` lies inside the set of starts with orbit minimum `m`. -/
theorem minimum_of_landing {m n : ℕ} (hp : PermanentAtom m)
    (hl : firstOddLanding m n = some m) : OrbitMinIs m n := by
  classical
  have hspec := firstOddLanding_some_spec hl
  by_cases h : ∃ i, collatzStep^[i] n ≤ m ∧ Odd (collatzStep^[i] n)
  · rw [landing_eq, dite_eq_left h, Option.some.injEq] at hl
    -- `k` is the first odd visit at most `m`, and its value is `m`
    set k := Nat.find h with hk
    have tail : ∀ j, k ≤ j → m ≤ collatzStep^[j] n := by
      intro j hj
      have : collatzStep^[j] n = collatzStep^[j - k] m := by
        rw [← hl, ← iterate_add_apply, Nat.sub_add_cancel hj]
      rw [this]; exact hp _
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exfalso
        have z : ∀ i, collatzStep^[i] 0 = 0 := by
          intro i
          induction i with
          | zero => rfl
          | succ i ih =>
            rw [iterate_succ_apply', ih]
            exact step_even (by decide)
        obtain ⟨i, hi⟩ := hspec.2.2
        have := hspec.2.1
        rw [← hi, h0, z] at this
        exact Nat.not_odd_zero this
      · exact h0
    refine ⟨hspec.2.2, fun i => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ho, hle⟩ := odd_below _ (iterate_collatzStep_pos hn i)
    rw [← iterate_add_apply] at ho hle
    have hk' : k ≤ t + i := Nat.find_min' h ⟨by omega, ho⟩
    have := tail _ hk'
    omega
  · rw [landing_eq, dite_eq_right h] at hl
    exact absurd hl (by simp)

lemma fraction_le_one (P : ℕ → Prop) (N : ℕ) : positiveStartsFraction P N ≤ 1 := by
  classical
  have e : positiveStartsFraction P N =
      (((Finset.range N).filter fun j => P (j + 1)).card : ℝ) / N := rfl
  rw [e]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range N).le

lemma fraction_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N := by
  classical
  have e : ∀ S : ℕ → Prop, positiveStartsFraction S N =
      (((Finset.range N).filter fun j => S (j + 1)).card : ℝ) / N := fun _ => rfl
  rw [e, e]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ => h (j+1))

/-- **Theorem M.** At a permanent odd unit `m`, the starts with orbit minimum `m`
have lower density at least the landing-cell mass `w m m`, hence at least `1/(A*m)`. -/
theorem atom_mass_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {m : ℕ}
    (ho : Odd m) (h3 : ¬3 ∣ m) (hp : PermanentAtom m) :
    w m m ≤ liminf (positiveStartsFraction (OrbitMinIs m)) atTop ∧
      1 / (A * m) ≤ liminf (positiveStartsFraction (OrbitMinIs m)) atTop := by
  obtain ⟨Apos, h⟩ := hA
  have t := (h m m).1
  have floor := (h m m).2.2 ho h3 le_rfl
  have first : w m m ≤ liminf (positiveStartsFraction (OrbitMinIs m)) atTop := by
    rw [← t.liminf_eq]
    exact liminf_le_liminf
      (Eventually.of_forall fun N => fraction_mono (fun n hn => minimum_of_landing hp hn) N)
      t.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)
  refine ⟨first, le_trans ?_ first⟩
  have hm : (0:ℝ) < m := by exact_mod_cast ho.pos
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The same floor for the upper density of the starts whose orbit stays `≥ m`. -/
theorem atom_tail_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {m : ℕ}
    (ho : Odd m) (h3 : ¬3 ∣ m) (hp : PermanentAtom m) :
    1 / (A * m) ≤ limsup (positiveStartsFraction (OrbitMinGe m)) atTop := by
  obtain ⟨Apos, h⟩ := hA
  have t := (h m m).1
  have floor := (h m m).2.2 ho h3 le_rfl
  have first : w m m ≤ limsup (positiveStartsFraction (OrbitMinGe m)) atTop := by
    rw [← t.limsup_eq]
    exact limsup_le_limsup
      (Eventually.of_forall fun N =>
        fraction_mono (fun n hn => (minimum_of_landing hp hn).2) N)
      t.isBoundedUnder_ge.isCoboundedUnder_le
      (isBoundedUnder_of ⟨1, fun N => fraction_le_one _ N⟩)
  have hm : (0:ℝ) < m := by exact_mod_cast ho.pos
  refine le_trans ?_ first
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Corollary M1.** If the upper density of `{n : orbit min ≥ g}` is at most
`g^(-1-ε)/A` for every `g ≥ g₀`, there is no permanent odd unit `m ≥ max g₀ 2`. -/
theorem no_permanent_atom_of_small_tail {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w)
    {g₀ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ g : ℕ, g₀ ≤ g →
      limsup (positiveStartsFraction (OrbitMinGe g)) atTop ≤ (g:ℝ) ^ (-1 - ε) / A)
    {m : ℕ} (hg : g₀ ≤ m) (h2 : 2 ≤ m) (ho : Odd m) (h3 : ¬3 ∣ m) :
    ¬PermanentAtom m := by
  intro hp
  have lo := atom_tail_floor hA ho h3 hp
  have hi := hU m hg
  have Apos := hA.1
  have hm : (1:ℝ) < m := by exact_mod_cast h2
  have hm0 : (0:ℝ) < m := by linarith
  have key : (m:ℝ) ^ (-1 - ε) < (m:ℝ)⁻¹ := by
    rw [Real.rpow_sub hm0, Real.rpow_neg_one, div_eq_mul_inv, ← Real.rpow_neg hm0.le]
    · have : (m:ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm (by linarith)
      have hi : (0:ℝ) < (m:ℝ)⁻¹ := inv_pos.mpr hm0
      nlinarith
  have e : 1 / (A * m) = (m:ℝ)⁻¹ / A := by field_simp
  have : (m:ℝ)⁻¹ / A ≤ (m:ℝ) ^ (-1 - ε) / A := e ▸ lo.trans hi
  have := (div_le_div_iff_of_pos_right Apos).mp this
  linarith

/-- Corollary M1 with the constant of the landed `uniform_cells`, packaged. -/
theorem exists_atom_constant :
    ∃ A : ℝ, 0 < A ∧
      (∀ m : ℕ, Odd m → ¬3 ∣ m → PermanentAtom m →
        1 / (A * m) ≤ liminf (positiveStartsFraction (OrbitMinIs m)) atTop) ∧
      (∀ (g₀ : ℕ) (ε : ℝ), 0 < ε →
        (∀ g : ℕ, g₀ ≤ g →
          limsup (positiveStartsFraction (OrbitMinGe g)) atTop ≤ (g:ℝ) ^ (-1 - ε) / A) →
        ∀ m : ℕ, g₀ ≤ m → 2 ≤ m → Odd m → ¬3 ∣ m → ¬PermanentAtom m) := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun m ho h3 hp => (atom_mass_floor hA ho h3 hp).2,
    fun g₀ ε hε hU m hg h2 ho h3 => no_permanent_atom_of_small_tail hA hε hU hg h2 ho h3⟩

end CollatzConjecture.Ceiling.PermanentAtomMassFloor

#print axioms CollatzConjecture.Ceiling.PermanentAtomMassFloor.exists_atom_constant
#print axioms CollatzConjecture.Ceiling.PermanentAtomMassFloor.atom_mass_floor
#print axioms CollatzConjecture.Ceiling.PermanentAtomMassFloor.no_permanent_atom_of_small_tail
