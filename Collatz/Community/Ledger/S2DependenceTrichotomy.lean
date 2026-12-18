import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite

/-!
S2 dependence trichotomy, abstract core (jackrichardson, note n-fb8cf12bb6).

For an abstract set `U ⊆ ℕ` (in the source, `U` is the set of Source
parameters `h` with `B = 82 + 288 * h`), a "transport" map `Φ : ℕ → ℕ`
injective on `U` is classified by how `Φ` depends on `U`:

* (A) Unrestricted `Φ`: existence of `Φ` injective on `U` whose value
  count on `[0, H]` is bounded by `f H` is, up to the unavoidable `+1`
  slack, exactly the counting bound `N H ≤ f H`, where
  `N H = |U ∩ [0, H]|`.  The witness is the rank function
  `Φ h = N h`, which is defined from `U` itself, so this is the counting
  bound restated, not a mechanism for it.
* (C) Finite-valued `Φ`: if `Φ` takes only finitely many values and is
  injective on `U`, then `U` is finite.  In particular no finite-valued
  `Φ` is injective on an infinite `U` (e.g. the lacunary set
  `{7 + 8 * 2^k}`), however sparse `U` is.

Part (B) of the source (prescribed/independent `Φ_H` is verbatim the
anti-concentration statement AC_spec) is a definitional identification
and is not formalized here.  No identification of `U` with the actual
Source set, no counting bound for it, and no collision-forcing mechanism
is proved here; neither row-314 callback is discharged.
-/

namespace S2DependenceTrichotomy

open Finset Set

attribute [local instance] Classical.propDecidable

variable {U : Set ℕ}

/-- Counting function `N H = |U ∩ [0, H]|`. -/
noncomputable def count (U : Set ℕ) (H : ℕ) : ℕ :=
  ((Finset.Iic H).filter (· ∈ U)).card

theorem count_mono {H K : ℕ} (h : H ≤ K) : count U H ≤ count U K := by
  unfold count
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Iic] at hx ⊢
  exact ⟨le_trans hx.1 h, hx.2⟩

theorem count_lt_of_mem_lt {u v : ℕ} (_hu : u ∈ U) (hv : v ∈ U) (h : u < v) :
    count U u < count U v := by
  unfold count
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Iic] at hx ⊢
    exact ⟨le_trans hx.1 h.le, hx.2⟩
  · intro hsub
    have : v ∈ (Finset.Iic u).filter (· ∈ U) :=
      hsub (by simp [hv])
    simp only [Finset.mem_filter, Finset.mem_Iic] at this
    exact absurd this.1 (not_le.mpr h)

/-- The rank function `Φ h = |U ∩ [0, h]|` is injective on `U`:
distinct `u < v` in `U` have strictly different counts. -/
theorem rank_injOn : Set.InjOn (count U) U := by
  intro u hu v hv h
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact absurd h (ne_of_lt (count_lt_of_mem_lt hu hv hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (count_lt_of_mem_lt hv hu hgt))

/-- Value count of the rank function on `[0, H]` is at most `N H + 1`:
every value `count U h` for `h ≤ H` lies in `range (count U H + 1)`. -/
theorem rank_image_card_le (H : ℕ) :
    ((Finset.Iic H).image (count U)).card ≤ count U H + 1 := by
  calc ((Finset.Iic H).image (count U)).card
      ≤ (Finset.range (count U H + 1)).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_Iic] at hy
        obtain ⟨h, hh, rfl⟩ := hy
        simp only [Finset.mem_range]
        exact Nat.lt_succ_of_le (count_mono hh)
    _ = count U H + 1 := Finset.card_range _

/-- (A), counting bound ⇒ transport map: if `N H ≤ f H` for all `H`,
the rank function is injective on `U` with value count `≤ f H + 1`
on `[0, H]` (the `+1` is the exponent slack of the source). -/
theorem exists_injOn_of_count_le {f : ℕ → ℕ}
    (hf : ∀ H, count U H ≤ f H) :
    ∃ Φ : ℕ → ℕ, Set.InjOn Φ U ∧
      ∀ H, ((Finset.Iic H).image Φ).card ≤ f H + 1 :=
  ⟨count U, rank_injOn, fun H =>
    le_trans (rank_image_card_le H) (Nat.add_le_add_right (hf H) 1)⟩

/-- (A), transport map ⇒ counting bound: if some `Φ` is injective on
`U` with value count `≤ f H` on `[0, H]`, then `N H ≤ f H`. -/
theorem count_le_of_exists_injOn {f : ℕ → ℕ} {Φ : ℕ → ℕ}
    (hinj : Set.InjOn Φ U)
    (hf : ∀ H, ((Finset.Iic H).image Φ).card ≤ f H) :
    ∀ H, count U H ≤ f H := by
  classical
  intro H
  have h1 : count U H =
      (((Finset.Iic H).filter (· ∈ U)).image Φ).card := by
    rw [Finset.card_image_of_injOn (s := (Finset.Iic H).filter (· ∈ U)) (f := Φ)
      (fun x hx y hy hxy => hinj
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)]
    rfl
  rw [h1]
  exact le_trans (Finset.card_le_card (Finset.image_subset_image
    (Finset.filter_subset _ _))) (hf H)

/-- (A) as a chain up to the `+1` slack: a transport map with value
count `≤ f H` gives the counting bound `N H ≤ f H`, which gives back a
transport map (the rank function) with value count `≤ f H + 1`.
Unrestricted S2 is exactly counting restated. -/
theorem exists_injOn_succ_of_exists_injOn {f : ℕ → ℕ}
    (h : ∃ Φ : ℕ → ℕ, Set.InjOn Φ U ∧
      ∀ H, ((Finset.Iic H).image Φ).card ≤ f H) :
    ∃ Φ : ℕ → ℕ, Set.InjOn Φ U ∧
      ∀ H, ((Finset.Iic H).image Φ).card ≤ f H + 1 := by
  obtain ⟨Φ, hinj, hf⟩ := h
  exact exists_injOn_of_count_le (count_le_of_exists_injOn hinj hf)

/-- (C): a finite-valued `Φ` injective on `U` forces `U` finite,
by pigeonhole: `|U| ≤ |image Φ| < ∞`. -/
theorem finite_of_finite_valued_injOn {Φ : ℕ → ℕ} {s : Finset ℕ}
    (hfin : ∀ h, Φ h ∈ s) (hinj : Set.InjOn Φ U) : U.Finite := by
  apply Set.Finite.of_finite_image (f := Φ)
  · exact Set.Finite.subset (Finset.finite_toSet s) (fun y hy => by
      obtain ⟨x, -, rfl⟩ := hy
      exact Finset.mem_coe.mpr (hfin x))
  · exact hinj

/-- (C), contrapositive: no finite-valued `Φ` is injective on an
infinite `U`, however sparse `U` is. -/
theorem no_finite_valued_injOn_of_infinite (hU : U.Infinite) {Φ : ℕ → ℕ}
    {s : Finset ℕ} (hfin : ∀ h, Φ h ∈ s) : ¬ Set.InjOn Φ U :=
  fun hinj => hU (finite_of_finite_valued_injOn hfin hinj)

/-- The lacunary example of the source, `U = {7 + 8 * 2^k}`, is
infinite, so it admits no finite-valued injective transport map even
though its counting function is logarithmic. -/
theorem lacunary_infinite : {n : ℕ | ∃ k : ℕ, n = 7 + 8 * 2 ^ k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨7 + 8 * 2 ^ a, ⟨a, rfl⟩, ?_⟩
  have h : a < 2 ^ a := Nat.lt_two_pow_self
  omega

theorem no_finite_valued_injOn_lacunary {Φ : ℕ → ℕ} {s : Finset ℕ}
    (hfin : ∀ h, Φ h ∈ s) :
    ¬ Set.InjOn Φ {n : ℕ | ∃ k : ℕ, n = 7 + 8 * 2 ^ k} :=
  no_finite_valued_injOn_of_infinite lacunary_infinite hfin

end S2DependenceTrichotomy

#print axioms S2DependenceTrichotomy.exists_injOn_succ_of_exists_injOn
#print axioms S2DependenceTrichotomy.finite_of_finite_valued_injOn
#print axioms S2DependenceTrichotomy.no_finite_valued_injOn_lacunary
