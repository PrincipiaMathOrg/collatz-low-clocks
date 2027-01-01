import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Global-input strength classification (abstract core)

Formalizes §§1--3 of jackrichardson's note `n-fd517407ea` abstractly.
This is verification/formalization of that argument, not a new mechanism,
and it discharges neither row-314 callback.

Plain meaning: for an abstract set `U ⊆ ℕ` (in the source, the Source set
`U_s = {h | Row314ResidualBuyerRank.Source h}`), inputs split by strength.
Excluding `U` entirely is exactly as strong as whatever conclusion
emptiness of `U` is equivalent to (in the source, by the landed
`source_empty_iff_open_steps`, the conjunction
`NoNontrivialCycle ∧ NoDivergentOrbit`); that landed equivalence is used
here only as the explicit hypothesis `hiff`, not reproved or duplicated.
A descent map `φ : U → U` strictly decreasing a natural-valued potential
already forces `U = ∅`, so it is exclusion in disguise, whereas a map
`φ : U → ℕ` with `φ h < h` alone excludes nothing.  The strictly weaker
targets are counting bounds `N(H) = |U ∩ [0,H]| ≤ f(H)`, and two of their
exact shapes are proved: packing (injection into an independently bounded
finite pool) and flux (weights `a h ≥ 1` on `U`, `a h ≥ -ε h` off `U`,
total weight bounded by a budget plus boundary flux).  The flux form needs
`ε h ≥ 0` explicit, which the source leaves implicit.

Connection to Collatz: with `U = U_s` and `hiff` the landed
`source_empty_iff_open_steps`, any input excluding `U_s` proves both
callbacks, and packing/flux counting bounds imply neither.  Neither
callback is discharged; Collatz is not proved.  Remaining explicit links:
identification of `U` with the actual Source set, an independently defined
pool or flux potential for it, and any counting bound for `U_s` itself.
-/

namespace GlobalInputStrength

attribute [local instance] Classical.propDecidable

variable {U : Set ℕ}

/-- Counting function `N(H) = |U ∩ [0, H]|`. -/
noncomputable def count (U : Set ℕ) (H : ℕ) : ℕ :=
  ((Finset.Iic H).filter (· ∈ U)).card

/-- §1: exclusion strength is exactly callback strength.  Given the
emptiness equivalence `U = ∅ ↔ Callback` (landed for the Source set as
`source_empty_iff_open_steps`, cited here as a hypothesis), any input `G`
implies `U = ∅` iff it implies `Callback`. -/
theorem exclusion_iff_callback {G Callback : Prop}
    (hiff : U = ∅ ↔ Callback) :
    (G → U = ∅) ↔ (G → Callback) :=
  ⟨fun h g => hiff.mp (h g), fun h g => hiff.mpr (h g)⟩

/-- §1 corollary: boundedness reduces `U` to a finite list of concrete
obligations; it is not by itself an exclusion. -/
theorem finite_of_subset_Iic {H₀ : ℕ} (h : U ⊆ Set.Iic H₀) : U.Finite :=
  (Set.finite_Iic H₀).subset h

/-- §2: descent into `U` is exclusion in disguise.  A map `φ : U → U`
strictly decreasing a potential `ρ : U → ℕ` exists iff `U` is empty. -/
theorem descent_iff_empty (ρ : U → ℕ) :
    (∃ φ : U → U, ∀ h : U, ρ (φ h) < ρ h) ↔ U = ∅ := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hne
    -- Strong induction on the potential value: no element of `U` can exist,
    -- since `φ` always produces one with strictly smaller potential.
    have key : ∀ n : ℕ, ∀ h : U, ρ h = n → False := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro h hh
        exact ih (ρ (φ h)) (by rw [← hh]; exact hφ h) (φ h) rfl
    obtain ⟨h, hh⟩ : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    exact key (ρ ⟨h, hh⟩) ⟨h, hh⟩ rfl
  · intro hU
    exact ⟨fun h => (Set.eq_empty_iff_forall_notMem.mp hU h.1 h.2).elim,
      fun h => (Set.eq_empty_iff_forall_notMem.mp hU h.1 h.2).elim⟩

/-- §2 warning, corrected form: a map `φ : U → ℕ` with `φ h < h` alone
excludes nothing, provided `0 ∉ U` (the source's `φ(h) = h - 1` needs
this; at `h = 0` no such value exists).  The landing set, not the
inequality, carries the strength. -/
theorem exists_lt_of_zero_not_mem (h0 : (0 : ℕ) ∉ U) :
    ∃ φ : U → ℕ, ∀ h : U, φ h < h.1 :=
  ⟨fun h => h.1 - 1, fun h => by
    have : h.1 ≠ 0 := fun hh => h0 (hh ▸ h.2)
    show h.1 - 1 < h.1
    omega⟩

/-- The near-miss shape is compatible with `U` nonempty. -/
theorem lt_map_nonempty_countermodel :
    ∃ U : Set ℕ, U.Nonempty ∧ ∃ φ : U → ℕ, ∀ h : U, φ h < h.1 :=
  ⟨{7}, ⟨7, rfl⟩, fun _ => 6, fun h => by
    have : h.1 = 7 := h.2
    show (6 : ℕ) < h.1
    omega⟩

/-- §3(a) Packing: an injection from `U ∩ [0,H]` into a finite pool `P`
bounds the count by `|P|`.  The content is entirely in `P` being defined
and bounded independently of `U`; with `P = U ∩ [0,H]` it is a tautology. -/
theorem count_le_card_of_injOn_pool {H : ℕ} {P : Finset ℕ} {Φ : ℕ → ℕ}
    (hmaps : ∀ h ≤ H, h ∈ U → Φ h ∈ P)
    (hinj : ∀ a ≤ H, a ∈ U → ∀ b ≤ H, b ∈ U → Φ a = Φ b → a = b) :
    count U H ≤ P.card := by
  unfold count
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact hmaps a (Finset.mem_Iic.mp ha'.1) ha'.2
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    exact hinj a (Finset.mem_Iic.mp ha'.1) ha'.2 b
      (Finset.mem_Iic.mp hb'.1) hb'.2 hab

/-- §3(a) with an explicit bound `f` on the pool size. -/
theorem count_le_of_packing {H f : ℕ} {P : Finset ℕ} {Φ : ℕ → ℕ}
    (hP : P.card ≤ f)
    (hmaps : ∀ h ≤ H, h ∈ U → Φ h ∈ P)
    (hinj : ∀ a ≤ H, a ∈ U → ∀ b ≤ H, b ∈ U → Φ a = Φ b → a = b) :
    count U H ≤ f :=
  le_trans (count_le_card_of_injOn_pool hmaps hinj) hP

/-- §3(b) Flux/energy: weights `a h ≥ 1` on `U`, `a h ≥ -ε h` off `U`
(with `ε h ≥ 0` explicit), and total weight up to `H` at most budget `C`
plus boundary flux `F`, give `N(H) ≤ C + F + Σ_{h≤H} ε h`.  Again
tautological unless `a`, `C`, `F` come from an independent quantity. -/
theorem count_le_of_flux {H : ℕ} {a ε : ℕ → ℝ} {C F : ℝ}
    (hε : ∀ h ≤ H, 0 ≤ ε h)
    (hon : ∀ h ≤ H, h ∈ U → 1 ≤ a h)
    (hoff : ∀ h ≤ H, h ∉ U → -ε h ≤ a h)
    (htotal : ∑ h ∈ Finset.Iic H, a h ≤ C + F) :
    (count U H : ℝ) ≤ C + F + ∑ h ∈ Finset.Iic H, ε h := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Iic H)
    (· ∈ U) a
  have hon' : (count U H : ℝ) ≤
      ∑ h ∈ (Finset.Iic H).filter (· ∈ U), a h := by
    unfold count
    calc (((Finset.Iic H).filter (· ∈ U)).card : ℝ)
        = ∑ _h ∈ (Finset.Iic H).filter (· ∈ U), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ (Finset.Iic H).filter (· ∈ U), a h := by
          apply Finset.sum_le_sum
          intro h hh
          have hh' := Finset.mem_filter.mp hh
          exact hon h (Finset.mem_Iic.mp hh'.1) hh'.2
  have hoff' : -∑ h ∈ Finset.Iic H, ε h ≤
      ∑ h ∈ (Finset.Iic H).filter (· ∉ U), a h := by
    have h1 : ∑ h ∈ (Finset.Iic H).filter (· ∉ U), (-ε h) ≤
        ∑ h ∈ (Finset.Iic H).filter (· ∉ U), a h := by
      apply Finset.sum_le_sum
      intro h hh
      have hh' := Finset.mem_filter.mp hh
      exact hoff h (Finset.mem_Iic.mp hh'.1) hh'.2
    have h2 : ∑ h ∈ (Finset.Iic H).filter (· ∉ U), ε h ≤
        ∑ h ∈ Finset.Iic H, ε h := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro h hh _
        exact hε h (Finset.mem_Iic.mp hh)
    rw [Finset.sum_neg_distrib] at h1
    linarith
  linarith [hsplit ▸ htotal]

/-- §3 strict weakness, minimal form: a counting bound with a fixed finite
right-hand side is compatible with `U` nonempty, so counting alone does
not imply exclusion (hence neither callback).  The source's sharper
countermodel is the lacunary set `{7 + 8 * 2^k}`, checked exactly in the
accompanying verifier. -/
theorem counting_bound_nonempty_countermodel :
    ∃ U : Set ℕ, U.Nonempty ∧ ∀ H : ℕ, count U H ≤ 1 := by
  refine ⟨{7}, ⟨7, rfl⟩, fun H => ?_⟩
  refine count_le_of_packing (P := {0}) (Φ := fun _ => 0) (by simp)
    (fun h _ _ => by simp) ?_
  intro a _ ha b _ hb _
  have ha' : a = 7 := ha
  have hb' : b = 7 := hb
  rw [ha', hb']

#print axioms exclusion_iff_callback
#print axioms finite_of_subset_Iic
#print axioms descent_iff_empty
#print axioms exists_lt_of_zero_not_mem
#print axioms lt_map_nonempty_countermodel
#print axioms count_le_card_of_injOn_pool
#print axioms count_le_of_packing
#print axioms count_le_of_flux
#print axioms counting_bound_nonempty_countermodel

end GlobalInputStrength
