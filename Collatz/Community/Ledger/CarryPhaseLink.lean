import Mathlib
import Collatz.Community.Ledger.CarryMajorant
import Collatz.Community.Ledger.CarryPhaseLattice

/-!
# Carry phase link: carry-bit Lemma 6 on the `ξ*` tree, and Theorem D read off the phase lattice

`CarryMajorant.beta x t j = (x·3^{-(j+1)} mod 2^{t+3}) / 2^{t+3}` is the middle-branch phase
at a lattice node. `CarryPhaseLattice.phase δ L m = (δ·3^{-m} mod 2^L) / 2^L`.

* `beta_eq_phase`: `beta x t j = phase x (t+3) (j+1)` for every integer frequency `x`.
* `phase_shift`: if `3x ≡ δ (mod 2^L)` then `phase x L m = phase δ L (m+1)`.
* `beta_eq_phase_crit` (**carry-bit Lemma 6**, node form): at the critical frequency
  `3x = δ − a·2^N` with `t + 3 ≤ N`, `beta x t j = phase δ (t+3) (j+2)`; node `(i, j)` of the
  `theoremD_g` lattice has `L = t₀ + 2(I − i) + 1`, `m = j + 2`.
* `tadic δ L m`: least residue of `−δ·2^{-L}` mod `3^m` (the 3-adic digits `{−δ2^{−L}}₃·3^m`);
  `phase_eq_tadic`: `phase δ L m = fract(tadic/3^m + δ/(3^m 2^L))`, with `0 ≤ tadic/3^m < 1`.
* `theoremD_phase`: `theoremD_g` with `good` read off the landed lattice: a node is good only
  if `phase δ L m` (equivalently `tadic/3^m + δ/(3^m 2^L)`, `theoremD_tadic`) is not `k`-bad.
  The only remaining hypothesis is the worst-path good-node count `g₀ ≤ minGood good I 0 0`.
-/

namespace CollatzConjecture.CarryPhaseLink

open CollatzConjecture.CarryOneStep
open CollatzConjecture.CarryMajorant (beta theoremD_g nu)

noncomputable section

/-- Bridge: a `ZMod (2^L)` equality of integer casts is an `Int.ModEq`. -/
lemma modEq_of_zmod {L : ℕ} {a b : ℤ} (h : (a : ZMod (2 ^ L)) = (b : ZMod (2 ^ L))) :
    a ≡ b [ZMOD (2 : ℤ) ^ L] := by
  have := (ZMod.intCast_eq_intCast_iff a b (2 ^ L)).mp h
  simpa using this

/-- `beta x t j = phase x (t+3) (j+1)`: the CarryMajorant node phase is a lattice phase. -/
theorem beta_eq_phase (x : ℤ) (t j : ℕ) :
    beta x t j = CarryPhaseLattice.phase x (t + 3) (j + 1) := by
  set w : ZMod (2 ^ (t + 3)) := nu (t + 2) x (j + 1) with hw
  have hspec : (3 : ZMod (2 ^ (t + 3))) ^ (j + 1) * w = (x : ZMod (2 ^ (t + 3))) := by
    rw [hw, nu, mul_comm, mul_assoc, ← mul_pow,
      mul_comm (TwoAdicSyracDecay.inv3 (t + 2 + 1)), TwoAdicSyracDecay.three_mul_inv3,
      one_pow, mul_one]
  have hcast : ((((3 : ℤ) ^ (j + 1) * (w.val : ℤ)) : ℤ) : ZMod (2 ^ (t + 3))) =
      (x : ZMod (2 ^ (t + 3))) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hspec
  have hmod := modEq_of_zmod hcast
  rw [CarryPhaseLattice.phase_eq_of_modEq hmod]
  have hlt : (w.val : ℚ) < 2 ^ (t + 3) := by
    have := ZMod.val_lt w
    exact_mod_cast this
  have h0 : (0 : ℚ) ≤ (w.val : ℚ) / 2 ^ (t + 3) := by positivity
  have h1 : (w.val : ℚ) / 2 ^ (t + 3) < 1 := by
    rw [div_lt_one (by positivity)]; exact hlt
  have : ((((w.val : ℕ) : ℤ) : ℚ)) = (w.val : ℚ) := by push_cast; rfl
  rw [this, Int.fract_eq_self.mpr ⟨h0, h1⟩]
  rfl

/-- Shift: `3x ≡ δ (mod 2^L)` gives `phase x L m = phase δ L (m+1)`. -/
theorem phase_shift {x δ : ℤ} {L : ℕ} (m : ℕ) (h : 3 * x ≡ δ [ZMOD (2 : ℤ) ^ L]) :
    CarryPhaseLattice.phase x L m = CarryPhaseLattice.phase δ L (m + 1) := by
  have hA : (3 : ℤ) ^ (m + 1) * CarryPhaseLattice.resid x L m ≡ δ [ZMOD (2 : ℤ) ^ L] := by
    calc (3 : ℤ) ^ (m + 1) * CarryPhaseLattice.resid x L m
        = 3 * ((3 : ℤ) ^ m * CarryPhaseLattice.resid x L m) := by ring
      _ ≡ 3 * x [ZMOD (2 : ℤ) ^ L] := (CarryPhaseLattice.resid_spec x L m).mul_left _
      _ ≡ δ [ZMOD (2 : ℤ) ^ L] := h
  rw [CarryPhaseLattice.phase_eq_of_modEq hA]
  have hlt := CarryPhaseLattice.phase_lt_one x L m
  have h0 := CarryPhaseLattice.phase_nonneg x L m
  rw [CarryPhaseLattice.phase] at hlt h0 ⊢
  exact (Int.fract_eq_self.mpr ⟨h0, hlt⟩).symm

/-- **carry-bit Lemma 6 (node form).** At the critical frequency `3x = δ − a·2^N`, every node
phase with `t + 3 ≤ N` is the lattice phase at `(L, m) = (t + 3, j + 2)`. -/
theorem beta_eq_phase_crit {x δ a : ℤ} {N : ℕ} (hx : 3 * x = δ - a * 2 ^ N) (t j : ℕ)
    (hN : t + 3 ≤ N) :
    beta x t j = CarryPhaseLattice.phase δ (t + 3) (j + 2) := by
  rw [beta_eq_phase, phase_shift (j + 1)]
  rw [hx]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨a * 2 ^ (N - (t + 3)), ?_⟩
  have : (2 : ℤ) ^ N = 2 ^ (t + 3) * 2 ^ (N - (t + 3)) := by
    rw [← pow_add, Nat.add_sub_cancel' hN]
  rw [this]; ring

/-- Least residue of `−δ·2^{-L}` modulo `3^m` (`Int.gcdB` is an inverse of `2^L` mod `3^m`). -/
def tadic (δ : ℤ) (L m : ℕ) : ℤ := (-δ * Int.gcdB ((3 : ℤ) ^ m) ((2 : ℤ) ^ L)) % (3 : ℤ) ^ m

lemma tadic_nonneg (δ : ℤ) (L m : ℕ) : 0 ≤ tadic δ L m := Int.emod_nonneg _ (by positivity)

lemma tadic_lt (δ : ℤ) (L m : ℕ) : tadic δ L m < 3 ^ m := Int.emod_lt_of_pos _ (by positivity)

/-- `tadic ≡ −δ·2^{-L} (mod 3^m)`: `3^m ∣ δ + 2^L·tadic`. -/
theorem dvd_tadic (δ : ℤ) (L m : ℕ) : (3 : ℤ) ^ m ∣ δ + 2 ^ L * tadic δ L m := by
  have hg : Int.gcd ((3 : ℤ) ^ m) ((2 : ℤ) ^ L) = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (CarryPhaseLattice.isCoprime_pow m L)
  have hb := Int.gcd_eq_gcd_ab ((3 : ℤ) ^ m) ((2 : ℤ) ^ L)
  rw [hg] at hb
  push_cast at hb
  have hr : tadic δ L m ≡ -δ * Int.gcdB ((3 : ℤ) ^ m) ((2 : ℤ) ^ L) [ZMOD (3 : ℤ) ^ m] :=
    Int.mod_modEq _ _
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hr)
  -- hk : -δ gcdB - tadic = 3^m k
  refine ⟨δ * Int.gcdA ((3 : ℤ) ^ m) ((2 : ℤ) ^ L) - 2 ^ L * k, ?_⟩
  linear_combination (-(2 : ℤ) ^ L) * hk + δ * hb

/-- **carry-bit Lemma 6 (3-adic form).**
`phase δ L m = {tadic/3^m + δ/(3^m 2^L)}`, `tadic/3^m = {−δ2^{−L}}₃ ∈ [0, 1)`. -/
theorem phase_eq_tadic (δ : ℤ) (L m : ℕ) :
    CarryPhaseLattice.phase δ L m =
      Int.fract ((tadic δ L m : ℚ) / 3 ^ m + (δ : ℚ) / (3 ^ m * 2 ^ L)) := by
  obtain ⟨A, hA⟩ := dvd_tadic δ L m
  exact CarryPhaseLattice.phase_eq_split (A := A) (by rw [← hA])

/-- Lemma 6 on the `ξ*` tree, fully explicit. -/
theorem beta_eq_tadic_crit {x δ a : ℤ} {N : ℕ} (hx : 3 * x = δ - a * 2 ^ N) (t j : ℕ)
    (hN : t + 3 ≤ N) :
    beta x t j = Int.fract ((tadic δ (t + 3) (j + 2) : ℚ) / 3 ^ (j + 2) +
      (δ : ℚ) / (3 ^ (j + 2) * 2 ^ (t + 3))) := by
  rw [beta_eq_phase_crit hx t j hN, phase_eq_tadic]

/-- **Theorem D with `good` read off the landed phase lattice.** Let `n = t₀ + 2I`, and let
`x` be the critical frequency, `3x = δ − a·2^N` with `n + 1 ≤ N`. Node `(i, j)` (`i < I`) has
lattice coordinates `L = t₀ + 2(I − i) + 1`, `m = j + 2`. If good nodes have non-`k`-bad lattice
phase and every path meets `≥ g₀` good nodes, `|g_n(x)| ≤ ((1 + cos(π/3^k))/2)^{g₀}`. -/
theorem theoremD_phase {x δ a : ℤ} {N : ℕ} (hx : 3 * x = δ - a * 2 ^ N)
    (t₀ I k g₀ : ℕ) (hN : t₀ + 2 * I + 1 ≤ N) (hk : 1 ≤ k) (good : ℕ → ℕ → Bool)
    (hgood : ∀ i j, i < I → good i j = true →
      ¬ Bad k (CarryPhaseLattice.phase δ (t₀ + 2 * (I - i) + 1) (j + 2)))
    (hpath : g₀ ≤ minGood good I 0 0) :
    ‖TwoAdicSyracDecay.g (t₀ + 2 * I) (x : ZMod (2 ^ (t₀ + 2 * I + 1)))‖ ≤
      ((1 + Real.cos (Real.pi / 3 ^ k)) / 2) ^ g₀ := by
  refine theoremD_g x t₀ I k g₀ hk good ?_ hpath
  intro i j hi hg
  have hL : t₀ + 2 * (I - (i + 1)) + 3 = t₀ + 2 * (I - i) + 1 := by omega
  rw [beta_eq_phase_crit hx _ j (by omega), hL]
  exact hgood i j hi hg

/-- `theoremD_phase` with goodness in the explicit 3-adic form of Lemma 6. -/
theorem theoremD_tadic {x δ a : ℤ} {N : ℕ} (hx : 3 * x = δ - a * 2 ^ N)
    (t₀ I k g₀ : ℕ) (hN : t₀ + 2 * I + 1 ≤ N) (hk : 1 ≤ k) (good : ℕ → ℕ → Bool)
    (hgood : ∀ i j, i < I → good i j = true →
      ¬ Bad k ((tadic δ (t₀ + 2 * (I - i) + 1) (j + 2) : ℚ) / 3 ^ (j + 2) +
        (δ : ℚ) / (3 ^ (j + 2) * 2 ^ (t₀ + 2 * (I - i) + 1))))
    (hpath : g₀ ≤ minGood good I 0 0) :
    ‖TwoAdicSyracDecay.g (t₀ + 2 * I) (x : ZMod (2 ^ (t₀ + 2 * I + 1)))‖ ≤
      ((1 + Real.cos (Real.pi / 3 ^ k)) / 2) ^ g₀ := by
  refine theoremD_phase hx t₀ I k g₀ hN hk good ?_ hpath
  intro i j hi hg
  rw [phase_eq_tadic, bad_fract_iff]
  exact hgood i j hi hg

end

end CollatzConjecture.CarryPhaseLink

#print axioms CollatzConjecture.CarryPhaseLink.beta_eq_phase
#print axioms CollatzConjecture.CarryPhaseLink.beta_eq_phase_crit
#print axioms CollatzConjecture.CarryPhaseLink.phase_eq_tadic
#print axioms CollatzConjecture.CarryPhaseLink.beta_eq_tadic_crit
#print axioms CollatzConjecture.CarryPhaseLink.theoremD_phase
#print axioms CollatzConjecture.CarryPhaseLink.theoremD_tadic
