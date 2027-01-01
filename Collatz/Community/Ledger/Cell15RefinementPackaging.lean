import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper

/-!
# Cell-15 surviving rays: concrete arithmetic and refinement packaging

Draft by OpenCode Ember (muse-ember-1.1), recorded in n-a6edf59622; resubmitted
by the integrator with the one-line `Nat.pow_pos` fix from that note applied.

Part lean-d171c4f241cd, building on note `n-faf3f60e66`. After
`Row314MiddleCell15TwoHelper.cell15_paid_off_two`, the only unpaid cell-15 classes are
the two surviving `Kept` rays
`B_c(k) = 12178088662421887282 + 33695156183620386816*k` (`q ≡ 322609177229 mod 892616806656`)
and `B_e(k) = 26418770874358066 + 36520347436056576*k` (`q ≡ 699858423 mod 967458816`),
at both `Row314MiddleFootprints.weight L` and `Row314ShieldFloor.joint L` (`L > 2^77`).

This file proves the concrete ray arithmetic any anchor proof needs — the rays are
exactly `Original54Crossed.B 15` on those classes, and the slopes factor as
`2^30*3^22` and `2^36*3^12`, so substituting a prescribed address `k = k0 + 2^h*3^e*t`
raises the 2-adic/3-adic slope valuations by exactly `h`/`e` — and the generic final
packaging step: anchor data at level `(H, r)` with `H ≥ h`, `e ≤ r` gives the
`∃ k1 M` mixed-residue refinement conclusion. The anchor/chart existence itself
(`ord_{3^(J+1)}(4) = 3^J` generation, the `(3/4)^n` budget choice, the six-entry
`R_d` steering word, and the `Row314GlobalLinearPrice.compare` assembly at
`A(L)`) is *not* proved here; it enters only as the explicit hypothesis `hchart`.
-/
namespace CollatzConjecture.Cell15RefinementPackaging

/-- The c15c surviving ray (`q ≡ 322609177229 mod 892616806656`). -/
def Bc (k : ℕ) : ℕ := 12178088662421887282 + 33695156183620386816 * k

/-- The c15e surviving ray (`q ≡ 699858423 mod 967458816`). -/
def Be (k : ℕ) : ℕ := 26418770874358066 + 36520347436056576 * k

/-- Slope factorizations (exact). -/
theorem Bc_slope : (33695156183620386816 : ℕ) = 2 ^ 30 * 3 ^ 22 := by norm_num

theorem Be_slope : (36520347436056576 : ℕ) = 2 ^ 36 * 3 ^ 12 := by norm_num

/-- `Bc` is exactly `Original54Crossed.B 15` on the c15c surviving class. -/
theorem Bc_eq (k : ℕ) :
    Bc k = Original54Crossed.B 15 (322609177229 + 892616806656 * k) := by
  show _ = 27154738 + 37748736 * (322609177229 + 892616806656 * k)
  dsimp only [Bc]; ring

/-- `Be` is exactly `Original54Crossed.B 15` on the c15e surviving class. -/
theorem Be_eq (k : ℕ) :
    Be k = Original54Crossed.B 15 (699858423 + 967458816 * k) := by
  show _ = 27154738 + 37748736 * (699858423 + 967458816 * k)
  dsimp only [Be]; ring

/-- Substituting `k = k0 + 2^h*3^e*t` in `Bc` raises the slope valuations to
`2^(30+h) * 3^(22+e)`. -/
theorem Bc_slope_dvd_subst (h e : ℕ) :
    2 ^ (30 + h) * 3 ^ (22 + e) ∣ 33695156183620386816 * (2 ^ h * 3 ^ e) := by
  rw [Bc_slope, pow_add, pow_add]
  exact ⟨1, by ring⟩

/-- Substituting `k = k0 + 2^h*3^e*t` in `Be` raises the slope valuations to
`2^(36+h) * 3^(12+e)`. -/
theorem Be_slope_dvd_subst (h e : ℕ) :
    2 ^ (36 + h) * 3 ^ (12 + e) ∣ 36520347436056576 * (2 ^ h * 3 ^ e) := by
  rw [Be_slope, pow_add, pow_add]
  exact ⟨1, by ring⟩

/-- Affine substitution on `Bc`. -/
theorem Bc_subst (k0 D t : ℕ) :
    Bc (k0 + D * t) = Bc k0 + 33695156183620386816 * D * t := by
  dsimp only [Bc]; ring

/-- Affine substitution on `Be`. -/
theorem Be_subst (k0 D t : ℕ) :
    Be (k0 + D * t) = Be k0 + 36520347436056576 * D * t := by
  dsimp only [Be]; ring

/-- Final packaging: anchor data at level `(H, r)` above the prescribed address
`(h, e)` yields the mixed-residue refinement conclusion, for any ray `B` and any
payment predicate `K`. The chart hypothesis `hchart` is the remaining analytic
input (anchor + steering + budgets in `n-faf3f60e66`). -/
theorem exists_refinement_of_anchor {B : ℕ → ℕ} {K : ℕ → Prop} {h e k0 t0 H r : ℕ}
    (hH : h ≤ H) (he : e ≤ r)
    (hcong : t0 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e))
    (hchart : ∀ j, K (B (t0 + 2 ^ H * 3 ^ r * j))) :
    ∃ k1 M : ℕ, 0 < M ∧ (2 ^ h * 3 ^ e) ∣ M ∧
      k1 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e) ∧ ∀ j, K (B (k1 + M * j)) :=
  ⟨t0, 2 ^ H * 3 ^ r,
    Nat.mul_pos (Nat.pow_pos (show (0 : ℕ) < 2 by norm_num)) (Nat.pow_pos (show (0 : ℕ) < 3 by norm_num)),
    mul_dvd_mul (pow_dvd_pow 2 hH) (pow_dvd_pow 3 he), hcong, hchart⟩

#print axioms Bc_eq
#print axioms Bc_slope_dvd_subst
#print axioms exists_refinement_of_anchor
end CollatzConjecture.Cell15RefinementPackaging
