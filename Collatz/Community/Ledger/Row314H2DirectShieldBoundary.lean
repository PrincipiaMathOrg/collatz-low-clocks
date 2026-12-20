import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

/-!
Direct Shield boundary arithmetic core, formalizing the pure construction in
findings note n-ef39935e15 (kelvinleung) for part lean-9018b2c3796c.

Plain significance: at every boundary height `m`, some h=2 chart parameter `v`
has odd cofactor `q` with `resetInput v + 1 = 2^(10+11m) * q` (encoded here by
`chartNumerator v = 2048 * (2^(10+11m) * q)`, since canonically
`chartNumerator v = 2048 * (resetInput v + 1)`), and the right-arm boundary
value `y` with `y + 17 = 3^(9+7m) * q` lies on the direct ray-4 form
`5086988434 + 4831838208 * u`, with `y % 576 = 82`.

Explicit remaining links (not proved here): identifying `chartNumerator` /
`y` with the canonical `Row314H2ResetEndpoint` chart and boundary iterate,
Shield membership via `Row314CarrySixShield.direct` /
`Row314RepriceLower.DirectImages.ray4`, and the sharp price comparison
`old y < old (buyer v)` for `m < 152`.  The consumer theorem below takes
exactly those as hypotheses.  No callback is discharged.
-/

namespace Row314H2DirectShieldBoundary

/-- Canonical chart numerator: `2048 * (resetInput v + 1)` in the h=2 chart. -/
def chartNumerator (v : ℕ) : ℕ := 241335238965 + 3 ^ 25 * v

/-- Odd-slope affine hitting modulo a power of two. -/
theorem affine_hit (a b k t : ℕ) (hb : Odd b) :
    ∃ v, a + b * v ≡ t [MOD 2 ^ k] := by
  haveI : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hcop : Nat.Coprime b (2 ^ k) := by
    have h2 : Nat.Coprime 2 b :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        obtain ⟨w, hw⟩ := hb; omega)
    exact h2.symm.pow_right k
  let unit := ZMod.unitOfCoprime b hcop
  let x : ZMod (2 ^ k) := (unit⁻¹ : (ZMod (2 ^ k))ˣ) * ((t : ZMod (2 ^ k)) - a)
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id]
  have hunit : ((unit : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) = b := ZMod.coe_unitOfCoprime b hcop
  have hmul : (b : ZMod (2 ^ k)) * x = (t : ZMod (2 ^ k)) - a := by
    unfold x
    rw [← hunit]
    simp
  linear_combination hmul

/-- Chart parameters with prescribed cofactor residue class, arbitrarily large. -/
theorem chart_cofactor_class (n k r j : ℕ) (rSmall : r < 2 ^ k) :
    ∃ v q : ℕ,
      chartNumerator v = 2 ^ (n + 11) * q ∧ q ≡ r [MOD 2 ^ k] ∧ j ≤ q := by
  let P : ℕ := 2 ^ (n + 11)
  let M : ℕ := 2 ^ ((n + 11) + k)
  let L : ℕ := 2 ^ k
  let a : ℕ := 241335238965
  let b : ℕ := 3 ^ 25
  have factor : M = P * L := by unfold M P L; rw [pow_add]
  obtain ⟨v₀, vHit⟩ := affine_hit a b ((n + 11) + k) (P * r) (by decide)
  let T := a + b * v₀
  let v := v₀ + M * j
  let q := r + L * (T / M + b * j)
  have baseRemainder : T % M = P * r := by
    have below : P * r < M := factor ▸ Nat.mul_lt_mul_of_pos_left rSmall (pow_pos (by decide : (0:ℕ) < 2) _)
    exact (show T % M = (P * r) % M from vHit).trans (Nat.mod_eq_of_lt below)
  have decompose : P * r + M * (T / M) = T := by
    simpa only [baseRemainder] using Nat.mod_add_div T M
  have chartEq : chartNumerator v = P * q := calc
    chartNumerator v = T + b * M * j := by unfold chartNumerator v T a b; ring
    _ = (P * r + M * (T / M)) + b * M * j := by rw [decompose]
    _ = P * r + M * (T / M + b * j) := by ring
    _ = P * r + (P * L) * (T / M + b * j) :=
      congrArg (fun modulus => P * r + modulus * (T / M + b * j)) factor
    _ = P * q := by unfold q; ring
  have qEq : q ≡ r [MOD L] := by
    unfold q Nat.ModEq
    rw [Nat.add_comm, Nat.mul_add_mod]
  have large : j ≤ q := calc
    j = (1 : ℕ) * (1 * j) := by simp
    _ ≤ L * (b * j) :=
      Nat.mul_le_mul (show 1 ≤ L from Nat.succ_le_of_lt (pow_pos (by decide : (0:ℕ) < 2) _))
        (Nat.mul_le_mul_right _ (by decide))
    _ ≤ L * (T / M + b * j) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ q := Nat.le_add_left _ _
  exact ⟨v, q, chartEq, qEq, large⟩

private theorem odd_cofactor_of_ray4 {p q : ℕ} (pOdd : Odd p)
    (valueEq : p * q ≡ 5086988434 + 17 [MOD 2 ^ 29]) : Odd q := by
  have small := valueEq.of_dvd (show (2 : ℕ) ∣ (2 ^ 29 : ℕ) by decide)
  rw [Nat.odd_iff] at pOdd ⊢
  simpa only [Nat.ModEq, Nat.mul_mod p q 2, pOdd, one_mul,
    show (5086988434 + 17) % 2 = 1 by decide, Nat.mod_mod] using small

private theorem ray4_from_cofactor {p q y : ℕ} (divNine : 9 ∣ p)
    (lowRay : 5086988434 ≤ y) (shadow : y + 17 = p * q)
    (valueEq : p * q ≡ 5086988434 + 17 [MOD 2 ^ 29]) :
    ∃ u, y = 5086988434 + 4831838208 * u := by
  have congrL : y ≡ 5086988434 [MOD 2 ^ 29] := by
    apply Nat.ModEq.add_right_cancel' 17
    rw [shadow]
    exact valueEq
  have congrNine : y ≡ 5086988434 [MOD 9] := by
    have py : (y + 17) % 9 = 0 := by
      rw [shadow]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divNine _)
    apply Nat.ModEq.add_right_cancel' 17
    exact py.trans (show 0 = (5086988434 + 17) % 9 by decide)
  have congr : y ≡ 5086988434 [MOD 4831838208] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime (2 ^ 29) 9 by decide)).mp
      ⟨congrL, congrNine⟩
  have diff : 4831838208 ∣ y - 5086988434 := (Nat.modEq_iff_dvd' lowRay).mp congr.symm
  obtain ⟨u, uEq⟩ := diff
  exact ⟨u, by rw [← uEq, Nat.add_sub_of_le lowRay]⟩

/-- Every boundary height admits a chart member whose boundary value lies on
the direct ray-4 form, with odd cofactor. -/
theorem boundary_on_ray4 (m : ℕ) :
    ∃ v q u y : ℕ,
      chartNumerator v = 2048 * (2 ^ (10 + 11 * m) * q) ∧ Odd q ∧
      y + 17 = 3 ^ (9 + 7 * m) * q ∧
      y = 5086988434 + 4831838208 * u ∧ y % 576 = 82 := by
  let n := 10 + 11 * m
  let p : ℕ := 3 ^ (9 + 7 * m)
  let c : ℕ := 5086988434
  have pOdd : Odd p := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨r, rSmall, rHit⟩ :
      ∃ r, r < 2 ^ 29 ∧ p * r ≡ c + 17 [MOD 2 ^ 29] := by
    obtain ⟨r, hr⟩ := affine_hit 0 p 29 (c + 17) pOdd
    exact ⟨r % 2 ^ 29, Nat.mod_lt _ (pow_pos (by decide : (0:ℕ) < 2) _),
      ((Nat.mod_modEq r (2 ^ 29)).mul_left p).trans (by simpa only [zero_add] using hr)⟩
  obtain ⟨v, q, chart, qEq, large⟩ := chart_cofactor_class n 29 r (c + 17) rSmall
  have valueEq : p * q ≡ c + 17 [MOD 2 ^ 29] :=
    ((Nat.ModEq.refl p).mul qEq).trans rHit
  let y := p * q - 17
  have ge : c + 17 ≤ p * q :=
    large.trans (Nat.le_mul_of_pos_left q (show 0 < p from pow_pos (by decide : (0:ℕ) < 3) _))
  have shadow : y + 17 = p * q := by unfold y; omega
  have lowRay : c ≤ y := by unfold y; omega
  have divNine : 9 ∣ p := by
    simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using
      Nat.pow_dvd_pow 3 (show 2 ≤ 9 + 7 * m by omega)
  obtain ⟨u, image⟩ := ray4_from_cofactor divNine lowRay shadow valueEq
  have phase : y % 576 = 82 := by
    rw [image, Nat.add_comm, show (4831838208 : ℕ) = 576 * 8388608 by decide,
      Nat.mul_assoc, Nat.mul_add_mod]
  refine ⟨v, q, u, y, ?_, odd_cofactor_of_ray4 pOdd valueEq, shadow, image, phase⟩
  have powEq : (2 : ℕ) ^ (n + 11) = 2048 * 2 ^ (10 + 11 * m) := by
    unfold n; rw [pow_add]; ring
  rw [powEq] at chart
  rw [chart]; ring

/-- Literal height-zero example from n-ef39935e15. -/
theorem boundary_ray4_literal_example :
    chartNumerator 350121137767865 =
      2048 * (2 ^ 10 * 141455484369247248705) ∧
    Odd 141455484369247248705 ∧
    (5086988434 + 4831838208 * 576233760110183) + 17 =
      3 ^ 9 * 141455484369247248705 := by
  exact ⟨by decide +kernel, ⟨70727742184623624352, by decide +kernel⟩,
    by decide +kernel⟩

/-- Consumer interface: canonical Shield membership on ray 4 and the sharp
price comparison for `m < 152` are explicit hypotheses. -/
theorem affordable_of_interfaces {Shield : ℕ → Prop} {old buyer : ℕ → ℕ}
    (hShield : ∀ u, Shield (5086988434 + 4831838208 * u))
    (hprice : ∀ m v q y : ℕ, m < 152 →
      chartNumerator v = 2048 * (2 ^ (10 + 11 * m) * q) → Odd q →
      y + 17 = 3 ^ (9 + 7 * m) * q → y % 576 = 82 → Shield y →
      old y < old (buyer v))
    {m : ℕ} (early : m < 152) :
    ∃ v q y : ℕ,
      chartNumerator v = 2048 * (2 ^ (10 + 11 * m) * q) ∧ Odd q ∧
      y + 17 = 3 ^ (9 + 7 * m) * q ∧ y % 576 = 82 ∧
      Shield y ∧ old y < old (buyer v) := by
  obtain ⟨v, q, u, y, chart, odd, shadow, image, phase⟩ := boundary_on_ray4 m
  have hit : Shield y := image ▸ hShield u
  exact ⟨v, q, y, chart, odd, shadow, phase, hit,
    hprice m v q y early chart odd shadow phase hit⟩

#print axioms boundary_on_ray4
#print axioms boundary_ray4_literal_example
#print axioms affordable_of_interfaces

end Row314H2DirectShieldBoundary
