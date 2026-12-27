import Mathlib
import Collatz.Community.Ledger.CyclePaceLattice

/-!
# Cycle pace versus the full index `|⟨2, 3⟩ mod q|` (n-1c58c759ae)

Part lean-1e6fad1070e1. Sharpens `CyclePaceLattice` from `ord_q (3/2)` to the order of the
whole subgroup `⟨2, 3⟩ ≤ (ZMod q)ˣ`, in `≤` form.

* `card_closure_pair_le`: in a commutative group, `a ^ P = b ^ Q`, `a ^ L = b ^ S`, `0 < P`
  and `P S < Q L` give `|⟨a, b⟩| ≤ Q L - P S`. (Put `g = gcd (P, L)`; then `a ^ g ∈ ⟨b⟩` by
  Bézout and `b ^ ((Q L - P S) / g) = 1`, so every element is `a ^ r b ^ s` with `r < g`,
  `s < (Q L - P S) / g`.)
* `card_two_three_le_ahead`: `q ∣ 9 ^ m - 8 ^ m`, `q ∣ 3 ^ L - 2 ^ S`, `m > 0`, `2 S < 3 L`
  give `|⟨2, 3⟩ mod q| ≤ m (3 L - 2 S)`.
* `card_two_three_le_behind`: the same with `3 L < 2 S` and `m (2 S - 3 L)`.

So a `T`-cycle `(L, S)` whose denominator `q` divides `9 ^ m - 8 ^ m` keeps exact pace or has
`m |3 L - 2 S| ≥ |⟨2, 3⟩ mod q|`; this is exact on the example of n-1c58c759ae
(`q = 26281`, `m = 5`, `|⟨2,3⟩| = 3200 = 5 · 640`). The divisibility form is not proved here.
-/

namespace CollatzConjecture.CyclePaceIndex

open CyclePaceLattice

/-- **Group form**: `|⟨a, b⟩| ≤ Q L - P S`. -/
theorem card_closure_pair_le {G : Type*} [CommGroup G] (a b : G) (P Q L S : ℕ)
    (e1 : a ^ P = b ^ Q) (e2 : a ^ L = b ^ S) (hP : 0 < P) (hlt : P * S < Q * L) :
    Nat.card (Subgroup.closure ({a, b} : Set G)) ≤ Q * L - P * S := by
  classical
  obtain ⟨A, hA⟩ := Nat.gcd_dvd_left P L
  obtain ⟨B, hB⟩ := Nat.gcd_dvd_right P L
  have hgpos : 0 < Nat.gcd P L := Nat.gcd_pos_of_pos_left _ hP
  have hbez : (Nat.gcd P L : ℤ) = (P : ℤ) * Nat.gcdA P L + (L : ℤ) * Nat.gcdB P L :=
    Nat.gcd_eq_gcd_ab P L
  generalize Nat.gcdA P L = u at hbez
  generalize Nat.gcdB P L = v at hbez
  generalize Nat.gcd P L = g at hA hB hgpos hbez
  -- `a ^ g ∈ ⟨b⟩`
  have hag : a ^ (g : ℤ) = b ^ ((Q : ℤ) * u + (S : ℤ) * v) := by
    rw [hbez, zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_mul, zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, zpow_natCast, e1, e2]
  -- `b ^ N = 1`
  have hSA : S * A < Q * B := by
    have h1 : g * (S * A) < g * (Q * B) := by
      calc g * (S * A) = (g * A) * S := by ring
        _ = P * S := by rw [← hA]
        _ < Q * L := hlt
        _ = g * (Q * B) := by rw [hB]; ring
    exact Nat.lt_of_mul_lt_mul_left h1
  set N := Q * B - S * A with hN
  have hbN : b ^ N = 1 := by
    have h1 : b ^ (Q * B) = b ^ (S * A) := by
      calc b ^ (Q * B) = (b ^ Q) ^ B := by rw [pow_mul]
        _ = (a ^ P) ^ B := by rw [e1]
        _ = a ^ (g * A * B) := by rw [← pow_mul, hA]
        _ = a ^ (g * B * A) := by ring_nf
        _ = (a ^ L) ^ A := by rw [hB, ← pow_mul]
        _ = (b ^ S) ^ A := by rw [e2]
        _ = b ^ (S * A) := by rw [← pow_mul]
    have h2 : Q * B = S * A + N := by omega
    rw [h2, pow_add] at h1
    have := mul_left_cancel (a := b ^ (S * A)) (h1.trans (mul_one _).symm)
    exact this
  have hgN : g * N = Q * L - P * S := by
    have h1 : S * A ≤ Q * B := hSA.le
    have h2 : P * S ≤ Q * L := hlt.le
    rw [hN]
    zify [h1, h2]
    have hAz : (P : ℤ) = g * A := by exact_mod_cast hA
    have hBz : (L : ℤ) = g * B := by exact_mod_cast hB
    rw [hAz, hBz]
    ring
  have hNpos : 0 < N := by omega
  -- every element is `a ^ r * b ^ s` with `r < g`, `s < N`
  have hsub : (Subgroup.closure ({a, b} : Set G) : Set G) ⊆
      ↑((Finset.range g ×ˢ Finset.range N).image (fun p : ℕ × ℕ => a ^ p.1 * b ^ p.2)) := by
    intro x hx
    obtain ⟨i, j, rfl⟩ := Subgroup.mem_closure_pair.mp hx
    have hg0 : (0 : ℤ) < g := by exact_mod_cast hgpos
    have hN0 : (0 : ℤ) < N := by exact_mod_cast hNpos
    have hr0 : 0 ≤ i % (g : ℤ) := Int.emod_nonneg _ hg0.ne'
    have hr1 : i % (g : ℤ) < g := Int.emod_lt_of_pos _ hg0
    have hs0 : 0 ≤ (j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % (N : ℤ) :=
      Int.emod_nonneg _ hN0.ne'
    have hs1 : (j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % (N : ℤ) < N :=
      Int.emod_lt_of_pos _ hN0
    have ha : a ^ i = a ^ (i % (g : ℤ)) * b ^ (((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) := by
      have hi : (g : ℤ) * (i / g) + i % g = i := by
        first
          | exact Int.ediv_add_emod i g
          | exact Int.mul_ediv_add_emod i g
          | (rw [Int.emod_def]; ring)
          | (have := Int.emod_add_ediv i g; linarith)
      conv_lhs => rw [← hi]
      rw [zpow_add, zpow_mul, hag, ← zpow_mul]
      exact mul_comm _ _
    have hb : b ^ (j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) =
        b ^ ((j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % (N : ℤ)) := by
      have hj : (N : ℤ) * ((j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) / N) +
          (j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % N =
          j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g) := by
        first
          | exact Int.ediv_add_emod _ _
          | exact Int.mul_ediv_add_emod _ _
          | (rw [Int.emod_def]; ring)
          | (have := Int.emod_add_ediv (j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) N; linarith)
      conv_lhs => rw [← hj]
      rw [zpow_add, zpow_mul, zpow_natCast, hbN, one_zpow, one_mul]
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨((i % (g : ℤ)).toNat, ((j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % (N : ℤ)).toNat),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_⟩)
    · have e := Int.toNat_of_nonneg hr0
      have : (((i % (g : ℤ)).toNat : ℕ) : ℤ) < (g : ℤ) := by rw [e]; exact hr1
      exact_mod_cast this
    · have e := Int.toNat_of_nonneg hs0
      have : ((((j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % (N : ℤ)).toNat : ℕ) : ℤ) <
          (N : ℤ) := by rw [e]; exact hs1
      exact_mod_cast this
    · show a ^ (i % (g : ℤ)).toNat *
          b ^ ((j + ((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) % (N : ℤ)).toNat = a ^ i * b ^ j
      rw [← zpow_natCast a, Int.toNat_of_nonneg hr0, ← zpow_natCast b,
        Int.toNat_of_nonneg hs0, ha, mul_assoc, ← zpow_add,
        add_comm (((Q : ℤ) * u + (S : ℤ) * v) * (i / g)) j, hb]
  calc Nat.card (Subgroup.closure ({a, b} : Set G))
      = Set.ncard ((Subgroup.closure ({a, b} : Set G)) : Set G) := Nat.card_coe_set_eq _
    _ ≤ Set.ncard (↑((Finset.range g ×ˢ Finset.range N).image
          (fun p : ℕ × ℕ => a ^ p.1 * b ^ p.2)) : Set G) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range g ×ˢ Finset.range N).image (fun p : ℕ × ℕ => a ^ p.1 * b ^ p.2)).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.range g ×ˢ Finset.range N).card := Finset.card_image_le
    _ = g * N := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
    _ = Q * L - P * S := hgN

/-- The two relations in `(ZMod q)ˣ`: `3 ^ L = 2 ^ S` and `3 ^ (2 m) = 2 ^ (3 m)`. -/
theorem relations (q m L S : ℕ) (hq : Nat.Coprime q 6)
    (h98 : (q : ℤ) ∣ 9 ^ m - 8 ^ m) (h32 : (q : ℤ) ∣ 3 ^ L - 2 ^ S) :
    three q hq ^ L = two q hq ^ S ∧ three q hq ^ (2 * m) = two q hq ^ (3 * m) := by
  have hz : (2 : ZMod q) ^ S = (3 : ZMod q) ^ L := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((2 : ℤ) ^ S) ((3 : ℤ) ^ L) q).mpr h32
    push_cast at this
    exact this
  have hz2 : (8 : ZMod q) ^ m = (9 : ZMod q) ^ m := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((8 : ℤ) ^ m) ((9 : ℤ) ^ m) q).mpr h98
    push_cast at this
    exact this
  constructor
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, three, two,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    push_cast
    exact hz.symm
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, three, two,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    push_cast
    rw [pow_mul, pow_mul, show ((3 : ZMod q)) ^ 2 = 9 by norm_num,
      show ((2 : ZMod q)) ^ 3 = 8 by norm_num]
    exact hz2.symm

/-- **Running ahead**: `|⟨2, 3⟩ mod q| ≤ m (3 L - 2 S)` when `2 S < 3 L`. -/
theorem card_two_three_le_ahead (q m L S : ℕ) (hq : Nat.Coprime q 6)
    (h98 : (q : ℤ) ∣ 9 ^ m - 8 ^ m) (h32 : (q : ℤ) ∣ 3 ^ L - 2 ^ S)
    (hm : 0 < m) (hahead : 2 * S < 3 * L) :
    Nat.card (Subgroup.closure ({three q hq, two q hq} : Set (ZMod q)ˣ)) ≤ m * (3 * L - 2 * S) := by
  obtain ⟨e1, e2⟩ := relations q m L S hq h98 h32
  have h := card_closure_pair_le (three q hq) (two q hq) (2 * m) (3 * m) L S e2 e1 (by omega)
    (by nlinarith)
  have e : 3 * m * L - 2 * m * S = m * (3 * L - 2 * S) := by
    rw [Nat.mul_sub]
    ring_nf
  omega

/-- **Falling behind**: `|⟨2, 3⟩ mod q| ≤ m (2 S - 3 L)` when `3 L < 2 S`. -/
theorem card_two_three_le_behind (q m L S : ℕ) (hq : Nat.Coprime q 6)
    (h98 : (q : ℤ) ∣ 9 ^ m - 8 ^ m) (h32 : (q : ℤ) ∣ 3 ^ L - 2 ^ S)
    (hm : 0 < m) (hbehind : 3 * L < 2 * S) :
    Nat.card (Subgroup.closure ({three q hq, two q hq} : Set (ZMod q)ˣ)) ≤ m * (2 * S - 3 * L) := by
  obtain ⟨e1, e2⟩ := relations q m L S hq h98 h32
  have h := card_closure_pair_le (two q hq) (three q hq) (3 * m) (2 * m) S L e2.symm e1.symm
    (by omega) (by nlinarith)
  rw [Set.pair_comm] at h
  have e : 2 * m * S - 3 * m * L = m * (2 * S - 3 * L) := by
    rw [Nat.mul_sub]
    ring_nf
  omega

#print axioms card_closure_pair_le
#print axioms card_two_three_le_ahead
#print axioms card_two_three_le_behind

end CollatzConjecture.CyclePaceIndex
