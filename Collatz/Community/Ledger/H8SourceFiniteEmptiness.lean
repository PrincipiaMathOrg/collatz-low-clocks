/-!
# h = 8z guard / OwnOne / finite Source emptiness

Standalone formalization of findings note n-ff19d2f306 (part
lean-f3ad4a85bafe).  For every `z`, the parent at `h = 8z` is
`B z = 82 + 2304 * z`.  This module certifies only the finite
arithmetic fields: guard residues, OwnOne residues, incompatibility
with the seven listed charts, emptiness of the quarter / nested /
special progressions, and pool-domination bounds from explicit
enumeration-minimum hypotheses.

Catalogue predicates (Source, Callback, Stalled, Covered, ...) are
not imported.  They enter only through the explicit packaging
theorems at the end.  No Paid or Source claim is made, and neither
row-314 callback is discharged.
-/

namespace CollatzConjecture.H8SourceFiniteEmptiness

/-- Parent value at `h = 8z`: `82 + 288 * (8z)`. -/
def B (z : Nat) : Nat := 82 + 2304 * z

theorem B_mod_2304 (z : Nat) : B z % 2304 = 82 := by
  unfold B
  omega

theorem B_mod_576 (z : Nat) : B z % 576 = 82 := by
  unfold B
  omega

theorem B_mod_256 (z : Nat) : B z % 256 = 82 := by
  unfold B
  omega

/-- First guard residue: `46 + 162 * (8z) = 46 + 1296z`. -/
theorem guard_first_mod (z : Nat) :
    (46 + 1296 * z) % 64 = 46 ∨ (46 + 1296 * z) % 64 = 62 ∨
    (46 + 1296 * z) % 64 = 14 ∨ (46 + 1296 * z) % 64 = 30 := by
  omega

theorem guard_first_not_dvd (z : Nat) : ¬ 64 ∣ 46 + 1296 * z := by
  intro h
  obtain ⟨k, hk⟩ := h
  omega

/-- Second guard residue: `56 + 216 * (8z) = 56 + 1728z`. -/
theorem guard_second_mod (z : Nat) :
    (56 + 1728 * z) % 128 = 56 ∨ (56 + 1728 * z) % 128 = 120 := by
  omega

theorem guard_second_not_dvd (z : Nat) : ¬ 128 ∣ 56 + 1728 * z := by
  intro h
  obtain ⟨k, hk⟩ := h
  omega

/-- Third guard quantity, over the integers (negative at `z = 0`). -/
theorem three_B_sub_278 (z : Nat) :
    3 * (B z : Int) - 278 = 32 * (216 * (z : Int) - 1) := by
  unfold B
  omega

theorem cofactor_odd (z : Nat) : ¬ (2 : Int) ∣ 216 * (z : Int) - 1 := by
  intro h
  obtain ⟨k, hk⟩ := h
  omega

/-- Hence `3 * B z - 278` is divisible by 32 but not by 64:
its 2-adic valuation is exactly 5 (including `z = 0`, value `-32`). -/
theorem three_B_sub_278_dvd_32 (z : Nat) :
    (32 : Int) ∣ 3 * (B z : Int) - 278 := by
  rw [three_B_sub_278]
  exact ⟨216 * (z : Int) - 1, by omega⟩

theorem three_B_sub_278_not_dvd_64 (z : Nat) :
    ¬ (64 : Int) ∣ 3 * (B z : Int) - 278 := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hB : B z = 82 + 2304 * z := rfl
  omega

/-- The third guard clause is impossible for every `g, w`, with no
side condition needed: modulo 64 the left side is 54, the right
side is `278 % 64 = 22` plus a multiple of 64. -/
theorem third_clause_impossible (z g w : Nat) :
    3 * B z ≠ 278 + 4 ^ (g + 11) * w := by
  have h64 : 64 ∣ 4 ^ (g + 11) * w := by
    have hfactor : ∃ k, 4 ^ (g + 11) = 64 * k := by
      induction g with
      | zero => exact ⟨65536, by decide⟩
      | succ g ih =>
          obtain ⟨k, hk⟩ := ih
          exact ⟨4 * k, by
            rw [show g + 1 + 11 = (g + 11) + 1 by omega,
              Nat.pow_succ, hk]
            omega⟩
    obtain ⟨k, hk⟩ := hfactor
    rw [hk, Nat.mul_assoc]
    exact ⟨k * w, rfl⟩
  obtain ⟨k, hk⟩ := h64
  intro h
  have hB : B z = 82 + 2304 * z := rfl
  omega

/-- OwnOne arithmetic, second residue.  Equality would require
`2304z ≡ 65088 (mod 147456)`, impossible since `65088 % 2304 = 576`
while `2304z % 2304 = 0`. -/
theorem ownOne_second (z : Nat) : B z % 147456 ≠ 65170 := by
  unfold B
  omega

/-- Generic chart incompatibility: if `d ∣ m`, `B z % d = 82`, and
`r % d ≠ 82`, then `B z % m ≠ r`. -/
theorem chart_incompatible {z m r d : Nat} (hd : d ∣ m)
    (hB : B z % d = 82) (hr : r % d ≠ 82) : B z % m ≠ r := by
  intro h
  have hmod : B z % d = r % d := by
    rw [← Nat.mod_mod_of_dvd (B z) hd, h]
  rw [hB] at hmod
  exact hr hmod.symm

/-- The seven charts listed in n-ff19d2f306.  Six have
`2304 ∣ m` and `r % 2304 ∈ {658, 1234, 1810}`; the third has
`256 ∣ m` and `r % 256 = 146`.  None meets `B z`. -/
theorem charts_incompatible (z : Nat) :
    B z % 10871635968 ≠ 9992785042 ∧
    B z % 21233664 ≠ 15705298 ∧
    B z % 262144 ≠ 133266 ∧
    B z % 2038431744 ≠ 1744190866 ∧
    B z % 5435817984 ≠ 3100783762 ∧
    B z % 18345885696 ≠ 280260370 ∧
    B z % 8153726976 ≠ 2117954962 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chart_incompatible (by decide) (B_mod_2304 z) (by decide)
  · exact chart_incompatible (by decide) (B_mod_2304 z) (by decide)
  · exact chart_incompatible (by decide) (B_mod_256 z) (by decide)
  · exact chart_incompatible (by decide) (B_mod_2304 z) (by decide)
  · exact chart_incompatible (by decide) (B_mod_2304 z) (by decide)
  · exact chart_incompatible (by decide) (B_mod_2304 z) (by decide)
  · exact chart_incompatible (by decide) (B_mod_2304 z) (by decide)

/-- Generic progression emptiness modulo 2304: a progression whose
slope is `0 mod 2304` and whose constant is not `82 mod 2304`
never contains `B z`. -/
theorem progression_empty {z c s : Nat} (hs : s % 2304 = 0)
    (hc : c % 2304 ≠ 82) : ¬ ∃ t, B z = c + s * t := by
  rintro ⟨t, ht⟩
  have hmod : B z % 2304 = (c + s * t) % 2304 := by rw [ht]
  rw [B_mod_2304, Nat.add_mod, Nat.mul_mod, hs] at hmod
  simp at hmod
  exact hc hmod.symm

/-- Quarter progression `8297248978 + 10871635968 * s`
(constant `1234 mod 2304`, slope `0 mod 2304`) is empty on `B z`,
regardless of its residue-set side conditions. -/
theorem quarter_empty (z : Nat) :
    ¬ ∃ s, B z = 8297248978 + 10871635968 * s :=
  progression_empty (by decide) (by decide)

/-- First nested caller progression (constant `1234 mod 2304`). -/
theorem nested_first_empty (z : Nat) :
    ¬ ∃ t, B z = 460135862761352914 + 547187354725515264 * t :=
  progression_empty (by decide) (by decide)

/-- Second nested caller progression (constant `658 mod 2304`). -/
theorem nested_second_empty (z : Nat) :
    ¬ ∃ t, B z = 194437884514605082346386 +
      306354878664883681886208 * t :=
  progression_empty (by decide) (by decide)

/-- Special (FloorTerminal caller) progression
(constant `658 mod 2304`, slope `0 mod 2304`). -/
theorem special_empty (z : Nat) :
    ¬ ∃ t, B z = 233209033914773116306 +
      236384937241422594048 * t :=
  progression_empty (by decide) (by decide)

/-! ## Pool domination

The 789-helper enumeration itself is not reproved here.  Its minima
enter as explicit hypotheses, exactly as the part goal specifies. -/

/-- Enumeration minima from n-ff19d2f306, as explicit hypotheses. -/
structure PoolMinima where
  minIntercept : Nat
  minSlope : Nat
  intercept_ge : 188168254550408242 ≤ minIntercept
  slope_ge : 1297036692682702848 ≤ minSlope

/-- Every helper at or above the minimum intercept fails the
intercept domination bound against the un-thinned buyer. -/
theorem pool_intercept_fails (P : PoolMinima) {a : Nat}
    (ha : P.minIntercept ≤ a) : ¬ a < 2 ^ 30 * 82 := by
  have h := P.intercept_ge
  omega

/-- Every helper at or above the minimum slope fails the slope
domination bound against the un-thinned buyer. -/
theorem pool_slope_fails (P : PoolMinima) {s : Nat}
    (hs : P.minSlope ≤ s) : ¬ s ≤ 2 ^ 30 * 2304 := by
  have h := P.slope_ge
  omega

theorem pool_bounds_values :
    2 ^ 30 * 82 = 88046829568 ∧ 2 ^ 30 * 2304 = 2473901162496 := by
  decide

/-- Dyadic thinning threshold: a buyer slope `2304 * 2^m` reaching
the required `10820843684757504` forces `m ≥ 43`, since
`2304 * 2^42 = 10133099161583616` is still below it. -/
theorem thinning_ge_43 {m : Nat}
    (h : 10820843684757504 ≤ 2304 * 2 ^ m) : 43 ≤ m := by
  exact Nat.le_of_not_lt (fun hm => by
    have hm42 : m ≤ 42 := by omega
    have hpow : 2 ^ m ≤ 2 ^ 42 :=
      Nat.pow_le_pow_right (by decide) hm42
    have h42 : 2304 * 2 ^ 42 = 10133099161583616 := by decide
    omega)

/-! ## Catalogue packaging (explicit hypotheses only)

The catalogue predicates are parameters.  `finite_fields` records
what this module proves; the implications from catalogue definitions
to these finite fields, and the Source equivalence itself, are
hypotheses supplied by whoever instantiates the catalogue. -/

/-- The finite fields certified above, as a single conjunction. -/
def FiniteFields (z : Nat) : Prop :=
  (¬ 64 ∣ 46 + 1296 * z) ∧
  (¬ 128 ∣ 56 + 1728 * z) ∧
  (∀ g w, 3 * B z ≠ 278 + 4 ^ (g + 11) * w) ∧
  B z % 576 = 82 ∧
  B z % 147456 ≠ 65170 ∧
  B z % 10871635968 ≠ 9992785042 ∧
  B z % 21233664 ≠ 15705298 ∧
  B z % 262144 ≠ 133266 ∧
  B z % 2038431744 ≠ 1744190866 ∧
  B z % 5435817984 ≠ 3100783762 ∧
  B z % 18345885696 ≠ 280260370 ∧
  B z % 8153726976 ≠ 2117954962 ∧
  (¬ ∃ s, B z = 8297248978 + 10871635968 * s) ∧
  (¬ ∃ t, B z = 460135862761352914 + 547187354725515264 * t) ∧
  (¬ ∃ t, B z = 194437884514605082346386 +
    306354878664883681886208 * t) ∧
  (¬ ∃ t, B z = 233209033914773116306 +
    236384937241422594048 * t)

theorem finite_fields (z : Nat) : FiniteFields z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := charts_incompatible z
  exact ⟨guard_first_not_dvd z, guard_second_not_dvd z,
    third_clause_impossible z, B_mod_576 z, ownOne_second z,
    h1, h2, h3, h4, h5, h6, h7,
    quarter_empty z, nested_first_empty z,
    nested_second_empty z, special_empty z⟩

/-- Source reduces to its semantic core, given the catalogue
equivalence as an explicit hypothesis.  `Source` and `Semantic`
are parameters; this theorem proves no catalogue link itself. -/
theorem source_iff_semantic_of_catalogue {z : Nat}
    {Source Semantic : Nat → Prop}
    (catalogue : ∀ z, Source z ↔ Semantic z ∧ FiniteFields z) :
    Source z ↔ Semantic z :=
  ⟨fun h => ((catalogue z).mp h).1,
   fun h => (catalogue z).mpr ⟨h, finite_fields z⟩⟩

#print axioms guard_first_not_dvd
#print axioms third_clause_impossible
#print axioms charts_incompatible
#print axioms quarter_empty
#print axioms pool_intercept_fails
#print axioms thinning_ge_43
#print axioms finite_fields
#print axioms source_iff_semantic_of_catalogue

end CollatzConjecture.H8SourceFiniteEmptiness
