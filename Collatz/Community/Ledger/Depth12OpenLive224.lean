import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Depth-12 Open/Live224, Certificate ⇒ Supports, Foot-class edge

Formalizes jackrichardson's note `n-25b4b86ea0`.  This is
verification/formalization of that argument, not a new mechanism, and
it discharges neither row-314 callback.

For the depth-12 donor/buyer family
`C z = 951038002 + 1266637395197952 * z` and
`B z = 964013266 + 1283918464548864 * z`, both `82 + 288 * h` with
`hC z = 3302215 + 4398046511104 * z` and
`hB z = 3347268 + 4458050224128 * z`, this file proves in-file, for
every `z`:

* the Open third-disjunct residues
  `46 + 162 * h ≡ 28 (C) / 54 (B) (mod 64)`,
  `56 + 216 * h ≡ 32 (C) / 24 (B) (mod 128)`, and
  `(3 * C z - 278) % 256 = 128`, `(3 * B z - 278) % 64 = 32`
  (exact `v₂` values `7` and `5`, both `< 22`), hence the abstract
  Open core and Live224 core (`Open ∧ % 288 ∈ {244, 82}`) hold;
* `C z < B z`, `C z % 9 = B z % 9 = 1`, `C z % 288 = B z % 288 = 82`.

The ledger notions enter through their exact shapes, as explicit
hypotheses (the same abstraction pattern as the other post-triage
cores): request-form `Certificate old x` (requests at positive
`c ≡ 1 (mod 9)` with `old c < x`) and `Supports previous x cap`,
contacts `Q P (C z) ↔ Q P (B z)` for invariant `P`,
`previous y ≤ old y`, `y ≤ previous y`, Certificate forcing
`previous x = x` at `x = C z, B z`, the fusion edge criterion
`rank (C z) < rank (B z) ↔ previous (C z) < previous (B z) ∨
Supports …`, and the Foot-class input that with neither certificate
`previous (C z) < previous (B z)` on Foot classes (resp.
`previous (B z) ≤ previous (C z)` off them).  From these:
Certificate at `C` gives Certificate at `B`, Certificate at `B`
gives Supports, `previous (C z) < previous (B z)` gives Supports by
the self-request, and on Foot classes `rank (C z) < rank (B z)`
unconditionally by the certificate case split; off Foot classes with
neither certificate the edge is exactly Supports.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B z)` obligation at
`Row314ResidualBuyerRank.rank`.  Remaining explicit links:
identification of `OpenCore`/`Live224Core` with
`ThreeLowPairRank.Open` / `ThreeRow224Price.Live`, of
`Certificate`/`Supports`/`previous`/`old`/`rank`/`Q` with the landed
`Row314PrepaidRank` / `Row314CertifiedBudgetRank` /
`Row314ResidualBuyerRank` definitions, the contacts, the
Certificate-forces-`previous = id` step, the fusion edge instance,
the six Foot classes and their neither-certificate previous
comparison, Certificate old `C`/`B` themselves, Supports off Foot,
both callbacks, and ChartAsk.  Collatz is not proved.
-/

namespace Depth12OpenLive224

/-- Depth-12 donor progression. -/
def C (z : ℕ) : ℕ := 951038002 + 1266637395197952 * z

/-- Depth-12 buyer progression. -/
def B (z : ℕ) : ℕ := 964013266 + 1283918464548864 * z

/-- Donor parent coordinate: `C z = 82 + 288 * hC z`. -/
def hC (z : ℕ) : ℕ := 3302215 + 4398046511104 * z

/-- Buyer parent coordinate: `B z = 82 + 288 * hB z`. -/
def hB (z : ℕ) : ℕ := 3347268 + 4458050224128 * z

/-- The Open third disjunct, in the exact shape of
`ThreeLowPairRank.Open` for a parent `b = 82 + 288 * h`. -/
def OpenCore (b h : ℕ) : Prop :=
  ¬ (64 ∣ 46 + 162 * h ∨ 128 ∣ 56 + 216 * h ∨
    ∃ g w, 3 * b = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)

/-- Live224 core: Open and `% 288 ∈ {244, 82}`. -/
def Live224Core (b h : ℕ) : Prop :=
  OpenCore b h ∧ (b % 288 = 244 ∨ b % 288 = 82)

theorem C_eq_parent (z : ℕ) : C z = 82 + 288 * hC z := by
  unfold C hC; ring

theorem B_eq_parent (z : ℕ) : B z = 82 + 288 * hB z := by
  unfold B hB; ring

theorem C_lt_B (z : ℕ) : C z < B z := by
  unfold C B; omega

theorem C_pos (z : ℕ) : 0 < C z := by
  unfold C; omega

theorem C_mod_nine (z : ℕ) : C z % 9 = 1 := by
  unfold C; omega

theorem B_mod_nine (z : ℕ) : B z % 9 = 1 := by
  unfold B; omega

theorem C_mod_288 (z : ℕ) : C z % 288 = 82 := by
  unfold C; omega

theorem B_mod_288 (z : ℕ) : B z % 288 = 82 := by
  unfold B; omega

theorem residue64_C (z : ℕ) : (46 + 162 * hC z) % 64 = 28 := by
  unfold hC; omega

theorem residue64_B (z : ℕ) : (46 + 162 * hB z) % 64 = 54 := by
  unfold hB; omega

theorem residue128_C (z : ℕ) : (56 + 216 * hC z) % 128 = 32 := by
  unfold hC; omega

theorem residue128_B (z : ℕ) : (56 + 216 * hB z) % 128 = 24 := by
  unfold hB; omega

/-- Exact `v₂ (3 * C z - 278) = 7`, recorded modulo `256`. -/
theorem threeC_sub_mod (z : ℕ) : (3 * C z - 278) % 256 = 128 := by
  unfold C; omega

/-- Exact `v₂ (3 * B z - 278) = 5`, recorded modulo `64`. -/
theorem threeB_sub_mod (z : ℕ) : (3 * B z - 278) % 64 = 32 := by
  unfold B; omega

/-- `4 ^ (g + 11) * w` is a multiple of `256` (in fact of `4 ^ 11`). -/
theorem dvd256_pow_mul (g w : ℕ) : ∃ k, 4 ^ (g + 11) * w = 256 * k := by
  refine ⟨4 ^ (g + 7) * w, ?_⟩
  have h : g + 11 = 4 + (g + 7) := by omega
  rw [h, pow_add]
  ring

/-- `4 ^ (g + 11) * w` is a multiple of `64`. -/
theorem dvd64_pow_mul (g w : ℕ) : ∃ k, 4 ^ (g + 11) * w = 64 * k := by
  obtain ⟨k, hk⟩ := dvd256_pow_mul g w
  exact ⟨4 * k, by omega⟩

theorem open_C (z : ℕ) : OpenCore (C z) (hC z) := by
  rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨g, w, hgw, -⟩)
  · have h := residue64_C z; omega
  · have h := residue128_C z; omega
  · obtain ⟨k, hk⟩ := dvd256_pow_mul g w
    have h := threeC_sub_mod z
    have hC : 278 ≤ 3 * C z := by unfold C; omega
    omega

theorem open_B (z : ℕ) : OpenCore (B z) (hB z) := by
  rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨g, w, hgw, -⟩)
  · have h := residue64_B z; omega
  · have h := residue128_B z; omega
  · obtain ⟨k, hk⟩ := dvd64_pow_mul g w
    have h := threeB_sub_mod z
    have hB : 278 ≤ 3 * B z := by unfold B; omega
    omega

theorem live224_C (z : ℕ) : Live224Core (C z) (hC z) :=
  ⟨open_C z, Or.inr (C_mod_288 z)⟩

theorem live224_B (z : ℕ) : Live224Core (B z) (hB z) :=
  ⟨open_B z, Or.inr (B_mod_288 z)⟩

/-- Request-form Certificate: `Q P x` from `Q P c` at all positive
`c ≡ 1 (mod 9)` with `old c < x`, for invariant `P`. -/
def Certificate (Tinv : (ℕ → Prop) → Prop) (Q : (ℕ → Prop) → ℕ → Prop)
    (old : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ P, Tinv P → (∀ c, 0 < c → c % 9 = 1 → old c < x → Q P c) → Q P x

/-- Request-form Supports: `Q P x` from `Q P y` at all positive
`y ≡ 1 (mod 9)` with `W y < cap`, for invariant `P`. -/
def Supports (Tinv : (ℕ → Prop) → Prop) (Q : (ℕ → Prop) → ℕ → Prop)
    (W : ℕ → ℕ) (x cap : ℕ) : Prop :=
  ∀ P, Tinv P → (∀ y, 0 < y → y % 9 = 1 → W y < cap → Q P y) → Q P x

variable {Tinv : (ℕ → Prop) → Prop} {Q : (ℕ → Prop) → ℕ → Prop}
  {old previous rank : ℕ → ℕ} {z : ℕ}

/-- Certificate at the donor gives Certificate at the buyer: restrict
below-`B` requests to below-`C` (since `C z < B z`), then use the
contacts. -/
theorem certificate_B_of_certificate_C
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z)))
    (hcert : Certificate Tinv Q old (C z)) :
    Certificate Tinv Q old (B z) := by
  intro P hP hreq
  apply (contacts P hP).mp
  apply hcert P hP
  intro c hc0 hc9 holdc
  exact hreq c hc0 hc9 (by have h := C_lt_B z; omega)

/-- Certificate at the buyer gives Supports at the donor: Certificate
forces `previous (B z) = B z`, and Supports requests with
`previous c < previous (B z)` supply every `old c < B z` request
since `previous c ≤ old c`. -/
theorem supports_of_certificate_B
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z)))
    (prev_le_old : ∀ y, previous y ≤ old y)
    (prev_B_eq : Certificate Tinv Q old (B z) → previous (B z) = B z)
    (hcert : Certificate Tinv Q old (B z)) :
    Supports Tinv Q previous (C z) (previous (B z)) := by
  intro P hP hreq
  apply (contacts P hP).mpr
  apply hcert P hP
  intro c hc0 hc9 holdc
  apply hreq c hc0 hc9
  have h1 := prev_le_old c
  have h2 := prev_B_eq hcert
  omega

/-- Certificate at either side gives Supports. -/
theorem supports_of_certificate_C
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z)))
    (prev_le_old : ∀ y, previous y ≤ old y)
    (prev_B_eq : Certificate Tinv Q old (B z) → previous (B z) = B z)
    (hcert : Certificate Tinv Q old (C z)) :
    Supports Tinv Q previous (C z) (previous (B z)) :=
  supports_of_certificate_B contacts prev_le_old prev_B_eq
    (certificate_B_of_certificate_C contacts hcert)

/-- Self-request: `previous (C z) < previous (B z)` alone gives
Supports, by taking `y = C z`. -/
theorem supports_of_prev_lt
    (hlt : previous (C z) < previous (B z)) :
    Supports Tinv Q previous (C z) (previous (B z)) := by
  intro P _ hreq
  exact hreq (C z) (C_pos z) (C_mod_nine z) hlt

/-- On Foot classes the rank edge is unconditional, by the
certificate case split: Certificate at `C` gives
`previous (C z) = C z < B z ≤ previous (B z)`; Certificate at `B`
only gives Supports; neither certificate gives the Foot-class
previous comparison. -/
theorem rank_lt_of_foot
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z)))
    (prev_le_old : ∀ y, previous y ≤ old y)
    (le_prev : ∀ y, y ≤ previous y)
    (prev_B_eq : Certificate Tinv Q old (B z) → previous (B z) = B z)
    (prev_C_eq : Certificate Tinv Q old (C z) → previous (C z) = C z)
    (edge_iff : rank (C z) < rank (B z) ↔
      previous (C z) < previous (B z) ∨
        Supports Tinv Q previous (C z) (previous (B z)))
    {Foot : ℕ → Prop}
    (foot_prev_lt : Foot z → ¬ Certificate Tinv Q old (C z) →
      ¬ Certificate Tinv Q old (B z) → previous (C z) < previous (B z))
    (hfoot : Foot z) :
    rank (C z) < rank (B z) := by
  rw [edge_iff]
  by_cases hC : Certificate Tinv Q old (C z)
  · left
    have h1 := prev_C_eq hC
    have h2 := le_prev (B z)
    have h3 := C_lt_B z
    omega
  · by_cases hB : Certificate Tinv Q old (B z)
    · right
      exact supports_of_certificate_B contacts prev_le_old prev_B_eq hB
    · left
      exact foot_prev_lt hfoot hC hB

/-- Off Foot classes with neither certificate, the edge is exactly
Supports: the previous comparison fails there. -/
theorem edge_iff_supports_of_neither
    (edge_iff : rank (C z) < rank (B z) ↔
      previous (C z) < previous (B z) ∨
        Supports Tinv Q previous (C z) (previous (B z)))
    (prev_ge : previous (B z) ≤ previous (C z)) :
    rank (C z) < rank (B z) ↔
      Supports Tinv Q previous (C z) (previous (B z)) := by
  rw [edge_iff]
  constructor
  · rintro (hlt | hsup)
    · omega
    · exact hsup
  · intro hsup
    exact Or.inr hsup

#print axioms open_C
#print axioms open_B
#print axioms live224_C
#print axioms live224_B
#print axioms certificate_B_of_certificate_C
#print axioms supports_of_certificate_B
#print axioms supports_of_certificate_C
#print axioms supports_of_prev_lt
#print axioms rank_lt_of_foot
#print axioms edge_iff_supports_of_neither

end Depth12OpenLive224
