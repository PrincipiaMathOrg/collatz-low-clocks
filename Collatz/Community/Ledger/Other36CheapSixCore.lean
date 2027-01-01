import Mathlib

/-!
# Other36 off-ray: CheapSix split core, slice 2

Part `lean-613c470554b2`, staged remainder after
`Other36PriceMassCore` landed (note `n-dead7908c0`).

The CheapSix split at interface level: a six-ray cheap set
inside the 36 off-rays leaves exactly 30 off-cheap rays;
total mass splits as cheap mass plus off-cheap mass;
certification of all 36 rays is equivalent to certification
on the cheap six and on the off-cheap thirty separately; an
uncertified ray in either side blocks the whole table.

Explicit remaining, not proved here: the concrete
chart/price table, which six rays are CheapSix and their
Shield intersections, transported premises, and certified
mass per ray, toward `Ray40AllTOffRay` / `RemainingOffRay`
Source certificates and hence `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace Other36CheapSixCore

abbrev Ray := Fin 36

/-- Six cheap rays leave thirty off-cheap rays. -/
theorem off_cheap_card30 {cheap : Finset Ray}
    (hcheap : cheap.card = 6) :
    (Finset.univ \ cheap).card = 30 := by
  rw [Finset.card_sdiff]
  simp [hcheap]

/-- Total mass splits across the CheapSix partition. -/
theorem mass_split (mass : Ray → ℚ) (cheap : Finset Ray) :
    (∑ r : Ray, mass r)
      = (∑ r ∈ cheap, mass r)
        + ∑ r ∈ Finset.univ \ cheap, mass r := by
  rw [← Finset.sum_sdiff (Finset.subset_univ cheap), add_comm]

/-- Certification of all rays splits across the partition. -/
theorem cert_all_iff {P : Ray → Prop} (cheap : Finset Ray) :
    (∀ r : Ray, P r)
      ↔ (∀ r ∈ cheap, P r)
        ∧ ∀ r ∈ Finset.univ \ cheap, P r := by
  constructor
  · intro h
    exact ⟨fun r _ => h r, fun r _ => h r⟩
  · intro h r
    by_cases hr : r ∈ cheap
    · exact h.1 r hr
    · exact h.2 r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩)

/-- An uncertified off-cheap ray blocks the whole table. -/
theorem uncertified_off_cheap_blocks {P : Ray → Prop}
    {cheap : Finset Ray} {r₀ : Ray}
    (hr₀ : r₀ ∈ Finset.univ \ cheap) (hfail : ¬ P r₀) :
    ¬ ∀ r : Ray, P r :=
  fun h => hfail (h r₀)

/-- Uniform lower bounds on each side aggregate with the
6 + 30 split. -/
theorem mass_lower_split {mass : Ray → ℚ} {cheap : Finset Ray}
    {a b : ℚ} (hcheap : cheap.card = 6)
    (ha : ∀ r ∈ cheap, a ≤ mass r)
    (hb : ∀ r ∈ Finset.univ \ cheap, b ≤ mass r) :
    6 * a + 30 * b ≤ ∑ r : Ray, mass r := by
  rw [mass_split mass cheap]
  have h1 : (∑ _r ∈ cheap, a) ≤ ∑ r ∈ cheap, mass r :=
    Finset.sum_le_sum ha
  have h2 : (∑ _r ∈ Finset.univ \ cheap, b)
      ≤ ∑ r ∈ Finset.univ \ cheap, mass r :=
    Finset.sum_le_sum hb
  rw [Finset.sum_const, hcheap] at h1
  rw [Finset.sum_const, off_cheap_card30 hcheap] at h2
  simp only [nsmul_eq_mul] at h1 h2
  push_cast at h1 h2
  linarith

end Other36CheapSixCore
