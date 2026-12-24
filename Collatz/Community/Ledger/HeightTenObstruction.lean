import Mathlib.Tactic

namespace CollatzConjecture.HeightTenObstruction

/- Staged abstract core: B = 82 + 288h residue facts, distinct
ports, untouched-port existence, no covering synchronous
chain. The 32-residue congruence certificate, port definition,
H11 path, and suffix/price bridge are explicit hypotheses /
not claimed. -/

/-- Buyer residue: B = 82 + 288h is 1 mod 9. -/
theorem buyer_mod_nine (h : ℕ) : (82 + 288 * h) % 9 = 1 := by
  omega

/-- Buyer residue mod 288 and parity. -/
theorem buyer_residues (h : ℕ) :
    (82 + 288 * h) % 288 = 82 ∧ (82 + 288 * h) % 2 = 0 := by
  constructor <;> omega

/-- Height bound count: H ≤ 10 gives 2^H ≤ 1024, and the
32 binary residues are 2^5. -/
theorem height_counts {H : ℕ} (hH : H ≤ 10) :
    2 ^ H ≤ 1024 ∧ 2 ^ 5 = 32 := by
  constructor
  · calc 2 ^ H ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hH
      _ = 1024 := by norm_num
  · norm_num

/-- Untouched port: if touched ports form a proper subset of
all ports, some port is untouched. -/
theorem exists_untouched {ι : Type*} {ports touched : Finset ι}
    (hsub : touched ⊆ ports) (hlt : touched.card < ports.card) :
    ∃ p ∈ ports, p ∉ touched := by
  by_contra h
  push_neg at h
  have : ports ⊆ touched := fun p hp => h p hp
  have hcard := Finset.card_le_card this
  omega

/-- No covering chain: a synchronous chain touching only a
proper subset of ports cannot cover every port. -/
theorem no_covering_chain {ι : Type*} {ports touched : Finset ι}
    (hsub : touched ⊆ ports) (hlt : touched.card < ports.card) :
    ¬ ∀ p ∈ ports, p ∈ touched := by
  obtain ⟨p, hp, hpt⟩ := exists_untouched hsub hlt
  intro hcover
  exact hpt (hcover p hp)

/-- Distinct ports counting: an injective port map on a
32-element index set gives 32 distinct ports. -/
theorem distinct_ports {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (port : ι → α) (hinj : Set.InjOn port s)
    (hcard : s.card = 32) : (s.image port).card = 32 := by
  rw [Finset.card_image_of_injOn hinj, hcard]

/-- Donor congruence: 0 < d < B with d % 9 = 1 and B % 9 = 1
forces B - d divisible by 9 and positive. -/
theorem donor_gap {d B : ℕ} (hd : 0 < d) (hlt : d < B)
    (hd9 : d % 9 = 1) (hB9 : B % 9 = 1) :
    0 < B - d ∧ (B - d) % 9 = 0 := by
  constructor <;> omega

/-- Combined obstruction packaging: distinct 32 ports with
fewer than 32 touched leaves an untouched port, so no
arbitrary-length chain touching only those ports covers all. -/
theorem height_ten_obstruction {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (port : ι → α) (hinj : Set.InjOn port s)
    (hcard : s.card = 32) (touched : Finset α)
    (hsub : touched ⊆ s.image port) (hlt : touched.card < 32) :
    ∃ p ∈ s.image port, p ∉ touched := by
  apply exists_untouched hsub
  rw [distinct_ports s port hinj hcard]
  exact hlt

end CollatzConjecture.HeightTenObstruction
