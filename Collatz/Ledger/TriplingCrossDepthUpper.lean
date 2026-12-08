import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture

private theorem crossDepthUpper_factor (g L v : ℕ) (hL : L ≤ g) :
    2 ^ g * v = 2 ^ L * (2 ^ (g - L) * v) := by
  calc
    _ = (2 : ℕ) ^ (L + (g - L)) * v := congrArg (fun n => 2 ^ n * v) (by omega)
    _ = _ := by rw [pow_add, Nat.mul_assoc]

private theorem crossDepthUpper_shorten {g L v r i : ℕ} (hg : L ≤ g)
    (hr : (2 ^ g * v) % 81 = r) (hi : Nat.ModEq 81 (i * 2 ^ L) 1) (h8 : (i * r) % 81 = 8) :
    (2 ^ (g - L) * v) % 81 = 8 := by
  let w := (2 : ℕ) ^ (g - L) * v
  have hx : Nat.ModEq 81 (2 ^ g * v) r := by
    change (2 ^ g * v) % 81 = r % 81
    rw [← hr, Nat.mod_mod]
  have hm1 : (i * 2 ^ L * w) % 81 = (1 * w) % 81 := hi.mul_right w
  have hm2 : (i * (2 ^ g * v)) % 81 = (i * r) % 81 := hx.mul_left i
  change w % 81 = 8
  calc
    _ = (1 * w) % 81 := by rw [one_mul]
    _ = (i * 2 ^ L * w) % 81 := hm1.symm
    _ = (i * (2 ^ g * v)) % 81 := by rw [mul_assoc, crossDepthUpper_factor g L v hg]
    _ = (i * r) % 81 := hm2
    _ = 8 := h8

/-- The four admissible displacement residues select the drop in one full
period of the units modulo eighty-one. -/
theorem triplingCrossDepthUpper_chooseDrop {b d D u g v : ℕ} (hg : 161 ≤ g)
    (hD : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hb9 : b % 9 = 1)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    ∃ L : ℕ, 108 ≤ L ∧ L ≤ 161 ∧ Even L ∧ (2 ^ (g - L) * v) % 81 = 8 := by
  have hcases : (D = 2 ∧ d = 0) ∨ (D = 3 ∧ d = 0) ∨ (D = 3 ∧ d = 1) ∨ 4 ≤ D := by omega
  have hmod (r : ℕ) (hr : r < 81) (hh : (3 ^ D * u) % 81 = (r + 1) % 81) :
      (2 ^ g * v) % 81 = r := by
    rw [hshape, Nat.add_mod] at hh
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hfour
  · simp only [pow_zero, one_mul] at hb
    have h := Nat.mod_add_div u 9
    have hr := hmod 8 (by decide) (by rw [show (3 : ℕ)^2 = 9 by decide]; omega)
    exact ⟨108, by decide, by decide, by decide,
      crossDepthUpper_shorten (L := 108) (i := 1) (by omega) hr (by decide) (by decide)⟩
  · simp only [pow_zero, one_mul] at hb
    have h := Nat.mod_add_div u 3
    have hr := hmod 26 (by decide) (by rw [show (3 : ℕ)^3 = 27 by decide]; omega)
    exact ⟨114, by decide, by decide, by decide,
      crossDepthUpper_shorten (L := 114) (i := 19) (by omega) hr (by decide) (by decide)⟩
  · rw [pow_one] at hb
    have h := Nat.mod_add_div u 3
    have hr := hmod 53 (by decide) (by rw [show (3 : ℕ)^3 = 27 by decide]; omega)
    exact ⟨150, by decide, by decide, by decide,
      crossDepthUpper_shorten (L := 150) (i := 46) (by omega) hr (by decide) (by decide)⟩
  · have hz : (81 : ℕ) ∣ 3 ^ D * u :=
      (Nat.pow_dvd_pow 3 hfour).trans (dvd_mul_right _ _)
    have hr := hmod 80 (by decide) (Nat.mod_eq_zero_of_dvd hz)
    exact ⟨132, by decide, by decide, by decide,
      crossDepthUpper_shorten (L := 132) (i := 73) (by omega) hr (by decide) (by decide)⟩

private theorem crossDepthUpper_shortBase {w : ℕ} (h81 : w % 81 = 8) (h4 : w % 4 = 0) :
    let c := (1 + w) / 9
    0 < c ∧ c % 9 = 1 ∧ Odd c ∧ c % 4 = 1 ∧ 9 * c = 1 + w := by
  let c := (1 + w) / 9
  have hsum := Nat.mod_add_div w 81
  rw [h81] at hsum
  have hc : 9 * c = 1 + w := by dsimp only [c]; omega
  have hc4 : c % 4 = 1 := by omega
  exact ⟨by omega, by omega, Nat.odd_iff.mpr (by omega), hc4, hc⟩

private theorem crossDepthUpper_cap {b c w L : ℕ} (hL : 108 ≤ L) (hc : c ≤ 2 * w)
    (hhigh : 2 ^ L * w < 2 ^ 84 * b) : 1048576 * c < b := by
  have hscale : (2 : ℕ) ^ 84 * (1048576 * c) ≤ 2 ^ L * w := calc
    _ ≤ 2 ^ 84 * (1048576 * (2 * w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ = 2 ^ 84 * ((1048576 * 2) * w) := congrArg ((2 : ℕ) ^ 84 * ·) (Nat.mul_assoc _ _ _).symm
    _ = (2 ^ 84 * (1048576 * 2)) * w := (Nat.mul_assoc _ _ _).symm
    _ = 2 ^ 105 * w := congrArg (· * w) (by decide)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.lt_of_mul_lt_mul_left (hscale.trans_lt hhigh)

structure TriplingCrossDepthUpperHelper (W : ℕ → ℕ) (b g v L c : ℕ) : Prop where
  drop_min : 108 ≤ L
  drop_max : L ≤ 161
  even_drop : Even L
  depth_ge : 559 ≤ g - L
  residue : (2 ^ (g - L) * v) % 81 = 8
  base : c = (1 + 2 ^ (g - L) * v) / 9
  positive : 0 < c
  admissible : c % 9 = 1
  odd : Odd c
  phase_one : c % 4 = 1
  upper : 9 * c = 1 + 2 ^ (g - L) * v
  smaller : W c < W b

/-- In every shallow upper profile with at least 720 halvings, an admissible
depth-zero helper shares the upper odd cofactor and has strictly lower weight. -/
theorem triplingCrossDepthUpper_helper {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b d D u g v : ℕ} (hd : d ≤ 39) (hD : D = d + 2 ∨ D = d + 3)
    (hb : b = 2 ^ d * u) (hb9 : b % 9 = 1) (hg : 720 ≤ g) (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) :
    ∃ L c : ℕ, TriplingCrossDepthUpperHelper W b g v L c := by
  have hDhi : D ≤ 42 := by omega
  obtain ⟨L, hLlo, hLhi, hLeven, hres⟩ :=
    triplingCrossDepthUpper_chooseDrop (by omega) hD hb hb9 hshape
  let w := (2 : ℕ) ^ (g - L) * v
  let c := (1 + w) / 9
  have hdepth : 559 ≤ g - L := by omega
  have hfour : (4 : ℕ) ∣ w := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ g - L)).trans (dvd_mul_right _ _)
  obtain ⟨hcpos, hc9, hcodd, hc4, hc⟩ := crossDepthUpper_shortBase (w := w) hres
    (Nat.mod_eq_zero_of_dvd hfour)
  change 9 * c = 1 + w at hc
  have hwpos : 0 < w := by dsimp only [w]; have := hv.pos; positivity
  have hcsize : c ≤ 2 * w := by omega
  have hu_le : u ≤ b := calc
    u = 1 * u := by simp
    _ ≤ 2 ^ d * u := Nat.mul_le_mul_right u (show 0 < (2 : ℕ) ^ d by positivity)
    _ = b := hb.symm
  have hDpow : (3 : ℕ) ^ D ≤ 2 ^ 84 :=
    (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hDhi).trans (by decide)
  have hhigh : 2 ^ L * w < 2 ^ 84 * b := calc
    _ = 2 ^ g * v := (crossDepthUpper_factor g L v (by omega)).symm
    _ < 3 ^ D * u := by rw [hshape]; omega
    _ ≤ 3 ^ D * b := Nat.mul_le_mul_left _ hu_le
    _ ≤ _ := Nat.mul_le_mul_right b hDpow
  have hsmall : W c < W b := (hw.2.1 c).trans_lt
    ((crossDepthUpper_cap hLlo hcsize hhigh).trans_le ((extendedTriplingWeight_ge b).trans (hw.1 b)))
  exact ⟨L, c, ⟨hLlo, hLhi, hLeven, hdepth, hres, rfl, hcpos, hc9, hcodd, hc4, hc, hsmall⟩⟩

/-- The target and shortened upper trajectories both have the label of the same odd cofactor. -/
theorem triplingCrossDepthUpper_upperLabels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {b d D u g v L c : ℕ} (hD : D = d + 2 ∨ D = d + 3)
    (hb : b = 2 ^ d * u) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hc : TriplingCrossDepthUpperHelper W b g v L c) :
    (P (9 * b - 1) ↔ P v) ∧ (P (9 * c - 1) ↔ P v) := by
  have hu : 0 < u := Nat.zero_lt_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hshape
    omega)
  have hdepth := hc.depth_ge
  constructor
  · rw [hb]
    exact triplingUpperHalving_upperLabel hp hu (by omega) hD hshape
  · have hlabel : P (9 * (2 ^ 0 * c) - 1) ↔ P v :=
      triplingUpperHalving_upperLabel hp (h := 0) (d := 2) (g := g - L) hc.positive
        (by omega) (Or.inl rfl) hc.upper
    simpa only [pow_zero, one_mul] using hlabel

#print axioms triplingCrossDepthUpper_chooseDrop
#print axioms triplingCrossDepthUpper_helper
#print axioms triplingCrossDepthUpper_upperLabels

end CollatzConjecture
