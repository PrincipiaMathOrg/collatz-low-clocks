import Collatz.Ledger.TriplingUpperHalvingDepthZero

namespace CollatzConjecture

open Function

private theorem secondaryUpperLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j x y : ℕ} (h : shortcutStep^[j] x = y) : P x ↔ P y := by
  subst y
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A positive seed encodes the signed lower reference `(3-2^a) / 3^(D+1)`. -/
structure TriplingSecondaryLowerProfile (D a : ℕ) where
  clock : ℕ
  excess : ℕ
  seed : ℕ
  offset : ℕ
  a_min : 3 ≤ a
  a_max : a ≤ 7
  at_two : D = 2 → a = 3
  clock_le : clock ≤ 84
  excess_le : 2 * excess ≤ clock
  seed_lt : seed < 2 ^ clock
  residue : 3 ^ (D + 1) * seed + (2 ^ a - 3) = 2 ^ clock * offset
  destination : shortcutStep^[clock] seed = 1 + 3 ^ excess * offset
  slope : shortcutSlope clock seed = 3 ^ (D + 1 + excess)

private theorem secondaryUpperLowerLift {D a u G X : ℕ}
    (profile : TriplingSecondaryLowerProfile D a)
    (hshape : 3 ^ (D + 1) * u + (2 ^ a - 3) = 2 ^ (profile.clock + G) * X) :
    shortcutStep^[profile.clock] u = 1 + 2 ^ G * (3 ^ profile.excess * X) := by
  let t := profile.clock
  let E := profile.excess
  let A := 2 ^ a - 3
  have hU : 3 ^ (D + 1) * u + A = 2 ^ t * (2 ^ G * X) := by
    rw [← mul_assoc, ← pow_add]
    exact hshape
  have hmod : Nat.ModEq (2 ^ t) (3 ^ (D + 1) * u + A) (3 ^ (D + 1) * profile.seed + A) := by
    change (3 ^ (D + 1) * u + A) % 2 ^ t = (3 ^ (D + 1) * profile.seed + A) % 2 ^ t
    rw [hU, show 3 ^ (D + 1) * profile.seed + A = 2 ^ t * profile.offset from profile.residue]
    exact (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)).trans
      (Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)).symm
  have hcop : Nat.Coprime (2 ^ t) (3 ^ (D + 1)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hres := (Nat.ModEq.add_right_cancel' A hmod).cancel_left_of_coprime hcop
  change u % 2 ^ t = profile.seed % 2 ^ t at hres
  rw [Nat.mod_eq_of_lt profile.seed_lt] at hres
  let m := u / 2 ^ t
  have hrep : u = profile.seed + 2 ^ t * m := by simpa [m, hres] using (Nat.mod_add_div u (2 ^ t)).symm
  have hmul : 2 ^ t * (profile.offset + 3 ^ (D + 1) * m) = 2 ^ t * (2 ^ G * X) := by
    calc
      _ = (3 ^ (D + 1) * profile.seed + A) + 3 ^ (D + 1) * (2 ^ t * m) := by
        rw [show 3 ^ (D + 1) * profile.seed + A = 2 ^ t * profile.offset from profile.residue]
        ring
      _ = 3 ^ (D + 1) * u + A := by rw [hrep]; ring
      _ = _ := hU
  have hm := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ t) hmul
  change shortcutStep^[t] u = 1 + 2 ^ G * (3 ^ E * X)
  rw [hrep, shortcutIterate_add_pow, profile.destination, profile.slope, pow_add]
  calc
    _ = 1 + 3 ^ E * (profile.offset + 3 ^ (D + 1) * m) := by ring
    _ = _ := by rw [hm]; ring

private theorem secondaryUpperShiftResidue {G L X r i : ℕ} (hg : L ≤ G)
    (hr : (2 ^ G * X) % 81 = r) (hi : Nat.ModEq 81 (i * 2 ^ L) 1) (h8 : (i * r) % 81 = 8) :
    (2 ^ (G - L) * X) % 81 = 8 := by
  let w := (2 : ℕ) ^ (G - L) * X
  have hg' : 2 ^ G * X = 2 ^ L * w := by
    dsimp [w]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hg]
  have hx : Nat.ModEq 81 (2 ^ G * X) r := by
    change (2 ^ G * X) % 81 = r % 81
    rw [← hr, Nat.mod_mod]
  have hm := hi.mul_right w
  change (i * 2 ^ L * w) % 81 = (1 * w) % 81 at hm
  rw [one_mul, mul_assoc, ← hg'] at hm
  have hm' : (i * (2 ^ G * X)) % 81 = (i * r) % 81 := hx.mul_left i
  exact hm.symm.trans (hm'.trans h8)

private theorem secondaryUpperChooseDrop {D a u G X : ℕ}
    (hD : 2 ≤ D) (ha : 3 ≤ a) (ha' : a ≤ 7) (h2 : D = 2 → a = 3)
    (hu2 : D = 2 → u % 3 = 1) (hG : 161 ≤ G)
    (hshape : 3 ^ (D + 1) * u + (2 ^ a - 3) = 2 ^ G * X) :
    ∃ L : ℕ, 108 ≤ L ∧ L ≤ 161 ∧ (2 ^ (G - L) * X) % 81 = 8 := by
  by_cases h : D = 2
  · have hu := hu2 h
    have hr : (2 ^ G * X) % 81 = 32 := by
      rw [← hshape, h, h2 h]
      change (27 * u + 5) % 81 = 32
      omega
    exact ⟨110, by decide, by decide, secondaryUpperShiftResidue (i := 61)
      (by omega) hr (by decide) (by decide)⟩
  · have hd4 : 4 ≤ D + 1 := by omega
    have hz : (3 ^ (D + 1) * u) % 81 = 0 := Nat.mod_eq_zero_of_dvd
      ((Nat.pow_dvd_pow 3 hd4).trans (dvd_mul_right _ _))
    have hr : (2 ^ G * X) % 81 = (2 ^ a - 3) % 81 := by
      rw [← hshape, Nat.add_mod, hz, zero_add, Nat.mod_mod]
    interval_cases a
    · exact ⟨128, by decide, by decide, secondaryUpperShiftResidue (i := 34)
        (by omega) hr (by decide) (by decide)⟩
    · exact ⟨113, by decide, by decide, secondaryUpperShiftResidue (i := 38)
        (by omega) hr (by decide) (by decide)⟩
    · exact ⟨142, by decide, by decide, secondaryUpperShiftResidue (i := 31)
        (by omega) hr (by decide) (by decide)⟩
    · exact ⟨157, by decide, by decide, secondaryUpperShiftResidue (i := 32)
        (by omega) hr (by decide) (by decide)⟩
    · exact ⟨120, by decide, by decide, secondaryUpperShiftResidue (i := 37)
        (by omega) hr (by decide) (by decide)⟩

private theorem secondaryUpperSize {b d D u a G X : ℕ} (hb : b = 2 ^ d * u)
    (hD : D = d + 2 ∨ D = d + 3) (hd : d ≤ 39) (ha : a ≤ 7)
    (hX : 0 < X) (hG : 720 ≤ G)
    (hshape : 3 ^ (D + 1) * u + (2 ^ a - 3) = 2 ^ G * X) : 2 ^ G * X < 3 ^ 42 * b := by
  have hA : 2 ^ a ≤ (2 : ℕ) ^ 7 := Nat.pow_le_pow_right (by decide) ha
  have hZ : 250 < 2 ^ G * X := by
    have hgg : (2 : ℕ) ^ 8 ≤ 2 ^ G := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ G by omega)
    have hh : 2 ^ G ≤ 2 ^ G * X := by
      simpa using Nat.mul_le_mul_left (2 ^ G) (show 1 ≤ X by omega)
    exact (show 250 < (2 : ℕ) ^ 8 by decide).trans_le (hgg.trans hh)
  have hsum : 2 ^ G * X < 2 * (3 ^ (D + 1) * u) := by omega
  by_cases hd₃ : d < 3
  · have hu : u ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hDpow : (3 : ℕ) ^ (D + 1) ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 3) (show D + 1 ≤ 6 by omega)
    exact hsum.trans_le (calc
      _ = (2 * 3 ^ (D + 1)) * u := by ring
      _ ≤ (2 * 3 ^ 6) * b := Nat.mul_le_mul (Nat.mul_le_mul_left _ hDpow) hu
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide))
  · have hDpow : (3 : ℕ) ^ (D + 1) ≤ 3 ^ 43 := Nat.pow_le_pow_right (by decide : 0 < 3) (show D + 1 ≤ 43 by omega)
    have hdpow : 8 ≤ (2 : ℕ) ^ d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d by omega)
    have hb3 : 3 * (2 ^ G * X) < 3 * (3 ^ 42 * b) := calc
      _ < 3 * (2 * (3 ^ (D + 1) * u)) := Nat.mul_lt_mul_of_pos_left hsum (by decide)
      _ ≤ 8 * (3 ^ (D + 1) * u) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2 ^ d * (3 ^ (D + 1) * u) := Nat.mul_le_mul_right _ hdpow
      _ = 3 ^ (D + 1) * b := by rw [hb]; ring
      _ ≤ 3 ^ 43 * b := Nat.mul_le_mul_right _ hDpow
      _ = _ := by rw [show 43 = 1 + 42 by decide, pow_add, pow_one, mul_assoc]
    exact Nat.lt_of_mul_lt_mul_left hb3

/-- A long actual halving run after the first odd input of the normalized upper arm. -/
theorem triplingAgreement_of_secondaryUpperReturnWithProfile {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u a v H X : ℕ} (profile : TriplingSecondaryLowerProfile D a)
    (hd : d ≤ 39) (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u)
    (hb9 : b % 9 = 1) (hv : Odd v) (hx : Odd X)
    (hu : 3 ^ D * u = 1 + 2 ^ a * v) (hstep : 3 * v + 1 = 2 ^ (H + 1) * X)
    (hG : 720 ≤ a + H + 1) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  let G := a + H + 1
  let t := profile.clock
  let E := profile.excess
  change 720 ≤ G at hG
  have ha := profile.a_min
  have ha' := profile.a_max
  have ht : t ≤ 84 := profile.clock_le
  have hE : 2 * E ≤ t := profile.excess_le
  have hshape : 3 ^ (D + 1) * u + (2 ^ a - 3) = 2 ^ G * X := by
    have h3 : 3 ≤ (2 : ℕ) ^ a :=
      (show 3 ≤ (2 : ℕ) ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) ha)
    calc
      _ = 3 * (3 ^ D * u) + (2 ^ a - 3) := by rw [pow_succ]; ring
      _ = 2 ^ a * (3 * v + 1) := by
        rw [hu, show 2 ^ a * (3 * v + 1) = 3 * (2 ^ a * v) + 2 ^ a by ring,
          Nat.mul_add]
        omega
      _ = _ := by rw [hstep]; dsimp [G]; rw [show a + H + 1 = a + (H + 1) by omega, pow_add]; ring
  have hD : 2 ≤ D := by omega
  have hu2 : D = 2 → u % 3 = 1 := by
    intro he
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero, one_mul] at hb
    rw [← hb, ← Nat.mod_mod_of_dvd b (show 3 ∣ 9 by decide), hb9]
  obtain ⟨L, hL, hLmax, hres⟩ := secondaryUpperChooseDrop hD ha ha' profile.at_two hu2
    (show 161 ≤ G by omega) hshape
  let w := 2 ^ (G - L) * X
  let c := (1 + w) / 9
  have hwmod : w % 81 = 8 := hres
  have hcd : 9 * c = 1 + w := by
    have h := Nat.mod_add_div w 81
    rw [hwmod] at h
    dsimp [c]
    omega
  have hc9 : c % 9 = 1 := by
    have h := Nat.mod_add_div w 81
    rw [hwmod] at h
    omega
  have hxpos := hx.pos
  have hcpos : 0 < c := by omega
  have hsize := secondaryUpperSize hb hphase hd ha' hxpos hG hshape
  have hcsmall := triplingUpperHalving_depthZeroHelperBudget hW (D := 42) (by decide) hL
    (show L ≤ G by omega) hxpos hcd hsize
  let k := (G - t) / 2 - 2
  let e := (G - t) % 2
  let j := (G - L - 3) / 2 - 2
  let e' := (G - L - 3) % 2
  have hk : 0 < k := by dsimp [k]; omega
  have hj : 0 < j := by dsimp [j]; omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have he' : e' ≤ 1 := by dsimp [e']; omega
  have hkg : G = t + (2 * (k + 2) + e) := by dsimp [k, e]; omega
  have hjg : G - L = 3 + (2 * (j + 2) + e') := by dsimp [j, e']; omega
  have hJ : max (k + E) j ≤ G / 2 + 5 := by rw [max_le_iff]; dsimp [k, j]; omega
  have hbudget := triplingUpperHalving_depthZeroPositiveBudget hW (D := 42) (by decide) hG hJ hxpos hsize
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hbl : P b ↔ P u := by rw [hb]; exact secondaryUpperLabel hp (shortcutFork_halvings d u)
  have hul : P (9 * b - 1) ↔ P v := by
    rw [hb]
    exact triplingUpperHalving_upperLabel hp huPos (by omega) hphase hu
  have hvl : P v ↔ P X := by
    have hs : shortcutStep v = 2 ^ H * X := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hstep, pow_succ]
      rw [show 2 ^ H * 2 * X = 2 * (2 ^ H * X) by ring]
      simp
    have h' := hp v
    rw [hs] at h'
    exact h'.trans (secondaryUpperLabel hp (shortcutFork_halvings H X))
  have hcu : P (9 * c - 1) ↔ P X := by
    rw [show 9 * c - 1 = 2 ^ (G - L) * X by omega]
    exact secondaryUpperLabel hp (shortcutFork_halvings (G - L) X)
  have hblift := secondaryUpperLowerLift profile
    (show 3 ^ (D + 1) * u + (2 ^ a - 3) = 2 ^ (t + (2 * (k + 2) + e)) * X by
      rwa [← hkg])
  have hclift : shortcutStep^[3] c = 1 + 2 ^ (2 * (j + 2) + e') * (3 ^ 0 * X) := by
    have hland : TriplingUpperHalvingLanding 2 3 0 :=
      ⟨1, 1, by decide, by decide, by decide, by decide⟩
    apply triplingUpperHalving_lift hland
    rw [← hjg]
    exact hcd
  rw [show 2 ^ (2 * (k + 2) + e) * (3 ^ profile.excess * X) =
    4 ^ (k + 2) * (2 ^ e * (3 ^ E * X)) by dsimp [E]; rw [pow_add, pow_mul]; ring] at hblift
  rw [show 2 ^ (2 * (j + 2) + e') * (3 ^ 0 * X) =
    4 ^ (j + 2) * (2 ^ e' * (3 ^ 0 * X)) by rw [pow_add, pow_mul]; ring] at hclift
  exact triplingAgreement_of_mixedUpperHalvingEndpoints hp hW hj hk he he' hx hcpos hc9 hcsmall
    (by simpa only [Nat.add_zero] using hbudget) hbelow
    (hbl.trans (secondaryUpperLabel hp hblift)) (secondaryUpperLabel hp hclift)
    (hcu.trans (hul.trans hvl).symm)

#print axioms triplingAgreement_of_secondaryUpperReturnWithProfile

end CollatzConjecture
