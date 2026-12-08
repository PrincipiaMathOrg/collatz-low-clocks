import Collatz.Ledger.TriplingShortUpperAdjacentGeneral
import Collatz.Ledger.TriplingMixedPhasePath

namespace CollatzConjecture

open Function

private theorem adjacentMixed_weightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (b : ℕ) : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem adjacentMixed_avoid {x m r n : ℕ} (hm : n ∣ m) (hr : x % n ≠ r % n) :
    x % m ≠ r := by
  intro he
  have h := congrArg (fun y : ℕ => y % n) he
  rw [Nat.mod_mod_of_dvd _ hm] at h
  exact hr h

private theorem adjacentMixed_protectedWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {z : ℕ} (h16 : z % 16 = 2 ∨ z % 16 = 3 ∨ z % 16 = 10)
    (h1 : z % 81 ≠ 1) (h17 : z % 81 ≠ 64) : W z = z := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 2 ∧ r % 16 ≠ 3 ∧ r % 16 ≠ 10) :
      z % m ≠ r := adjacentMixed_avoid hm (by omega)
  have hmod4 : z % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd z (show 4 ∣ 16 by decide)]
    rcases h16 with he | he | he <;> rw [he] <;> decide
  have hmod16 : z % 16 ≠ 1 := by omega
  have ht1 := adjacentMixed_avoid (x := z) (r := 1) (show 81 ∣ 4782969 by decide) h1
  have ht17 := adjacentMixed_avoid (x := z) (m := 4782969) (r := 4782952)
    (show 81 ∣ 4782969 by decide) h17
  have heq : extendedTriplingWeight z = z := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide), hmod16, ht1, ht17,
      avoid 1099511627776 1099511627759 (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 z heq (Or.inl hmod4) (avoid 262144 194543 (by decide) (by decide)))
    (adjacentMixed_weightLower hW z)

private theorem adjacentMixed_anchorPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {A H m d u U : ℕ} (hu : 0 < u) (hU : Nat.ModEq 81 u U) (hH : 4 ≤ H)
    (hA16 : A % 16 = 2 ∨ A % 16 = 3 ∨ A % 16 = 10)
    (hres : (A + 2 ^ H * (3 ^ m * U)) % 9 = 1 ∧
      (A + 2 ^ H * (3 ^ m * U)) % 81 ≠ 1 ∧ (A + 2 ^ H * (3 ^ m * U)) % 81 ≠ 64)
    (hcost : A + 2 ^ H * 3 ^ m < 2 ^ d) :
    let z := A + 2 ^ H * (3 ^ m * u)
    z % 9 = 1 ∧ W z < W (2 ^ d * u) := by
  let z := A + 2 ^ H * (3 ^ m * u)
  have hm : z % 81 = (A + 2 ^ H * (3 ^ m * U)) % 81 :=
    ((hU.mul_left (3 ^ m)).mul_left (2 ^ H)).add_left A
  have hz9 : z % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd z (show 9 ∣ 81 by decide), hm,
      Nat.mod_mod_of_dvd _ (show 9 ∣ 81 by decide)]
    exact hres.1
  have hdiv : 16 ∣ 2 ^ H * (3 ^ m * u) := (show (16 : ℕ) ∣ 2 ^ H from
    Nat.pow_dvd_pow 2 hH).trans (dvd_mul_right _ _)
  have hz16 : z % 16 = A % 16 := by
    dsimp [z]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero, Nat.mod_mod]
  have hz := adjacentMixed_protectedWeight hW (z := z)
    (by rw [hz16]; exact hA16) (by rw [hm]; exact hres.2.1) (by rw [hm]; exact hres.2.2)
  have hu1 : 1 ≤ u := hu
  have hAu : A ≤ A * u := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left A hu1)
  have hbound : z ≤ (A + 2 ^ H * 3 ^ m) * u := by
    dsimp [z]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add_right hAu _
  have hlt := hbound.trans_lt (Nat.mul_lt_mul_of_pos_right hcost hu)
  exact ⟨hz9, hz.le.trans_lt (hlt.trans_le (adjacentMixed_weightLower hW _))⟩

private theorem adjacentMixed_capRange {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d u lo hi : ℕ} (hu : Odd u) (hlo : 2 ≤ lo) (hhi : lo ≤ hi)
    (hcost : 1048576 * (1 + 24 * 3 ^ (hi - 2)) < 2 ^ d)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (3 ^ lo * u) ↔ P (3 ^ hi * u) := by
  have hstep (i : ℕ) (hi₀ : lo ≤ i) (hi₁ : i < hi) :
      TriplingPositivePhaseStep W (2 ^ d * u) u i (i + 1) := by
    have hpow : (3 : ℕ) ^ (i - 1) ≤ 3 ^ (hi - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbound : 1 + 24 * (3 ^ (i - 1) * u) ≤ (1 + 24 * 3 ^ (hi - 2)) * u := by
      rw [Nat.add_mul, one_mul, Nat.mul_assoc]
      exact Nat.add_le_add hu.pos (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow))
    have hcap : 1048576 * (1 + 24 * (3 ^ (i - 1) * u)) < W (2 ^ d * u) := by
      refine (Nat.mul_le_mul_left _ hbound).trans_lt ?_
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right hcost hu.pos).trans_le (adjacentMixed_weightLower hW _)
    have hcap12 := (Nat.mul_le_mul_left 1048576
      (show 1 + 12 * (3 ^ (i - 1) * u) ≤ 1 + 24 * (3 ^ (i - 1) * u) by omega)).trans_lt hcap
    exact Or.inl ⟨rfl, by omega, (hW.2.1 _).trans_lt hcap12, (hW.2.1 _).trans_lt hcap⟩
  have hpath (k : ℕ) (hk : lo + k ≤ hi) :
      Relation.ReflTransGen (TriplingPositivePhaseStep W (2 ^ d * u) u) lo (lo + k) := by
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih => exact (ih (by omega)).tail (hstep (lo + k) (by omega) (by omega))
  have h := hpath (hi - lo) (by omega)
  rw [show lo + (hi - lo) = hi by omega] at h
  exact triplingPositive_phasePath hp hu h hbelow

private theorem adjacentMixed_hop10 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u U m e : ℕ} (hu : Odd u) (hU : Nat.ModEq 81 u U) (he : e ≤ 1)
    (hres : (10 + 2 ^ (21 + e) * (3 ^ m * U)) % 9 = 1 ∧
      (10 + 2 ^ (21 + e) * (3 ^ m * U)) % 81 ≠ 1 ∧ (10 + 2 ^ (21 + e) * (3 ^ m * U)) % 81 ≠ 64)
    (hcost : 10 + 2 ^ (21 + e) * 3 ^ m < 2 ^ d)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (triplingMixedPhaseLabel u (m + 8) e) ↔ P (triplingMixedPhaseLabel u (m + 10) e) := by
  obtain ⟨hc9, hc⟩ := adjacentMixed_anchorPrice hW hu.pos hU (by omega) (by decide) hres hcost
  exact triplingPositive_mixedAnchorBridge hp (A := 10) (H := 21 + e) (m := m)
    (l := 5) (r := 21) (ol := 1) (or := 9) (kl := 8) (kr := 0) (by decide) hu he he
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    hc9 hc hbelow

private theorem adjacentMixed_hop19 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u U m e : ℕ} (hu : Odd u) (hU : Nat.ModEq 81 u U) (he : e ≤ 1)
    (hres : (19 + 2 ^ (14 + e) * (3 ^ m * U)) % 9 = 1 ∧
      (19 + 2 ^ (14 + e) * (3 ^ m * U)) % 81 ≠ 1 ∧ (19 + 2 ^ (14 + e) * (3 ^ m * U)) % 81 ≠ 64)
    (hcost : 19 + 2 ^ (14 + e) * 3 ^ m < 2 ^ d)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (triplingMixedPhaseLabel u (m + 5) e) ↔ P (triplingMixedPhaseLabel u (m + 4 + e) (1 - e)) := by
  obtain ⟨hc9, hc⟩ := adjacentMixed_anchorPrice hW hu.pos hU (by omega) (by decide) hres hcost
  exact triplingPositive_mixedAnchorBridge hp (A := 19) (H := 14 + e) (m := m)
    (l := 14) (r := 9) (ol := 6) (or := 1) (kl := 0) (kr := 2 + e) (by decide) hu he (by omega)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    hc9 hc hbelow

private theorem adjacentMixed_hop106 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hU : Nat.ModEq 81 u 19)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 36 * u)) :
    P (triplingMixedPhaseLabel u 8 0) ↔ P (triplingMixedPhaseLabel u 9 1) := by
  obtain ⟨hc9, hc⟩ := adjacentMixed_anchorPrice hW (A := 106) (H := 22) (m := 1) (d := 36)
    hu.pos hU (by decide) (by decide) (by decide) (by decide)
  exact triplingPositive_mixedAnchorBridge hp (A := 106) (H := 22) (m := 1)
    (l := 10) (r := 21) (ol := 2) (or := 7) (kl := 6) (kr := 0) (by decide) hu (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc9 hc hbelow

private theorem adjacentMixed_hop162 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hU : Nat.ModEq 81 u 50)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 37 * u)) :
    P (triplingMixedPhaseLabel u 9 0) ↔ P (triplingMixedPhaseLabel u 10 0) := by
  obtain ⟨hc9, hc⟩ := adjacentMixed_anchorPrice hW (A := 162) (H := 25) (m := 0) (d := 37)
    hu.pos hU (by decide) (by decide) (by decide) (by decide)
  exact triplingPositive_mixedAnchorBridge hp (A := 162) (H := 25) (m := 0)
    (l := 17) (r := 25) (ol := 6) (or := 9) (kl := 4) (kr := 0) (by decide) hu (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc9 hc hbelow

private theorem adjacentMixed_depth36Path {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hU : Nat.ModEq 81 u 19)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 36 * u)) : P (3 ^ 2 * u) ↔ P (3 ^ 17 * u) := by
  calc
    P (3 ^ 2 * u) ↔ P (triplingMixedPhaseLabel u 8 0) :=
      adjacentMixed_capRange hp hW hu (by decide) (by decide) (by decide) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 9 1) := adjacentMixed_hop106 hp hW hu hU hbelow
    _ ↔ P (triplingMixedPhaseLabel u 10 0) :=
      (adjacentMixed_hop19 hp hW (m := 5) (e := 0) hu hU (by decide) (by decide) (by decide) hbelow).symm
    _ ↔ P (triplingMixedPhaseLabel u 10 1) :=
      (adjacentMixed_hop19 hp hW (m := 5) (e := 1) hu hU (by decide) (by decide) (by decide) hbelow).symm
    _ ↔ P (triplingMixedPhaseLabel u 12 1) :=
      adjacentMixed_hop10 hp hW (m := 2) (e := 1) hu hU (by decide) (by decide) (by decide) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 14 1) :=
      adjacentMixed_hop10 hp hW (m := 4) (e := 1) hu hU (by decide) (by decide) (by decide) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 16 1) :=
      adjacentMixed_hop10 hp hW (m := 6) (e := 1) hu hU (by decide) (by decide) (by decide) hbelow
    _ ↔ P (3 ^ 17 * u) :=
      (adjacentMixed_hop19 hp hW (m := 12) (e := 0) hu hU (by decide) (by decide) (by decide) hbelow).symm

private theorem adjacentMixed_depth37Path {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : Odd u) (hU : Nat.ModEq 81 u 50)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 37 * u)) : P (3 ^ 2 * u) ↔ P (3 ^ 17 * u) := by
  have huPos := hu.pos
  have hproxy : triplingPositiveMixedProxy 14 u < 2 ^ 37 * u := by
    unfold triplingPositiveMixedProxy
    norm_num [Nat.mul_assoc]
    omega
  calc
    P (3 ^ 2 * u) ↔ P (triplingMixedPhaseLabel u 9 0) :=
      adjacentMixed_capRange hp hW hu (by decide) (by decide) (by decide) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 10 0) := adjacentMixed_hop162 hp hW hu hU hbelow
    _ ↔ P (triplingMixedPhaseLabel u 12 0) :=
      adjacentMixed_hop10 hp hW (m := 2) (e := 0) hu hU (by decide) (by decide) (by decide) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 14 0) :=
      adjacentMixed_hop10 hp hW (m := 4) (e := 0) hu hU (by decide) (by decide) (by decide) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 14 1) :=
      triplingPositive_mixedEndpoint_ofProxy hp hW (by decide) hu hproxy hbelow
    _ ↔ P (triplingMixedPhaseLabel u 15 0) :=
      (adjacentMixed_hop19 hp hW (m := 10) (e := 0) hu hU (by decide) (by decide) (by decide) hbelow).symm
    _ ↔ P (3 ^ 17 * u) :=
      adjacentMixed_hop10 hp hW (m := 7) (e := 0) hu hU (by decide) (by decide) (by decide) hbelow

private theorem adjacentMixed_upperDepthPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d u U : ℕ} (hd : 38 ≤ d) (hu : Odd u) (hU : Nat.ModEq 81 u U) (hres : U = 25 ∨ U = 53)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (3 ^ 3 * u) ↔ P (3 ^ 18 * u) := by
  have liftPrice {C : ℕ} (h : C < 2 ^ 38) : C < 2 ^ d :=
    h.trans_le (Nat.pow_le_pow_right (by decide) hd)
  have ht (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 8) :
      P (triplingMixedPhaseLabel u (m + 8) 0) ↔ P (triplingMixedPhaseLabel u (m + 10) 0) := by
    have hguards : (10 + 2 ^ (21 + 0) * (3 ^ m * U)) % 9 = 1 ∧
        (10 + 2 ^ (21 + 0) * (3 ^ m * U)) % 81 ≠ 1 ∧
        (10 + 2 ^ (21 + 0) * (3 ^ m * U)) % 81 ≠ 64 := by
      rcases hres with rfl | rfl <;> rcases hm with rfl | rfl | rfl | rfl <;> decide
    have hbase : 10 + 2 ^ (21 + 0) * 3 ^ m < 2 ^ 38 := by
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    exact adjacentMixed_hop10 hp hW hu hU (by decide) hguards (liftPrice hbase) hbelow
  calc
    P (3 ^ 3 * u) ↔ P (triplingMixedPhaseLabel u 10 0) :=
      adjacentMixed_capRange hp hW hu (by decide) (by decide) (liftPrice (by decide)) hbelow
    _ ↔ P (triplingMixedPhaseLabel u 12 0) := ht 2 (by decide)
    _ ↔ P (triplingMixedPhaseLabel u 14 0) := ht 4 (by decide)
    _ ↔ P (triplingMixedPhaseLabel u 16 0) := ht 6 (by decide)
    _ ↔ P (3 ^ 18 * u) := ht 8 (by decide)

private theorem adjacentMixed_uMod81 {d u k U : ℕ} (hb : (2 ^ d * u) % 243 = 154)
    (hinv : Nat.ModEq 81 (k * 2 ^ d) 1) (hres : Nat.ModEq 81 (k * 73) U) : Nat.ModEq 81 u U := by
  have h81 : Nat.ModEq 81 (2 ^ d * u) 73 := by
    change (2 ^ d * u) % 81 = 73 % 81
    rw [← Nat.mod_mod_of_dvd _ (show 81 ∣ 243 by decide), hb]
  have h := h81.mul_left k
  rw [← mul_assoc] at h
  have hcanon : Nat.ModEq 81 ((k * 2 ^ d) * u) u := by simpa only [one_mul] using hinv.mul_right u
  exact hcanon.symm.trans (h.trans hres)

/-- The depth 36 through 39 part of the light adjacent ternary lift in phase `D=d+2`. -/
def TriplingAdjacentMixedCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, 36 ≤ d ∧ d ≤ 39 ∧ b = 2 ^ d * u ∧ Odd u ∧ (3 ^ d * u) % 4 = 1 ∧
    b % 243 = 154 ∧ ((16 * b - 7) / 27) % 4782969 ≠ 1 ∧ ((16 * b - 7) / 27) % 4782969 ≠ 4782952

/-- Mixed positive phase paths close the adjacent ternary lift at the four highest shallow binary depths. -/
theorem triplingAgreement_of_adjacentMixedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingAdjacentMixedCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, hl, hr, rfl, hu, hphase, hb, h1, h17⟩ := h
  rcases (show d = 36 ∨ d = 37 ∨ d = 38 ∨ d = 39 by omega) with rfl | rfl | rfl | rfl
  · have hU : Nat.ModEq 81 u 19 := adjacentMixed_uMod81 (k := 28) hb (by decide) (by decide)
    exact triplingAgreement_of_adjacentTernaryEvenPhases hp hW (i := 2) (by decide) hu hphase hb h1 h17
      (adjacentMixed_depth36Path hp hW hu hU hbelow) hbelow
  · have hU : Nat.ModEq 81 u 50 := adjacentMixed_uMod81 (k := 14) hb (by decide) (by decide)
    exact triplingAgreement_of_adjacentTernaryOddPhases hp hW (i := 2) (by decide) (by decide) hu hphase hb h1 h17
      (adjacentMixed_depth37Path hp hW hu hU hbelow) hbelow
  · have hU : Nat.ModEq 81 u 25 := adjacentMixed_uMod81 (k := 7) hb (by decide) (by decide)
    exact triplingAgreement_of_adjacentTernaryEvenPhases hp hW (i := 3) (by decide) hu hphase hb h1 h17
      (adjacentMixed_upperDepthPath hp hW (by decide) hu hU (by decide) hbelow) hbelow
  · have hU : Nat.ModEq 81 u 53 := adjacentMixed_uMod81 (k := 44) hb (by decide) (by decide)
    exact triplingAgreement_of_adjacentTernaryOddPhases hp hW (i := 3) (by decide) (by decide) hu hphase hb h1 h17
      (adjacentMixed_upperDepthPath hp hW (by decide) hu hU (by decide) hbelow) hbelow

#print axioms triplingAgreement_of_adjacentMixedCovered

end CollatzConjecture
