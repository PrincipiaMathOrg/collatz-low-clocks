import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

private theorem sharedEarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At fixed clocks the original lower arm and the paid helper can share
one scaled rational landing. Any excess upper precision is absorbed into
the cofactor, so the same paid comparison works at every larger clock. -/
theorem triplingAgreement_of_sharedUpperZero {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D u V G H m k E A c : ℕ} {a : ℤ} (hG : 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ G * V)
    (hk : k ≤ D) (hkm : k ≤ m + 2)
    (href : TriplingScaledClockReplay D G k E A 1)
    (hleft : TriplingScaledClockReplay (m + 2) H k E A a)
    (hright : TriplingScaledClockReplay m H 0 0 0 (a - 3 ^ m))
    (hc : 0 < c) (hcshape : (3 : ℤ) ^ (m + 2) * (c : ℤ) = a + 2 ^ (H + 0) * (V : ℤ))
    (hpaid : P c ↔ P (9 * c - 1)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ G * V by positivity)) hshape
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (G + 0) * (V : ℤ) := by exact_mod_cast hshape
  have hQ : (3 : ℤ) ^ m * ((9 * c - 1 : ℕ) : ℤ) = (a - 3 ^ m) + 2 ^ (H + 0) * (V : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c)]
    push_cast
    calc
      _ = (3 : ℤ) ^ (m + 2) * (c : ℤ) - 3 ^ m := by rw [pow_add]; norm_num; ring
      _ = _ := by rw [hcshape]; ring
  have hl := triplingRationalReplay_scaled hk hx href.1 href.2
  have hlc := triplingRationalReplay_scaled hkm hcshape hleft.1 hleft.2
  have hel : shortcutStep^[G] u = shortcutStep^[H] c :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ) ^ k) (hl.trans hlc.symm)
  have hrc := triplingRationalReplay_scaled (Nat.zero_le m) hQ hright.1 hright.2
  simp only [pow_zero, one_mul, zero_add] at hrc
  have hcu : P u ↔ P c := (sharedEarlyLabel hp hel).trans
    (sharedEarlyLabel hp (t := H) (x := c) rfl).symm
  exact (sharedEarlyLabel hp (shortcutFork_halvings d u)).trans (hcu.trans
    (hpaid.trans ((sharedEarlyLabel hp hrc).trans
      (triplingUpperHalving_upperLabel hp hu hG hphase hshape).symm)))

/-- Each row records the first shared lower clock and the fixed paid helper
profile. The residue applies to the cofactor at the first shared clock. -/
structure TriplingEarlySharedRow where
  phase : ℕ
  depth : ℕ
  clock : ℕ
  helperClock : ℕ
  upperDenominator : ℕ
  landingDenominator : ℕ
  excess : ℕ
  landing : ℕ
  numerator : ℤ
  price : ℕ
  residue : ℕ
  helper : EarlySignedAffine

private def TriplingEarlySharedRow.modulus (r : TriplingEarlySharedRow) : ℕ := 3 ^ (r.phase + 2)

private def TriplingEarlySharedRow.allowance (r : TriplingEarlySharedRow) : EarlySignedAffine :=
  ⟨r.price * r.residue, r.price * r.modulus⟩

private def TriplingEarlySharedRow.upper (r : TriplingEarlySharedRow) : EarlySignedAffine :=
  ⟨9 * r.helper.seed - 1, 9 * r.helper.stride⟩

private def TriplingEarlySharedRow.Certified (r : TriplingEarlySharedRow) : Prop :=
  let D := r.phase
  let d := r.depth
  let G := r.clock
  let H := r.helperClock
  let m := r.upperDenominator
  let k := r.landingDenominator
  let A := r.landing
  let E := r.excess
  let a := r.numerator
  2 ≤ G ∧ (D = d + 2 ∨ D = d + 3) ∧ k ≤ D ∧ k ≤ m + 2 ∧
    3 ^ D * r.price ≤ 2 ^ (d + G) ∧ r.residue < r.modulus ∧
    Nat.ModEq r.modulus (2 ^ d + 2 ^ (d + G) * r.residue) (3 ^ D) ∧
    TriplingScaledClockReplay D G k E A 1 ∧ TriplingScaledClockReplay (m + 2) H k E A a ∧
    TriplingScaledClockReplay m H 0 0 0 (a - 3 ^ m) ∧ 0 < r.helper.seed ∧
    (3 : ℤ) ^ (m + 2) * r.helper.seed = a + 2 ^ H * r.residue ∧
    (3 : ℤ) ^ (m + 2) * r.helper.stride = 2 ^ H * r.modulus ∧
    triplingFundedAffineCheck r.allowance r.upper (0, 0) r.helper [⟨r.helper, false, false, 0, 0⟩] = true

def triplingEarlySharedRow (i : Fin 8) : TriplingEarlySharedRow := match i.val with
  | 0 => ⟨6, 3, 8, 5, 2, 1, 0, 4, -10, 1, 3944, ⟨1558, 2592⟩⟩
  | 1 => ⟨6, 4, 8, 5, 2, 1, 0, 4, -10, 1, 3215, ⟨1270, 2592⟩⟩
  | 2 => ⟨7, 4, 15, 11, 3, 0, 0, 1, -167, 16, 4906, ⟨41347, 165888⟩⟩
  | 3 => ⟨7, 5, 15, 11, 3, 0, 0, 1, -167, 16, 9280, ⟨78211, 165888⟩⟩
  | 4 => ⟨8, 5, 15, 11, 3, 0, 0, 1, -167, 16, 532, ⟨4483, 497664⟩⟩
  | 5 => ⟨9, 7, 20, 15, 5, 0, 2, 2, -4579, 16, 28721, ⟨430327, 2654208⟩⟩
  | 6 => ⟨10, 7, 12, 9, 6, 3, 0, 91, -820, 1, 463526, ⟨36172, 41472⟩⟩
  | _ => ⟨10, 8, 12, 9, 6, 3, 0, 91, -820, 1, 50183, ⟨3916, 41472⟩⟩

private theorem triplingEarlySharedRow_checked (i : Fin 8) : (triplingEarlySharedRow i).Certified := by
  fin_cases i <;> unfold TriplingEarlySharedRow.Certified <;> decide

private theorem sharedEarlyFromRow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (r : TriplingEarlySharedRow) (hr : r.Certified) {u V : ℕ}
    (hshape : 3 ^ r.phase * u = 1 + 2 ^ r.clock * V) (hadm : (2 ^ r.depth * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ r.depth * u)) :
    P (2 ^ r.depth * u) ↔ P (9 * (2 ^ r.depth * u) - 1) := by
  obtain ⟨hG, hphase, hk, hkm, hprice, hseed, hmod, href, hleft, hright, hpos, hcseed, hcstride, hcheck⟩ := hr
  let b := 2 ^ r.depth * u
  have hraw : 3 ^ r.phase * b = 2 ^ r.depth + 2 ^ (r.depth + r.clock) * V := by
    dsimp only [b]
    rw [show 3 ^ r.phase * (2 ^ r.depth * u) = 2 ^ r.depth * (3 ^ r.phase * u) by ring, hshape, pow_add]
    ring
  have hpad : r.price * V ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ r.phase)
    rw [← mul_assoc, hraw]
    exact (Nat.mul_le_mul_right V hprice).trans (Nat.le_add_left _ _)
  have hmod' : Nat.ModEq r.modulus (2 ^ r.depth + 2 ^ (r.depth + r.clock) * V) (3 ^ r.phase) := by
    have hB : b = 1 + 9 * (b / 9) := by
      change b % 9 = 1 at hadm
      rw [← hadm]
      exact (Nat.mod_add_div _ _).symm
    change (2 ^ r.depth + 2 ^ (r.depth + r.clock) * V) % r.modulus = 3 ^ r.phase % r.modulus
    rw [← hraw, hB, show 3 ^ r.phase * (1 + 9 * (b / 9)) = 3 ^ r.phase + r.modulus * (b / 9) by
      unfold TriplingEarlySharedRow.modulus
      rw [pow_add]
      ring, Nat.add_mul_mod_self_left]
  have hcop := ((by decide : Nat.Coprime 3 2).pow_left (r.phase + 2)).pow_right (r.depth + r.clock)
  have hcmod : V % r.modulus = r.residue := by
    have hh : V % r.modulus = r.residue % r.modulus :=
      (Nat.ModEq.add_left_cancel' (2 ^ r.depth) (hmod'.trans hmod.symm)).cancel_left_of_coprime hcop
    exact hh.trans (Nat.mod_eq_of_lt hseed)
  let j := V / r.modulus
  let c := r.helper.value j
  have hV : V = r.residue + r.modulus * j := by
    rw [← hcmod]
    exact (Nat.mod_add_div _ _).symm
  have hb : r.allowance.value j ≤ b := by
    change r.price * r.residue + (r.price * r.modulus) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hV]
    exact hpad
  have hc : 0 < c := hpos.trans_le (Nat.le_add_right _ _)
  have hpaid' := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  have hu : r.upper.value j = 9 * c - 1 := by
    change 9 * r.helper.seed - 1 + (9 * r.helper.stride) * j = 9 * (r.helper.seed + r.helper.stride * j) - 1
    rw [mul_add, mul_assoc]
    omega
  have hpaid : P c ↔ P (9 * c - 1) := hpaid'.trans (by rw [hu])
  have hcshape : (3 : ℤ) ^ (r.upperDenominator + 2) * (c : ℤ) =
      r.numerator + 2 ^ (r.helperClock + 0) * (V : ℤ) := by
    rw [hV, Nat.add_zero]
    dsimp only [c, EarlySignedAffine.value]
    push_cast
    rw [mul_add, ← mul_assoc, hcseed, hcstride]
    ring
  exact triplingAgreement_of_sharedUpperZero hp hG hphase hshape hk hkm href hleft hright hc hcshape hpaid

def TriplingEarlySharedCovered (d D g : ℕ) : Prop :=
  ∃ i : Fin 8, (triplingEarlySharedRow i).depth = d ∧ (triplingEarlySharedRow i).phase = D ∧
    (triplingEarlySharedRow i).clock ≤ g

/-- The eight protected rows have an unconditional budgeted return at every
clock at or above their first shared rational landing. -/
theorem triplingAgreement_of_earlySharedCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g : ℕ} (hcover : TriplingEarlySharedCovered d D g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨i, rfl, rfl, hg⟩ := hcover
  let r := triplingEarlySharedRow i
  have hs : 3 ^ r.phase * u = 1 + 2 ^ r.clock * (2 ^ (g - r.clock) * v) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hg]
    exact hshape
  exact sharedEarlyFromRow hp hW r (triplingEarlySharedRow_checked i) hs hadm hbelow

#print axioms triplingAgreement_of_sharedUpperZero
#print axioms triplingAgreement_of_earlySharedCovered

end CollatzConjecture
