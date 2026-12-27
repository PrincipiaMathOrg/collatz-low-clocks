import Mathlib

namespace CollatzConjecture.ExactFamilyE32

/-- Admissibility at the `2^33` level: the residue class `7941508879` modulo `2^33`
(inferred from the part text: every odd piece `U` satisfies
`(17346724482831 + 2137 * 2^32 * U) % 2^33 = 7941508879`). -/
def admissible (r : ℕ) : Prop :=
  r % 2 ^ 33 = 7941508879

/-- The mod-`2^46` residue of the piece indexed by `U`. -/
def pieceResidue (U : ℕ) : ℕ :=
  (17346724482831 + 2137 * 2 ^ 32 * U) % 2 ^ 46

/-- The exact family `E`: elements `v ≥ 3^32` in the admissible `2^33` class
with `v ≡ 4 * 3^30 [MOD 3^32]`. -/
def exactFamily : Set ℕ :=
  {v | 3 ^ 32 ≤ v ∧ v % 2 ^ 33 = 7941508879 ∧ v % 3 ^ 32 = 4 * 3 ^ 30}

/-- The anchor: the least element of the `U = 9833` piece. -/
def anchor : ℕ := 2701289049828704494317850383

theorem pieceResidue_admissible {U : ℕ} (hU : Odd U) :
    admissible (pieceResidue U) := by
  obtain ⟨k, hk⟩ := hU
  have hdvd : 2 ^ 33 ∣ 2 ^ 46 := by norm_num
  have hmod : pieceResidue U % 2 ^ 33
      = (17346724482831 + 2137 * 2 ^ 32 * U) % 2 ^ 33 := by
    unfold pieceResidue
    exact Nat.mod_mod_of_dvd _ hdvd
  show pieceResidue U % 2 ^ 33 = 7941508879
  rw [hmod, hk]
  have heq : 17346724482831 + 2137 * 2 ^ 32 * (2 * k + 1)
      = (17346724482831 + 2137 * 2 ^ 32) + (2137 * k) * 2 ^ 33 := by ring
  rw [heq, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
  decide

theorem anchor_mem : anchor ∈ exactFamily := by
  show 3 ^ 32 ≤ anchor ∧ anchor % 2 ^ 33 = 7941508879 ∧ anchor % 3 ^ 32 = 4 * 3 ^ 30
  refine ⟨by decide, by decide, by decide⟩

theorem anchor_piece : pieceResidue 9833 = anchor % 2 ^ 46 := by decide

theorem anchor_piece_admissible : admissible (anchor % 2 ^ 46) := by
  rw [← anchor_piece]
  exact pieceResidue_admissible (by decide)

theorem anchor_least {v : ℕ} (hv46 : v % 2 ^ 46 = pieceResidue 9833)
    (hv3 : v % 3 ^ 32 = 4 * 3 ^ 30) : anchor ≤ v := by
  by_contra h
  push_neg at h
  have hcop : Nat.Coprime (2 ^ 46) (3 ^ 32) := by decide
  have ha : v ≡ anchor [MOD 2 ^ 46] := hv46.trans anchor_piece.symm
  have hb : v ≡ anchor [MOD 3 ^ 32] := hv3.trans (by decide)
  have hdvd : 2 ^ 46 * 3 ^ 32 ∣ anchor - v :=
    hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h.le).mp ha)
      ((Nat.modEq_iff_dvd' h.le).mp hb)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdvd
  have hlt : anchor - v < 2 ^ 46 * 3 ^ 32 := by
    have hA : anchor < 2 ^ 46 * 3 ^ 32 := by decide
    omega
  exact absurd hle (not_le.mpr hlt)

theorem anchor_least_mem {v : ℕ} (hv : v ∈ exactFamily)
    (hv46 : v % 2 ^ 46 = pieceResidue 9833) : anchor ≤ v :=
  anchor_least hv46 hv.2.2

theorem piece_label_exists_unique {a : ℕ} (ha : Odd a) :
    ∃! U : ℕ, U < 16384 ∧ (a * U) % 16384 = 3399 := by
  haveI : NeZero (16384 : ℕ) := ⟨by norm_num⟩
  have hcop2 : Nat.Coprime a 2 := by
    have hndvd : ¬ (2 ∣ a) := by
      obtain ⟨k, hk⟩ := ha
      rw [hk]
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
  have hcop : Nat.Coprime a 16384 := by
    have h16384 : (16384 : ℕ) = 2 ^ 14 := by norm_num
    rw [h16384]
    exact hcop2.pow_right 14
  set u : (ZMod 16384)ˣ := ZMod.unitOfCoprime a hcop with hu
  have huval : (u : ZMod 16384) = ((a : ℕ) : ZMod 16384) :=
    ZMod.coe_unitOfCoprime a hcop
  have hunit : ((u⁻¹ : (ZMod 16384)ˣ) : ZMod 16384) * (u : ZMod 16384) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  set U0 : ℕ := ((3399 : ZMod 16384) * ((u⁻¹ : (ZMod 16384)ˣ) : ZMod 16384)).val with hU0def
  have hU0cast : ((U0 : ℕ) : ZMod 16384)
      = (3399 : ZMod 16384) * ((u⁻¹ : (ZMod 16384)ˣ) : ZMod 16384) := by
    rw [hU0def]
    simp
  have hU0lt : U0 < 16384 := by
    rw [hU0def]
    exact ZMod.val_lt _
  have hcast0 : ((a * U0 : ℕ) : ZMod 16384) = ((3399 : ℕ) : ZMod 16384) := by
    rw [Nat.cast_mul, hU0cast, ← huval]
    have h3 : (u : ZMod 16384) * ((u⁻¹ : (ZMod 16384)ˣ) : ZMod 16384) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (u : ZMod 16384) * (3399 * ((u⁻¹ : (ZMod 16384)ˣ) : ZMod 16384))
        = 3399 * ((u : ZMod 16384) * ((u⁻¹ : (ZMod 16384)ˣ) : ZMod 16384)) := by ring
      _ = 3399 := by rw [h3, mul_one]
      _ = ((3399 : ℕ) : ZMod 16384) := by simp
  have hU0eq : (a * U0) % 16384 = 3399 := by
    have hm := (ZMod.natCast_eq_natCast_iff (a * U0) 3399 16384).mp hcast0
    have hm' : (a * U0) % 16384 = 3399 % 16384 := hm
    exact hm'
  refine ⟨U0, ⟨hU0lt, hU0eq⟩, ?_⟩
  intro U hU
  have hcastU : ((a * U : ℕ) : ZMod 16384) = ((3399 : ℕ) : ZMod 16384) := by
    rw [ZMod.natCast_eq_natCast_iff]
    show (a * U) % 16384 = 3399 % 16384
    exact hU.2
  have hcastUd : ((a : ℕ) : ZMod 16384) * ((U : ℕ) : ZMod 16384)
      = ((3399 : ℕ) : ZMod 16384) := by
    rw [← Nat.cast_mul]
    exact hcastU
  have hcast0d : ((a : ℕ) : ZMod 16384) * ((U0 : ℕ) : ZMod 16384)
      = ((3399 : ℕ) : ZMod 16384) := by
    rw [← Nat.cast_mul]
    exact hcast0
  have h1 : (u : ZMod 16384) * ((U : ℕ) : ZMod 16384)
      = (u : ZMod 16384) * ((U0 : ℕ) : ZMod 16384) := by
    rw [huval, hcastUd, hcast0d]
  have hUU0 : ((U : ℕ) : ZMod 16384) = ((U0 : ℕ) : ZMod 16384) := by
    have h2 := congrArg ((↑(u⁻¹) : ZMod 16384) * ·) h1
    rwa [← mul_assoc, ← mul_assoc, hunit, one_mul, one_mul] at h2
  have hmodeq : U ≡ U0 [MOD 16384] :=
    (ZMod.natCast_eq_natCast_iff U U0 16384).mp hUU0
  have hm' : U % 16384 = U0 % 16384 := hmodeq
  rwa [Nat.mod_eq_of_lt hU.1, Nat.mod_eq_of_lt hU0lt] at hm'

theorem label47 : (47 * 9833) % 16384 = 3399 := by decide

theorem piece_label_47 {U : ℕ} (hU : U < 16384) (heq : (47 * U) % 16384 = 3399) :
    U = 9833 := by
  obtain ⟨U0, -, huniq⟩ := piece_label_exists_unique (show Odd 47 by decide)
  have h1 : U = U0 := huniq U ⟨hU, heq⟩
  have h2 : 9833 = U0 := huniq 9833 ⟨by norm_num, label47⟩
  exact h1.trans h2.symm

/-- The least element of the exact family `E` itself (the `(2^33, 3^32)` CRT
representative). Note `anchor` is least in its `2^46` piece, not least in `E`. -/
def eLeast : ℕ := 11261594666820995393376015

theorem eLeast_mem : eLeast ∈ exactFamily := by
  show 3 ^ 32 ≤ eLeast ∧ eLeast % 2 ^ 33 = 7941508879 ∧ eLeast % 3 ^ 32 = 4 * 3 ^ 30
  refine ⟨by decide, by decide, by decide⟩

set_option maxHeartbeats 800000 in
theorem eLeast_least {v : ℕ} (hv2 : v % 2 ^ 33 = 7941508879)
    (hv3 : v % 3 ^ 32 = 4 * 3 ^ 30) : eLeast ≤ v := by
  by_contra h
  push_neg at h
  have hcop : Nat.Coprime (2 ^ 33) (3 ^ 32) := by decide
  have ha : v ≡ eLeast [MOD 2 ^ 33] := hv2.trans eLeast_mem.2.1.symm
  have hb : v ≡ eLeast [MOD 3 ^ 32] := hv3.trans eLeast_mem.2.2.symm
  have hdvd : 2 ^ 33 * 3 ^ 32 ∣ eLeast - v :=
    hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h.le).mp ha)
      ((Nat.modEq_iff_dvd' h.le).mp hb)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdvd
  have hlt : eLeast - v < 2 ^ 33 * 3 ^ 32 :=
    (Nat.sub_le eLeast v).trans_lt (by decide)
  exact absurd hle (not_le.mpr hlt)

end CollatzConjecture.ExactFamilyE32
