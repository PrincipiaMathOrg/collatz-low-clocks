import Collatz.Ledger.TriplingResonantPhaseThreePairedRuns
import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

set_option maxHeartbeats 2200000

private theorem phaseSixSignedDrop_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem phaseSixSignedDrop_affine (n a u x v s k : ℕ) (hs : 2 ^ n * u = s)
    (ha : shortcutStep^[n] a = x) (hv : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + s * k) = x + v * k := by
  rw [← hs, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hv]

private theorem phaseSixSignedDrop_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d u v y : ℕ} (hd : d = 3 ∨ d = 4) (hv : Odd v)
    (hshape : 729 * u = 1 + 8 * v) (hy : 9 * u + 7 = 16 * y) :
    (P (2 ^ d * u) ↔ P y) ∧ (P (9 * (2 ^ d * u) - 1) ↔ P (243 * y - 106)) := by
  let j := u / 16
  have hu : u = 1 + 16 * j := by omega
  have hY : y = 1 + 9 * j := by omega
  have hpos : 0 < u := by omega
  have hlo := phaseSixSignedDrop_affine 4 1 1 1 9 16 j (by decide) (by decide) (by decide)
  rw [← hu, ← hY] at hlo
  have hstep : shortcutStep v = 243 * y - 106 := by
    have hv2 := Nat.odd_iff.mp hv
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
    omega
  have hphase : 6 = d + 2 ∨ 6 = d + 3 := by omega
  have hupper := triplingUpperHalving_upperLabel hp hpos (by decide : 2 ≤ 3) hphase
    (show 3 ^ 6 * u = 1 + 2 ^ 3 * v from hshape)
  exact ⟨(phaseSixSignedDrop_label hp (shortcutFork_halvings d u)).trans (phaseSixSignedDrop_label hp hlo),
    hupper.trans (by rw [← hstep]; exact hp v)⟩

/-- The signed reference at minus 106 reaches minus one in thirteen steps.
After that replay the upper arm shares the cofactor of a base divided by 64. -/
theorem triplingAgreement_of_phaseSixMinusOneDropPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : 0 < w) (hprice : 64 * (4 * (128 * w) - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (8192 * w) ↔ P (243 * (8192 * w) - 106) := by
  let j := w - 1
  have hwj : w = 1 + j := by dsimp [j]; omega
  have hR := phaseSixSignedDrop_affine 13 1990550 243 19682 19683 1990656 j
    (by decide) (by decide) (by decide)
  have hRseed : 1990550 + 1990656 * j = 243 * (8192 * w) - 106 := by rw [hwj]; omega
  have hRend : 19682 + 19683 * j = 3 ^ 9 * w - 1 := by rw [hwj]; norm_num; omega
  rw [hRseed, hRend] at hR
  have hC := adaptive_odd_shift 7 (9 * w) (by positivity : 0 < 9 * w)
  rw [show 2 ^ 7 * (9 * w) = 9 * (128 * w) by ring,
    show 3 ^ 7 * (9 * w) = 3 ^ 9 * w by ring] at hC
  have hL : shortcutStep^[6] (8192 * w) = 128 * w := by
    rw [show 8192 * w = 2 ^ 6 * (128 * w) by ring]
    exact shortcutFork_halvings 6 _
  exact (phaseSixSignedDrop_label hp hL).trans
    ((triplingAgreement_of_pairInInitialInterval64 hp hW (by positivity) hprice hbelow).trans
      ((phaseSixSignedDrop_label hp hC).trans (phaseSixSignedDrop_label hp hR).symm))

def TriplingPhaseSixMinusOneDropCovered (b : ℕ) : Prop :=
  ∃ d u v w : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧ 729 * u = 1 + 8 * v ∧ Odd v ∧
    9 * u + 7 = 16 * (8192 * w)

theorem triplingAgreement_of_phaseSixMinusOneDropCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseSixMinusOneDropCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, v, w, rfl, hd, hshape, hv, hy⟩ := h
  have hw : 0 < w := by omega
  have hsize : 64 * (4 * (128 * w) - 1) < 8 * u := by omega
  have hbase : 8 * u ≤ 2 ^ d * u := by
    change 2 ^ 3 * u ≤ 2 ^ d * u
    exact Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hl, hr⟩ := phaseSixSignedDrop_labels hp hd hv hshape hy
  have hprice := hsize.trans_le (hbase.trans ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  exact hl.trans ((triplingAgreement_of_phaseSixMinusOneDropPrice hp hW hw hprice hbelow).trans hr.symm)

private theorem phaseSixShortShift_helperOne {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (j : ℕ) :
    W (1187839 + 1327104 * j) = 1187839 + 1327104 * j := by
  let c := 1187839 + 1327104 * j
  have h16 : c % 16384 = 8191 := by dsimp [c]; omega
  have h13 : c % 8192 ≠ 2031 := by dsimp [c]; omega
  have h81 : c % 81 = 55 := by dsimp [c]; omega
  have avoid {m a : ℕ} (hm : 16384 ∣ m) (ha : a % 16384 ≠ 8191) : c % m ≠ a := by
    intro he
    apply ha
    rw [← he, Nat.mod_mod_of_dvd c hm, h16]
  have avoidT {a : ℕ} (ha : a % 81 ≠ 55) : c % 4782969 ≠ a := by
    intro he
    apply ha
    rw [← he, Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969), h81]
  have hcore : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, show c % 16 ≠ 1 by dsimp [c]; omega,
      avoidT (a := 1) (by decide), avoidT (a := 4782952) (by decide),
      avoid (m := 1099511627776) (a := 1099511627759) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 1099511627768) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 1099511627775) (by decide) (by decide),
      avoid (m := 1099511627776) (a := 0) (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hcore (Or.inl (by dsimp [c]; omega))
    (avoid (m := 262144) (a := 194543) (by decide) (by decide)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem phaseSixShortShift_helperTwo {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (j : ℕ) :
    W (12670282 + 14155776 * j) = 12670282 + 14155776 * j := by
  let c := 12670282 + 14155776 * j
  have h27 : c % 27 = 19 := by dsimp [c]; omega
  have avoid {a : ℕ} (ha : a % 27 ≠ 19) : c % 243 ≠ a := by
    intro he
    apply ha
    rw [← he, Nat.mod_mod_of_dvd c (by decide : 27 ∣ 243), h27]
  exact triplingEvenHelper_weight_of_residues hW (by omega) (by omega)
    (by omega) (avoid (a := 1) (by decide)) (avoid (a := 226) (by decide))

/-- One bit before the minus-one landing, two protected contacts change the
upper endpoint by two and expose its ordinary visitor. -/
theorem triplingAgreement_of_phaseSixShortShiftPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ} (j : ℕ)
    (hprice₁ : W (1187839 + 1327104 * j) < W b) (hprice₂ : W (12670282 + 14155776 * j) < W b)
    (hprice : 64 * (148479 + 165888 * j) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (593920 + 663552 * j) ↔ P (243 * (593920 + 663552 * j) - 106) := by
  let w := 145 + 162 * j
  let c₁ := 1187839 + 1327104 * j
  let c₂ := 12670282 + 14155776 * j
  let n := 148479 + 165888 * j
  have hpay₁ := hbelow c₁ (by dsimp [c₁]; omega) (by dsimp [c₁]; omega) hprice₁
  have hpay₂ := hbelow c₂ (by dsimp [c₂]; omega) (by dsimp [c₂]; omega) hprice₂
  have hU := phaseSixSignedDrop_affine 13 144322454 19683 4281050 4782969 161243136 j
    (by decide) (by decide) (by decide)
  have hA := phaseSixSignedDrop_affine 14 10690550 729 4281050 4782969 11943936 j
    (by decide) (by decide) (by decide)
  have hB := phaseSixSignedDrop_affine 14 1187839 81 115588417 129140163 1327104 j
    (by decide) (by decide) (by decide)
  have hC := phaseSixSignedDrop_affine 19 12670282 27 115588417 129140163 14155776 j
    (by decide) (by decide) (by decide)
  have hD := phaseSixSignedDrop_affine 19 114032537 243 4281052 4782969 127401984 j
    (by decide) (by decide) (by decide)
  rw [show 144322454 + 161243136 * j = 243 * (593920 + 663552 * j) - 106 by omega] at hU
  rw [show 10690550 + 11943936 * j = 9 * c₁ - 1 by dsimp [c₁]; omega] at hA
  rw [show 114032537 + 127401984 * j = 9 * c₂ - 1 by dsimp [c₂]; omega] at hD
  have hvisit := adaptive_odd_shift 10 w (by dsimp [w]; omega : 0 < w)
  rw [show 2 ^ 10 * w - 1 = n by dsimp [w, n]; omega,
    show 3 ^ 10 * w - 1 = 2 ^ 1 * (4281052 + 4782969 * j) by dsimp [w]; omega] at hvisit
  have hlast := (phaseSixSignedDrop_label hp hvisit).trans
    (phaseSixSignedDrop_label hp (shortcutFork_halvings 1 (4281052 + 4782969 * j)))
  have hR := (phaseSixSignedDrop_label hp hU).trans ((phaseSixSignedDrop_label hp hA).symm.trans
    (hpay₁.symm.trans ((phaseSixSignedDrop_label hp hB).trans ((phaseSixSignedDrop_label hp hC).symm.trans
      (hpay₂.trans ((phaseSixSignedDrop_label hp hD).trans hlast.symm))))))
  have hL : shortcutStep^[12] (593920 + 663552 * j) = w := by
    rw [show 593920 + 663552 * j = 2 ^ 12 * w by dsimp [w]; omega]
    exact shortcutFork_halvings 12 w
  have hsmall : 64 * w < W b := by
    have hle : 64 * w ≤ 64 * n := by dsimp [w, n]; omega
    exact hle.trans_lt hprice
  have hw := TriplingInitialInterval64.initial_interval hp hW hbelow (by dsimp [w]; omega : 0 < w) hsmall
  have hn := TriplingInitialInterval64.initial_interval hp hW hbelow (by dsimp [n]; omega : 0 < n) hprice
  exact (phaseSixSignedDrop_label hp hL).trans (hw.trans (hn.symm.trans hR.symm))

def TriplingPhaseSixShortShiftCovered (b : ℕ) : Prop := ∃ j : ℕ, b = 16893712 + 18874368 * j

theorem triplingAgreement_of_phaseSixShortShiftCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseSixShortShiftCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨j, rfl⟩ := h
  let b := 16893712 + 18874368 * j
  let u := 1055857 + 1179648 * j
  let v := 96214969 + 107495424 * j
  have hb : b = 2 ^ 4 * u := by dsimp [b, u]; omega
  have hsv : 729 * u = 1 + 8 * v := by dsimp [u, v]; omega
  have hv : Odd v := Nat.odd_iff.mpr (by dsimp [v]; omega)
  have hy : 9 * u + 7 = 16 * (593920 + 663552 * j) := by dsimp [u]; omega
  obtain ⟨hl, hr⟩ := phaseSixSignedDrop_labels hp (d := 4) (u := u) (Or.inr rfl) hv hsv hy
  rw [← hb] at hl hr
  have hWb := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hcost₁ : W (1187839 + 1327104 * j) < W b := by
    rw [phaseSixShortShift_helperOne hW j]
    exact (show 1187839 + 1327104 * j < b by dsimp [b]; omega).trans_le hWb
  have hcost₂ : W (12670282 + 14155776 * j) < W b := by
    rw [phaseSixShortShift_helperTwo hW j]
    exact (show 12670282 + 14155776 * j < b by dsimp [b]; omega).trans_le hWb
  have hprice : 64 * (148479 + 165888 * j) < W b :=
    (show 64 * (148479 + 165888 * j) < b by dsimp [b]; omega).trans_le hWb
  exact hl.trans ((triplingAgreement_of_phaseSixShortShiftPrice hp hW j hcost₁ hcost₂ hprice hbelow).trans hr.symm)

#print axioms triplingAgreement_of_phaseSixMinusOneDropPrice
#print axioms triplingAgreement_of_phaseSixMinusOneDropCovered
#print axioms triplingAgreement_of_phaseSixShortShiftPrice
#print axioms triplingAgreement_of_phaseSixShortShiftCovered

end CollatzConjecture
