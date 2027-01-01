import Collatz.Community.Ledger.ThreeHeightSixFullRank

/-! # One external helper pays the row-224 cylinder `k ≡ 1551304 (mod 1594323)` (part lean-a01b862f4eab)

For every `n` put `B = 244 + 576*(1551304 + 1594323 n) = 893551348 + 918330048 n` (row 224,
`B = 244 + 288 k` with `k = 3102608 + 3188646 n`) and `H = 18805855483 + 19327352832 n`.

* The 59-letter route word of the task (`TriplingTowerForkRoute` letters
  `0003330000330003333033033 4 121222211222221111121121122120033`) is, letter by letter, the three
  orbit identities `T^25 H = B`, the gate `H ↦ 9H-1`, and `T^29 (9H-1) = T^4 (9B-1)
  = 4523603699 + 4649045868 n`. They are proved here directly as affine shortcut runs.
* Prices at `ThreeHeightSixRank.W`: `W H = 81 H` (row 303, `H ≡ 379 mod 1152`, `v₂(3H-1) = 4`, so
  `Cheap7`, not `Height6`, no Nine mark, and every lower rank keeps the residue price
  `residueRank_303` with multiplier 81) and `W B = 57·81·B` (row 224, `v₂(56+72k) = 3`,
  `v₂(B-20) = 5`, `k mod 12 ∈ {2,8}`). Since `H < 57 B`, the gate at `H` is a strictly cheaper
  comparison, so `TriplingAgreementBelowWith ThreeHeightSixRank.W P B` pays `P B ↔ P (9B-1)`.

`row224_cylinder` states this in the exact shape of the row-224 callback of
`ThreeHeightSixRank.residue_agreement_iff_remaining`. -/

namespace CollatzConjecture.Row224SingleHelper1551304
open Function TriplingNineStackedThree ThreeSourceNormalForms ThreeOriginalPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem affine_run (k a s j : ℕ) (hd : 2^k ∣ s) :
    shortcutStep^[k] (a+s*j) = shortcutStep^[k] a + shortcutSlope k a*(s/2^k)*j := by
  obtain ⟨z,hz⟩ := hd
  have he : s/2^k=z := by rw [hz,Nat.mul_comm,Nat.mul_div_cancel]; exact Nat.two_pow_pos k
  rw [he,show a+s*j=a+2^k*(z*j) by rw [hz]; ring,shortcutIterate_add_pow]
  ring

private theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-! ## Prices at the successor rank -/

/-- A row-303 helper with `b ≡ 379 (mod 1152)` and `v₂(3b-1) = 4` costs exactly `81 b`. -/
theorem w_row303 (b : ℕ) (hb : b % 1152 = 379) (hv : (3*b-1) % 32 = 16) :
    ThreeHeightSixRank.W b = 81*b := by
  have nine : ¬ ThreeHeightFourNineRank.Nine b := by
    intro h
    unfold ThreeHeightFourNineRank.Nine at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> omega
  have d7 : ¬ 2^7 ∣ 3*b-1 := by simp only [Nat.reducePow]; omega
  have d6 : ¬ 2^6 ∣ 3*b-1 := by simp only [Nat.reducePow]; omega
  have d12 : ¬ 2^12 ∣ 3*b-1 := by simp only [Nat.reducePow]; omega
  have d21 : ¬ 2^21 ∣ 3*b-1 := by simp only [Nat.reducePow]; omega
  have r91 : b % 144 = 91 := by omega
  have m82944 : b % 82944 ≠ 11035 := by omega
  have c303 : ThreeCompanionSevenRank.Cheap7 b := Or.inr (Or.inl ⟨r91, d7, m82944, nine⟩)
  have e1 : ThreeHeightSixRank.W b = ThreeCompanionSevenRank.W b := by
    unfold ThreeHeightSixRank.W; rw [if_pos]; exact ⟨c303, fun h => d6 h.2.1⟩
  have e2 : ThreeCompanionSevenRank.W b = ThreeDeepShiftRank.W b := by
    unfold ThreeCompanionSevenRank.W; rw [if_pos]; exact c303
  have e3 : ThreeDeepShiftRank.W b = ThreeAllRowsDropRank.W b := by
    unfold ThreeDeepShiftRank.W; rw [if_pos]; exact Or.inr (Or.inl ⟨r91, d7, m82944, nine⟩)
  have e4 : ThreeAllRowsDropRank.W b = ThreeHeightFourNineRank.W b := by
    unfold ThreeAllRowsDropRank.W; rw [if_pos]; exact Or.inr (Or.inl ⟨r91, d12, m82944, nine⟩)
  have e5 : ThreeHeightFourNineRank.W b = ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourNineRank.W; rw [if_pos]; exact Or.inr (Or.inl ⟨r91, d21, m82944, nine⟩)
  have e6 : ThreeHeightFourTransferRank.W b = ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W; rw [if_pos]; exact ⟨r91, d21, m82944⟩
  have e7 : ThreeSharedEndpointRank.W b = residueRank b := by
    unfold ThreeSharedEndpointRank.W
    rw [if_neg]
    · rw [if_neg]
      rintro ⟨h,_⟩; omega
    · rintro (h|⟨h,_⟩|⟨_,h⟩|⟨h,_⟩)
      · exact h (Or.inr (Or.inl r91))
      · omega
      · exact d21 h
      · omega
  rw [e1,e2,e3,e4,e5,e6,e7]
  obtain ⟨i, rfl⟩ : ∃ i, b = 91+144*i := ⟨b/144, by omega⟩
  rw [residueRank_303, if_neg]
  omega

/-- A row-224 caller with `v₂(56+72k) = 3`, `v₂(b-20) = 5` and `k mod 12 ≠ 9` costs `57·81·b`. -/
theorem w_row224 (b : ℕ) (hb : b % 288 = 244) (hk : (56+72*(b/288)) % 16 = 8)
    (h20 : (b-20) % 64 = 32) (h12 : (b/288) % 12 ≠ 9) :
    ThreeHeightSixRank.W b = 57*(81*b) := by
  have d8 : ¬ 2^8 ∣ 56+72*(b/288) := by simp only [Nat.reducePow]; omega
  have d13 : ¬ 2^13 ∣ 56+72*(b/288) := by simp only [Nat.reducePow]; omega
  have d21 : ¬ 2^21 ∣ b-20 := by simp only [Nat.reducePow]; omega
  have not6 : ¬ ThreeHeightSixGateCertificates.Height6 b := by
    rintro ⟨h,_⟩; omega
  have c224 : ThreeCompanionSevenRank.Cheap7 b := Or.inl ⟨hb, d8⟩
  have e1 : ThreeHeightSixRank.W b = ThreeCompanionSevenRank.W b := by
    unfold ThreeHeightSixRank.W; rw [if_pos]; exact ⟨c224, not6⟩
  have e2 : ThreeCompanionSevenRank.W b = ThreeDeepShiftRank.W b := by
    unfold ThreeCompanionSevenRank.W; rw [if_pos]; exact c224
  have e3 : ThreeDeepShiftRank.W b = ThreeAllRowsDropRank.W b := by
    unfold ThreeDeepShiftRank.W; rw [if_pos]; exact Or.inl ⟨hb, d8⟩
  have e4 : ThreeAllRowsDropRank.W b = ThreeHeightFourNineRank.W b := by
    unfold ThreeAllRowsDropRank.W; rw [if_pos]; exact Or.inl ⟨hb, d13⟩
  have e5 : ThreeHeightFourNineRank.W b = ThreeHeightFourTransferRank.W b := by
    unfold ThreeHeightFourNineRank.W; rw [if_pos]; exact Or.inl ⟨hb, d21⟩
  have e6 : ThreeHeightFourTransferRank.W b = 57*ThreeSharedEndpointRank.W b := by
    unfold ThreeHeightFourTransferRank.W; rw [if_neg]; rintro ⟨h,_⟩; omega
  have e7 : ThreeSharedEndpointRank.W b = residueRank b := by
    unfold ThreeSharedEndpointRank.W
    rw [if_neg]
    · rw [if_neg]
      rintro ⟨h,_⟩; omega
    · rintro (h|⟨_,h,_⟩|⟨h,_⟩|⟨h,_⟩)
      · exact h (Or.inl hb)
      · simp only [Nat.reducePow] at h; omega
      · omega
      · omega
  rw [e1,e2,e3,e4,e5,e6,e7]
  obtain ⟨k, rfl⟩ : ∃ k, b = 244+288*k := ⟨b/288, by omega⟩
  rw [residueRank_224, if_neg]
  omega

/-! ## The route identities -/

private theorem prefix_run (n : ℕ) :
    shortcutStep^[25] (18805855483+19327352832*n) = 893551348+918330048*n := by
  rw [affine_run 25 _ _ n (by decide +kernel),
    show shortcutStep^[25] 18805855483 = 893551348 by decide +kernel,
    show shortcutSlope 25 18805855483 * (19327352832/2^25) = 918330048 by decide +kernel]

private theorem upper_run (n : ℕ) :
    shortcutStep^[29] (169252699346+173946175488*n) = 4523603699+4649045868*n := by
  rw [affine_run 29 _ _ n (by decide +kernel),
    show shortcutStep^[29] 169252699346 = 4523603699 by decide +kernel,
    show shortcutSlope 29 169252699346 * (173946175488/2^29) = 4649045868 by decide +kernel]

private theorem lower_run (n : ℕ) :
    shortcutStep^[4] (8041962131+8264970432*n) = 4523603699+4649045868*n := by
  rw [affine_run 4 _ _ n (by decide +kernel),
    show shortcutStep^[4] 8041962131 = 4523603699 by decide +kernel,
    show shortcutSlope 4 8041962131 * (8264970432/2^4) = 4649045868 by decide +kernel]

/-! ## The payment -/

/-- The single external helper `H` pays `P B ↔ P (9B-1)` on the whole cylinder. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+576*(1551304+1594323*n))) :
    P (244+576*(1551304+1594323*n)) ↔ P (9*(244+576*(1551304+1594323*n))-1) := by
  have eB : 244+576*(1551304+1594323*n) = 893551348+918330048*n := by ring
  rw [eB] at below ⊢
  have price : ThreeHeightSixRank.W (18805855483+19327352832*n) <
      ThreeHeightSixRank.W (893551348+918330048*n) := by
    rw [w_row303 _ (by omega) (by omega), w_row224 _ (by omega) (by omega) (by omega) (by omega)]
    omega
  have gate := below (18805855483+19327352832*n) (by omega) (by omega) price
  rw [show 9*(18805855483+19327352832*n)-1 = 169252699346+173946175488*n by omega] at gate
  rw [show 9*(893551348+918330048*n)-1 = 8041962131+8264970432*n by omega]
  have l1 : P (18805855483+19327352832*n) ↔ P (893551348+918330048*n) := by
    rw [← prefix_run n]; exact transport inv 25 _
  have l2 : P (169252699346+173946175488*n) ↔ P (4523603699+4649045868*n) := by
    rw [← upper_run n]; exact transport inv 29 _
  have l3 : P (8041962131+8264970432*n) ↔ P (4523603699+4649045868*n) := by
    rw [← lower_run n]; exact transport inv 4 _
  exact l1.symm.trans (gate.trans (l2.trans l3.symm))

/-- The same in the shape of the row-224 callback of
`ThreeHeightSixRank.residue_agreement_iff_remaining`: the cylinder `k = 3102608 + 3188646 n` is inside
the callback's scope and is paid there. -/
theorem row224_cylinder {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    let k := 3102608+3188646*n
    ¬ 2^8 ∣ 56+72*k ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) := by
  dsimp only
  have e : 244+288*(3102608+3188646*n) = 244+576*(1551304+1594323*n) := by ring
  refine ⟨by simp only [Nat.reducePow]; omega, ?_⟩
  rw [e]
  exact paid inv n

#print axioms w_row303
#print axioms w_row224
#print axioms paid
#print axioms row224_cylinder
end CollatzConjecture.Row224SingleHelper1551304
