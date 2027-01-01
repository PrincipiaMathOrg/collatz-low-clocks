import Collatz.Community.Ledger.OneFamilyTernaryGateReturn

/-! # Three one-gate cross certificates at gate clock 29 (classes mod 3^16)

Findings n-9f348acc42. For each class `k = a₀ + 3^16 t` of the (2;1,4) family parent
`B = 10 + 144 k` there is a single smaller family parent `c = 10 + 144 (j₀ + 2^25 t)` with
`T^4 B = T^29 (9 c - 1)` and `T^29 c = T^4 (9 B - 1)` as affine forms in `t`, so `Q P c` gives
`Q P B`. Each certificate is checked by `OneFamilyTernaryGateReturn.run` (`decide +kernel`), and
`step_of_cert` turns it into `OneFamilyBoundedRank.Step P (a₀ + 3^16 t)` for every `t` and every
shortcut-invariant `P`. No label and no price: the gate parent is in the family and below `B`
(`j₀ < a₀`, `2^25 ≤ 3^16`).

| class `a₀` | gate `j₀` |
|---|---|
| 15986735 | 12461479 |
| 35752841 | 27868935 |
| 29384297 | 22904727 |
-/

namespace CollatzConjecture.OneFamilyCrossCert29

open CollatzConjecture OneFamilyBoundedRank OneFamilyTernaryGateReturn

/-- The certificate shape: `fwd 4`, `back 29` from the gate's upper arm, `down` the gate,
`fwd 29` from the gate parent, `back 4` from `9 B - 1`. -/
def cert (a0 j0 : ℕ) : List Move :=
  [.fwd 4 (2 + 27 * a0, 27 * 3 ^ 16), .back 29 (gateHi (j0, 2 ^ 25)), .down (j0, 2 ^ 25),
   .fwd 29 (152 + 2187 * a0, 2187 * 3 ^ 16), .back 4 (gateHi (a0, 3 ^ 16))]

theorem certA_ok : run (15986735, 3 ^ 16) (cert 15986735 12461479) (gateLo (15986735, 3 ^ 16)) =
    some (gateHi (15986735, 3 ^ 16)) := by
  decide +kernel

/-- `Step` on the class `k ≡ 15986735 (mod 3^16)`, from the gate `c = 10 + 144 (12461479 + 2^25 t)`. -/
theorem stepA {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (15986735 + 3 ^ 16 * t) :=
  step_of_cert hp (15986735, 3 ^ 16) (cert 15986735 12461479) certA_ok t

/-- The same, for every `k` in the class. -/
theorem stepA_mod {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hk : k % 3 ^ 16 = 15986735) : Step P k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 15986735 + 3 ^ 16 * t := ⟨k / 3 ^ 16, by norm_num at hk ⊢; omega⟩
  exact stepA hp t

theorem certB_ok : run (35752841, 3 ^ 16) (cert 35752841 27868935) (gateLo (35752841, 3 ^ 16)) =
    some (gateHi (35752841, 3 ^ 16)) := by
  decide +kernel

/-- `Step` on the class `k ≡ 35752841 (mod 3^16)`, from the gate `c = 10 + 144 (27868935 + 2^25 t)`. -/
theorem stepB {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (35752841 + 3 ^ 16 * t) :=
  step_of_cert hp (35752841, 3 ^ 16) (cert 35752841 27868935) certB_ok t

/-- The same, for every `k` in the class. -/
theorem stepB_mod {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hk : k % 3 ^ 16 = 35752841) : Step P k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 35752841 + 3 ^ 16 * t := ⟨k / 3 ^ 16, by norm_num at hk ⊢; omega⟩
  exact stepB hp t

theorem certC_ok : run (29384297, 3 ^ 16) (cert 29384297 22904727) (gateLo (29384297, 3 ^ 16)) =
    some (gateHi (29384297, 3 ^ 16)) := by
  decide +kernel

/-- `Step` on the class `k ≡ 29384297 (mod 3^16)`, from the gate `c = 10 + 144 (22904727 + 2^25 t)`. -/
theorem stepC {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Step P (29384297 + 3 ^ 16 * t) :=
  step_of_cert hp (29384297, 3 ^ 16) (cert 29384297 22904727) certC_ok t

/-- The same, for every `k` in the class. -/
theorem stepC_mod {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hk : k % 3 ^ 16 = 29384297) : Step P k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 29384297 + 3 ^ 16 * t := ⟨k / 3 ^ 16, by norm_num at hk ⊢; omega⟩
  exact stepC hp t

/-- The three classes together. -/
theorem step_cross29 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hk : k % 3 ^ 16 = 15986735 ∨ k % 3 ^ 16 = 35752841 ∨ k % 3 ^ 16 = 29384297) : Step P k := by
  rcases hk with h | h | h
  · exact stepA_mod hp k h
  · exact stepB_mod hp k h
  · exact stepC_mod hp k h

#print axioms stepA
#print axioms stepB
#print axioms stepC
#print axioms step_cross29

end CollatzConjecture.OneFamilyCrossCert29
