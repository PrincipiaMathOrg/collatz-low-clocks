import Collatz.Community.Ledger.ThreeRow224Height20

/-! Row 224, own height 21, every shell `V ≥ 11` (`2^11 ∣ 3^11 n + 1`), at the original Three rank.
`B = 20 + 2^23 n`. Bottom helpers below `B`: `X = 43 + 3·2^20 n`, `Y = 24210091 + 2^12 3^12 m`,
`Z = 1162084402 + 2^16 3^13 m`, and `B - 9`.
Chain: `B ~ X` (forced runs), `X ~ 9X-1`, `9X-1 ~ 9Z-1`, `Z ~ 9Z-1`, `Z ~ 9Y-1`, `Y ~ 9Y-1`, `Y ~ B-9`,
`B-9 ~ 9(B-9)-1`, `9(B-9)-1 ~ 9B-1`.

Connection to Collatz: this is a partial step result, not a proof of the conjecture. Under the sparse Below it settles the callback `P B <-> P (9B-1)` for row 224 at height 21 in every shell `V >= 11`, a step of the `noDivergentOrbit` / `noNontrivialCycle` chain; it does not settle the other heights or shells. -/

namespace CollatzConjecture.ThreeRow224J21Tail
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
open CollatzConjecture.ThreeRow224Height20 (buy form_run)

theorem rB : shortcutStep^[34] 1719664660 = 4308878 ∧ oddc 34 1719664660 = 16 := by decide +kernel
theorem rU : shortcutStep^[34] 15476981939 = 9423511811 ∧ oddc 34 15476981939 = 21 := by decide +kernel
theorem rX : shortcutStep^[31] 644874283 = 4308878 ∧ oddc 31 644874283 = 15 := by decide +kernel
theorem rXU : shortcutStep^[31] 5803868546 = 3141170741 ∧ oddc 31 5803868546 = 19 := by decide +kernel
theorem rY : shortcutStep^[12] 24210091 = 12926630 ∧ oddc 12 24210091 = 7 := by decide +kernel
theorem rYU : shortcutStep^[12] 217890818 = 38779886 ∧ oddc 12 217890818 = 6 := by decide +kernel
theorem rZ : shortcutStep^[16] 1162084402 = 38779886 ∧ oddc 16 1162084402 = 7 := by decide +kernel
theorem rZU : shortcutStep^[16] 10458759617 = 3141170741 ∧ oddc 16 10458759617 = 9 := by decide +kernel
theorem rH : shortcutStep^[34] 1719664651 = 12926630 ∧ oddc 34 1719664651 = 17 := by decide +kernel
theorem rHU : shortcutStep^[34] 15476981858 = 9423511811 ∧ oddc 34 15476981858 = 21 := by decide +kernel

theorem r205 : ∀ r, r < 2048 → (177147*r+1) % 2048 = 0 → r = 205 := by intro r h1 h2; omega

theorem cls (k n : ℕ) (h : 56 + 72*k = 2^21*n) (hs : 2^11 ∣ 3^11*n + 1) :
    ∃ m, 244 + 288*k = 1719664660 + 154618822656*m := by
  have e21 : (2:ℕ)^21 = 2097152 := by norm_num
  have e11 : (2:ℕ)^11 = 2048 := by norm_num
  have e10 : (3:ℕ)^11 = 177147 := by norm_num
  rw [e21] at h
  rw [e11, e10] at hs
  clear e21 e11 e10
  have hc : (177147*n + 1) % 2048 = 0 := Nat.mod_eq_zero_of_dvd hs
  clear hs
  have hr : (177147*(n % 2048) + 1) % 2048 = 0 := by clear h; omega
  have h2 : n % 2048 = 205 := r205 _ (Nat.mod_lt _ (by norm_num)) hr
  clear hr hc
  have e : (56 + 72*k) % 9 = 2 := by clear h h2; omega
  have h1 : (2097152*n) % 9 = 2 := by rw [← h]; exact e
  rw [Nat.mul_mod, show (2097152:ℕ) % 9 = 8 by norm_num] at h1
  have h9 : n % 9 = 7 := by clear h e h2; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 205 + 18432*m := ⟨n / 18432, by clear h e h1; omega⟩
  exact ⟨m, by subst hm; clear e h1 h9 h2; omega⟩

theorem nums (m : ℕ) :
    Bottom (1719664660 + 154618822656*m) ∧ Bottom (644874283 + 57982058496*m) ∧
    Bottom (24210091 + 2176782336*m) ∧ Bottom (1162084402 + 104485552128*m) ∧
    Bottom (1719664651 + 154618822656*m) := by
  unfold Bottom
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mods (m : ℕ) :
    (644874283 + 57982058496*m) % 9 = 1 ∧ (24210091 + 2176782336*m) % 9 = 1 ∧
    (1162084402 + 104485552128*m) % 9 = 1 ∧ (1719664651 + 154618822656*m) % 9 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem lts (m : ℕ) :
    644874283 + 57982058496*m < 1719664660 + 154618822656*m ∧
    24210091 + 2176782336*m < 1719664660 + 154618822656*m ∧
    1162084402 + 104485552128*m < 1719664660 + 154618822656*m ∧
    1719664651 + 154618822656*m < 1719664660 + 154618822656*m := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem nines (m : ℕ) :
    9*(644874283 + 57982058496*m) - 1 = 5803868546 + 521838526464*m ∧
    9*(24210091 + 2176782336*m) - 1 = 217890818 + 19591041024*m ∧
    9*(1162084402 + 104485552128*m) - 1 = 10458759617 + 940369969152*m ∧
    9*(1719664651 + 154618822656*m) - 1 = 15476981858 + 1391569403904*m ∧
    9*(1719664660 + 154618822656*m) - 1 = 15476981939 + 1391569403904*m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem q224_j21_tail {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ)
    (h : 56 + 72*k = 2^21*n) (hs : 2^11 ∣ 3^11*n + 1)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  obtain ⟨m, hB⟩ := cls k n h hs
  rw [hB] at below ⊢
  obtain ⟨bB, bX0, bY0, bZ0, bH0⟩ := nums m
  obtain ⟨mX, mY, mZ, mH⟩ := mods m
  obtain ⟨lX, lY, lZ, lH⟩ := lts m
  obtain ⟨nX, nY, nZ, nH, nB⟩ := nines m
  have bX := buy _ _ bB bX0 mX lX below
  have bY := buy _ _ bB bY0 mY lY below
  have bZ := buy _ _ bB bZ0 mZ lZ below
  have bH := buy _ _ bB bH0 mH lH below
  rw [nX] at bX
  rw [nY] at bY
  rw [nZ] at bZ
  rw [nH] at bH
  rw [nB]
  have aB := form_run hp 1719664660 34 16 4308878 2 154618822656 (3^18) m rB.1 rB.2 (by norm_num) rfl
  have aU := form_run hp 15476981939 34 21 9423511811 4 1391569403904 (3^25) m rU.1 rU.2 (by norm_num) rfl
  have aX := form_run hp 644874283 31 15 4308878 3 57982058496 (3^18) m rX.1 rX.2 (by norm_num) rfl
  have aXU := form_run hp 5803868546 31 19 3141170741 5 521838526464 (3^24) m rXU.1 rXU.2 (by norm_num) rfl
  have aY := form_run hp 24210091 12 7 12926630 12 2176782336 (3^19) m rY.1 rY.2 (by norm_num) rfl
  have aYU := form_run hp 217890818 12 6 38779886 14 19591041024 (3^20) m rYU.1 rYU.2 (by norm_num) rfl
  have aZ := form_run hp 1162084402 16 7 38779886 13 104485552128 (3^20) m rZ.1 rZ.2 (by norm_num) rfl
  have aZU := form_run hp 10458759617 16 9 3141170741 15 940369969152 (3^24) m rZU.1 rZU.2 (by norm_num) rfl
  have aH := form_run hp 1719664651 34 17 12926630 2 154618822656 (3^19) m rH.1 rH.2 (by norm_num) rfl
  have aHU := form_run hp 15476981858 34 21 9423511811 4 1391569403904 (3^25) m rHU.1 rHU.2 (by norm_num) rfl
  exact aB.trans (aX.symm.trans (bX.trans (aXU.trans (aZU.symm.trans (bZ.symm.trans (aZ.trans
    (aYU.symm.trans (bY.symm.trans (aY.trans (aH.symm.trans (bH.trans (aHU.trans aU.symm))))))))))))

end CollatzConjecture.ThreeRow224J21Tail
