import Collatz.Community.Ledger.ThreeRow224Height20

/-! Row 224, own height 19, every shell `V ≥ 11` (`2^11 ∣ 3^10 n + 1`), at the original Three rank.
Two bottom helpers below `B = 20 + 2^21 n`: `X = 139 + 3·2^19 n` (91 mod 144) and `B - 9` (91 mod 144).
Chain: `B ~ 9X-1`, `X ~ B-9` (forced runs), `9(B-9)-1 ~ 9B-1`.

Connection to Collatz: this is a partial step result, not a proof of the conjecture. Under the sparse Below it settles the callback `P B <-> P (9B-1)` for row 224 at height 19 in every shell `V >= 11`, a step of the `noDivergentOrbit` / `noNontrivialCycle` chain; it does not settle the other heights or shells. -/

namespace CollatzConjecture.ThreeRow224J19Tail
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
open CollatzConjecture.ThreeRow224Height20 (buy form_run)

theorem rB : shortcutStep^[32] 22764584980 = 76053413 ∧ oddc 32 22764584980 = 15 := by decide +kernel
theorem rU : shortcutStep^[32] 204881264819 = 166328809856 ∧ oddc 32 204881264819 = 20 := by decide +kernel
theorem rH : shortcutStep^[32] 22764584971 = 228160235 ∧ oddc 32 22764584971 = 16 := by decide +kernel
theorem rHU : shortcutStep^[32] 204881264738 = 166328809856 ∧ oddc 32 204881264738 = 20 := by decide +kernel
theorem rX : shortcutStep^[30] 17073438859 = 228160235 ∧ oddc 30 17073438859 = 15 := by decide +kernel
theorem rXU : shortcutStep^[30] 153660949730 = 76053413 ∧ oddc 30 153660949730 = 12 := by decide +kernel

theorem r615 : ∀ r, r < 2048 → (59049*r+1) % 2048 = 0 → r = 615 := by intro r h1 h2; omega

theorem cls (k n : ℕ) (h : 56 + 72*k = 2^19*n) (hs : 2^11 ∣ 3^10*n + 1) :
    ∃ m, 244 + 288*k = 22764584980 + 38654705664*m := by
  have e19 : (2:ℕ)^19 = 524288 := by norm_num
  have e11 : (2:ℕ)^11 = 2048 := by norm_num
  have e10 : (3:ℕ)^10 = 59049 := by norm_num
  rw [e19] at h
  rw [e11, e10] at hs
  clear e19 e11 e10
  have hc : (59049*n + 1) % 2048 = 0 := Nat.mod_eq_zero_of_dvd hs
  clear hs
  have hr : (59049*(n % 2048) + 1) % 2048 = 0 := by clear h; omega
  have h2 : n % 2048 = 615 := r615 _ (Nat.mod_lt _ (by norm_num)) hr
  clear hr hc
  have e : (56 + 72*k) % 9 = 2 := by clear h h2; omega
  have h1 : (524288*n) % 9 = 2 := by rw [← h]; exact e
  rw [Nat.mul_mod, show (524288:ℕ) % 9 = 2 by norm_num] at h1
  have h9 : n % 9 = 1 := by clear h e h2; omega
  obtain ⟨m, hm⟩ : ∃ m, n = 10855 + 18432*m := ⟨n / 18432, by clear h e h1; omega⟩
  exact ⟨m, by subst hm; clear e h1 h9 h2; omega⟩

theorem nums (m : ℕ) :
    Bottom (22764584980 + 38654705664*m) ∧ Bottom (17073438859 + 28991029248*m) ∧
    Bottom (22764584971 + 38654705664*m) := by
  unfold Bottom
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem mods (m : ℕ) :
    (17073438859 + 28991029248*m) % 9 = 1 ∧ (22764584971 + 38654705664*m) % 9 = 1 := by
  refine ⟨?_, ?_⟩ <;> omega

theorem lts (m : ℕ) :
    17073438859 + 28991029248*m < 22764584980 + 38654705664*m ∧
    22764584971 + 38654705664*m < 22764584980 + 38654705664*m := by
  refine ⟨?_, ?_⟩ <;> omega

theorem nines (m : ℕ) :
    9*(17073438859 + 28991029248*m) - 1 = 153660949730 + 260919263232*m ∧
    9*(22764584971 + 38654705664*m) - 1 = 204881264738 + 347892350976*m ∧
    9*(22764584980 + 38654705664*m) - 1 = 204881264819 + 347892350976*m := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem q224_j19_tail {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ)
    (h : 56 + 72*k = 2^19*n) (hs : 2^11 ∣ 3^10*n + 1)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  obtain ⟨m, hB⟩ := cls k n h hs
  rw [hB] at below ⊢
  obtain ⟨bB, bX0, bH0⟩ := nums m
  obtain ⟨mX, mH⟩ := mods m
  obtain ⟨lX, lH⟩ := lts m
  obtain ⟨nX, nH, nB⟩ := nines m
  have bX := buy _ _ bB bX0 mX lX below
  have bH := buy _ _ bB bH0 mH lH below
  rw [nX] at bX
  rw [nH] at bH
  rw [nB]
  have aB := form_run hp 22764584980 32 15 76053413 2 38654705664 (3^17) m rB.1 rB.2 (by norm_num) rfl
  have aU := form_run hp 204881264819 32 20 166328809856 4 347892350976 (3^24) m rU.1 rU.2 (by norm_num) rfl
  have aH := form_run hp 22764584971 32 16 228160235 2 38654705664 (3^18) m rH.1 rH.2 (by norm_num) rfl
  have aHU := form_run hp 204881264738 32 20 166328809856 4 347892350976 (3^24) m rHU.1 rHU.2 (by norm_num) rfl
  have aX := form_run hp 17073438859 30 15 228160235 3 28991029248 (3^18) m rX.1 rX.2 (by norm_num) rfl
  have aXU := form_run hp 153660949730 30 12 76053413 5 260919263232 (3^17) m rXU.1 rXU.2 (by norm_num) rfl
  exact aB.trans (aXU.symm.trans (bX.symm.trans (aX.trans (aH.symm.trans (bH.trans (aHU.trans aU.symm))))))

end CollatzConjecture.ThreeRow224J19Tail
