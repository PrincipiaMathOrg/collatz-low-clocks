import Collatz.Ledger.TriplingClockThirteenShellThirtyNineSecondRun

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1000000

def triplingShellThirtyNine_fiveCofactor (j : ℕ) : ℕ := 1926525745 + 2 ^ 33 * j

def triplingShellThirtyNine_fiveTerminal (j : ℕ) : ℕ := 441723152991292010345 + (2 * 3 ^ 44) * j

def TriplingShellThirtyNineFiveTerminalCovered (k : ℕ) : Prop :=
  k % 8 = 1 ∨ k % 16 = 3 ∨ k % 16 = 13 ∨ k % 64 = 15

private def shellFiveRight (j : ℕ) : ℕ := 662584729486938015517 + 3 ^ 45 * j

private theorem shellFive_label {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a b k : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shellFive_terminalVisit {k h r seed slope : ℕ}
    (hmod : k % 2 ^ h = r) (hr : 0 < r) (hseed : shortcutStep^[h] (9 * r - 1) = seed)
    (hslope : shortcutSlope h (9 * r - 1) * 9 = slope)
    (hpos : 0 < seed) (hsize : seed ≤ 2 * r) (hstride : slope ≤ 2 * 2 ^ h) :
    ∃ a, 0 < a ∧ a ≤ 2 * k ∧ shortcutStep^[h] (9 * k - 1) = a := by
  let i := k / 2 ^ h
  have hk : k = r + 2 ^ h * i := by rw [← hmod]; exact (Nat.mod_add_div k _).symm
  have hx : 9 * k - 1 = (9 * r - 1) + 2 ^ h * (9 * i) := by
    have he : 9 * k = 9 * r + 2 ^ h * (9 * i) := by rw [hk]; ring
    omega
  refine ⟨seed + slope * i, by omega, ?_, ?_⟩
  · calc
      _ ≤ 2 * r + (2 * 2 ^ h) * i := Nat.add_le_add hsize (Nat.mul_le_mul_right _ hstride)
      _ = _ := by rw [hk]; ring
  · rw [hx, shortcutIterate_add_pow, hseed, ← mul_assoc, hslope]

/-- Four explicit short parity words turn the ineligible tripling terminal
into an ordinary donor at most twice the normalized cofactor. -/
theorem triplingShellThirtyNine_fiveTerminalVisit {k : ℕ} (hk : TriplingShellThirtyNineFiveTerminalCovered k) :
    ∃ h a : ℕ, 0 < a ∧ a ≤ 2 * k ∧ shortcutStep^[h] (9 * k - 1) = a := by
  rcases hk with h | h | h | h
  · exact ⟨3, shellFive_terminalVisit (h := 3) (seed := 1) (slope := 9) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨4, shellFive_terminalVisit (h := 4) (seed := 5) (slope := 27) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨4, shellFive_terminalVisit (h := 4) (seed := 22) (slope := 27) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨6, shellFive_terminalVisit (h := 6) (seed := 19) (slope := 81) h
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- The actual second even run at depth five fixes the shell cofactor. -/
theorem triplingShellThirtyNine_fiveCofactor_of_shape {u v : ℕ} (hu : 0 < u) (hv : Odd v)
    (hshape : 3 ^ 44 * u = 1 + 2 ^ 5 * v) (hbits : 2 ^ 28 ∣ 3 * v + 1) :
    ∃ j, u = triplingShellThirtyNine_fiveCofactor j := by
  obtain ⟨x, _, hx, _⟩ := triplingShellThirtyNine_secondEvenRunReplay hu hv
    (by decide : 5 ≤ 30) hshape hbits
  have hmod : 3 ^ 45 * u + 2 ^ 5 ≡ 3 [MOD 2 ^ 33] := by
    rw [← hx]
    have hm : 2 ^ 33 * x ≡ 0 [MOD 2 ^ 33] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [zero_add] using hm.add_right 3
  have hseed : 3 ^ 45 * 1926525745 + 2 ^ 5 ≡ 3 [MOD 2 ^ 33] := by decide +kernel
  have hcop : Nat.Coprime (2 ^ 33) (3 ^ 45) :=
    ((by decide : Nat.Coprime 2 3).pow_left 33).pow_right 45
  have hres :=
    (Nat.ModEq.add_right_cancel' (2 ^ 5) (hmod.trans hseed.symm)).cancel_left_of_coprime hcop
  change u % (2 ^ 33) = 1926525745 % (2 ^ 33) at hres
  rw [Nat.mod_eq_of_lt (by decide : 1926525745 < (2 : ℕ) ^ 33)] at hres
  refine ⟨u / 2 ^ 33, ?_⟩
  rw [triplingShellThirtyNine_fiveCofactor, ← hres]
  exact (Nat.mod_add_div u _).symm

private theorem shellFive_landings (j : ℕ) :
    let r := 2 ^ 37 * triplingShellThirtyNine_fiveCofactor j
    shortcutStep^[71] (243 * (4 * r) - 7) = 9 * triplingShellThirtyNine_fiveTerminal j - 1 ∧
    shortcutStep^[72] (243 * (4 * r) - 1) = shellFiveRight j := by
  dsimp only
  have hs : 243 * (4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j)) =
      257365851127234512814080 + 2 ^ 72 * (243 * j) := by
    unfold triplingShellThirtyNine_fiveCofactor
    ring
  constructor
  · rw [show 243 * (4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j)) - 7 =
        257365851127234512814073 + 2 ^ 71 * (486 * j) by
          rw [hs]; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[71] 257365851127234512814073 = 3975508376921628093104 by decide +kernel,
      show shortcutSlope 71 257365851127234512814073 = 3 ^ 41 by decide +kernel]
    unfold triplingShellThirtyNine_fiveTerminal
    clear hs
    omega
  · rw [show 243 * (4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j)) - 1 =
        257365851127234512814079 + 2 ^ 72 * (243 * j) by
          rw [hs]; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[72] 257365851127234512814079 = 662584729486938015517 by decide +kernel,
      show shortcutSlope 72 257365851127234512814079 = 3 ^ 40 by decide +kernel]
    unfold shellFiveRight
    ring

private theorem shellFive_prices (j : ℕ) :
    76 * triplingShellThirtyNine_fiveTerminal j < 2 ^ 44 * triplingShellThirtyNine_fiveCofactor j - 1 ∧
    38 * shellFiveRight j < 2 ^ 44 * triplingShellThirtyNine_fiveCofactor j - 1 := by
  have he : 2 ^ 44 * triplingShellThirtyNine_fiveCofactor j =
      33891799325397137489920 + 151115727451828646838272 * j := by
    unfold triplingShellThirtyNine_fiveCofactor
    ring
  rw [he]
  unfold triplingShellThirtyNine_fiveTerminal shellFiveRight
  clear he
  omega

/-- The retimed depth-five left endpoint and the exact second even right
run both reach the factor-38 interval at the original parent. -/
theorem triplingShellThirtyNine_of_fiveTerminal {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {B j : ℕ} (hb : 2 ^ 44 * triplingShellThirtyNine_fiveCofactor j - 1 ≤ W B)
    (hk : TriplingShellThirtyNineFiveTerminalCovered (triplingShellThirtyNine_fiveTerminal j))
    (hbelow : TriplingAgreementBelowWith W P B) :
    P (243 * (4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j)) - 7) ↔
      P (243 * (4 * (2 ^ 37 * triplingShellThirtyNine_fiveCofactor j)) - 1) := by
  obtain ⟨hl, hr⟩ := shellFive_landings j
  obtain ⟨h, a, ha, hsize, hterminal⟩ := triplingShellThirtyNine_fiveTerminalVisit hk
  obtain ⟨hleftPrice, hrightPrice⟩ := shellFive_prices j
  have haPrice : 38 * a < W B := by
    have hbound := Nat.mul_le_mul_left 38 hsize
    rw [← mul_assoc, show 38 * 2 = (76 : ℕ) by decide] at hbound
    exact hbound.trans_lt (hleftPrice.trans_le hb)
  have hx : 0 < shellFiveRight j := by unfold shellFiveRight; omega
  have left := (shellFive_label hp hl).trans ((shellFive_label hp hterminal).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow ha haPrice))
  have right := (shellFive_label hp hr).trans
    (TriplingInitialInterval38.initial_interval hp hW hbelow hx (hrightPrice.trans_le hb))
  exact left.trans right.symm

#print axioms triplingShellThirtyNine_fiveTerminalVisit
#print axioms triplingShellThirtyNine_fiveCofactor_of_shape
#print axioms triplingShellThirtyNine_of_fiveTerminal

end CollatzConjecture
