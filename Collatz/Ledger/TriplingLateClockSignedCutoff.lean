import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.TriplingUpperHalvingProfiles
import Collatz.Ledger.TriplingLateClockOddCharts
import Collatz.Ledger.TriplingLateClockOddTail
import Collatz.Ledger.TriplingLateClockShort
import Collatz.Ledger.TriplingScaledNegativeWindow
import Collatz.Ledger.TriplingLateClockEarlier
import Collatz.Ledger.TriplingLateClockEarlierCharts
import Collatz.Ledger.TriplingLateClockMinusTen
import Collatz.Ledger.TriplingLateClockMixed
import Collatz.Ledger.TriplingLateClockOffset
import Collatz.Ledger.TriplingLateClockPaired
import Collatz.Ledger.TriplingLateClockLinear

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

private theorem lateClockLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lateClockJoin {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (l r a A b B k : ℕ) (hbase : shortcutStep^[l] a = shortcutStep^[r] b)
    (hslope : shortcutSlope l a * A = shortcutSlope r b * B) :
    P (a + 2 ^ l * (A * k)) ↔ P (b + 2 ^ r * (B * k)) := by
  have hm : shortcutStep^[l] (a + 2 ^ l * (A * k)) = shortcutStep^[r] (b + 2 ^ r * (B * k)) := by
    rw [shortcutIterate_add_pow, shortcutIterate_add_pow, hbase]
    simp only [← mul_assoc, hslope]
  exact (lateClockLabel hp hm).trans (lateClockLabel hp (rfl :
    shortcutStep^[r] (b + 2 ^ r * (B * k)) = shortcutStep^[r] (b + 2 ^ r * (B * k)))).symm

private theorem lateClockPay {P : ℕ → Prop} {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b Y c : ℕ} (hc : 0 < c) (hc9 : c % 9 = 1) (hsize : c < 256 * Y) (hprice : 2 ^ 28 * Y ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (9 * c - 1) := by
  have hsmall : 1048576 * c < b := calc
    _ < 1048576 * (256 * Y) := Nat.mul_lt_mul_of_pos_left hsize (by decide)
    _ = 2 ^ 28 * Y := by ring
    _ ≤ _ := hprice
  exact hbelow c hc hc9
    ((hW.2.1 c).trans_lt (hsmall.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem lateClockFour {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (j : ℕ) (hprice : 2 ^ 28 * (2860 + 2916 * j) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + (2860 + 2916 * j)) ↔ P (2860 + 2916 * j) := by
  let Y := 2860 + 2916 * j
  let c₁ := 847 + 864 * j
  let c₂ := 60985 + 62208 * j
  let c₃ := 72280 + 73728 * j
  change 2 ^ 28 * Y ≤ b at hprice
  change P (1 + Y) ↔ P Y
  have h₁ := lateClockPay hW (Y := Y) (c := c₁) (by dsimp [c₁]; omega) (by dsimp [c₁]; omega)
    (by dsimp [c₁, Y]; omega) hprice hbelow
  have h₂ := lateClockPay hW (Y := Y) (c := c₂) (by dsimp [c₂]; omega) (by dsimp [c₂]; omega)
    (by dsimp [c₂, Y]; omega) hprice hbelow
  have h₃ := lateClockPay hW (Y := Y) (c := c₃) (by dsimp [c₃]; omega) (by dsimp [c₃]; omega)
    (by dsimp [c₃, Y]; omega) hprice hbelow
  have hentry : P (1 + Y) ↔ P c₁ := by
    rw [show 1 + Y = 2861 + 2 ^ 0 * (2916 * j) by dsimp [Y]; omega,
      show c₁ = 847 + 2 ^ 3 * (108 * j) by dsimp [c₁]; omega]
    exact lateClockJoin hp 0 3 2861 2916 847 108 j (by decide) (by decide)
  have hfirst : P (9 * c₁ - 1) ↔ P (9 * c₂ - 1) := by
    rw [show 9 * c₁ - 1 = 7622 + 2 ^ 5 * (243 * j) by dsimp [c₁]; omega,
      show 9 * c₂ - 1 = 548864 + 2 ^ 8 * (2187 * j) by dsimp [c₂]; omega]
    exact lateClockJoin hp 5 8 7622 243 548864 2187 j (by decide) (by decide)
  have hsecond : P c₂ ↔ P (9 * c₃ - 1) := by
    rw [show c₂ = 60985 + 2 ^ 7 * (486 * j) by dsimp [c₂]; omega,
      show 9 * c₃ - 1 = 650519 + 2 ^ 12 * (162 * j) by dsimp [c₃]; omega]
    exact lateClockJoin hp 7 12 60985 486 650519 162 j (by decide) (by decide)
  have hexit : P c₃ ↔ P Y := by
    rw [show c₃ = 72280 + 2 ^ 12 * (18 * j) by dsimp [c₃]; omega,
      show Y = 2860 + 2 ^ 1 * (1458 * j) by dsimp [Y]; omega]
    exact lateClockJoin hp 12 1 72280 18 2860 1458 j (by decide) (by decide)
  exact hentry.trans (h₁.trans (hfirst.trans (h₂.symm.trans (hsecond.trans (h₃.symm.trans hexit)))))

private theorem lateClockTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (j : ℕ) (hprice : 2 ^ 28 * (1402 + 2916 * j) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + (1402 + 2916 * j)) ↔ P (1402 + 2916 * j) := by
  let Y := 1402 + 2916 * j
  let c₁ := 4429 + 9216 * j
  let c₂ := 44857 + 93312 * j
  let c₃ := 22429 + 46656 * j
  let c₄ := 159508 + 331776 * j
  change 2 ^ 28 * Y ≤ b at hprice
  change P (1 + Y) ↔ P Y
  have h₁ := lateClockPay hW (Y := Y) (c := c₁) (by dsimp [c₁]; omega) (by dsimp [c₁]; omega)
    (by dsimp [c₁, Y]; omega) hprice hbelow
  have h₂ := lateClockPay hW (Y := Y) (c := c₂) (by dsimp [c₂]; omega) (by dsimp [c₂]; omega)
    (by dsimp [c₂, Y]; omega) hprice hbelow
  have h₃ := lateClockPay hW (Y := Y) (c := c₃) (by dsimp [c₃]; omega) (by dsimp [c₃]; omega)
    (by dsimp [c₃, Y]; omega) hprice hbelow
  have h₄ := lateClockPay hW (Y := Y) (c := c₄) (by dsimp [c₄]; omega) (by dsimp [c₄]; omega)
    (by dsimp [c₄, Y]; omega) hprice hbelow
  have hentry : P (1 + Y) ↔ P c₁ := by
    rw [show 1 + Y = 1403 + 2 ^ 0 * (2916 * j) by dsimp [Y]; omega,
      show c₁ = 4429 + 2 ^ 8 * (36 * j) by dsimp [c₁]; omega]
    exact lateClockJoin hp 0 8 1403 2916 4429 36 j (by decide) (by decide)
  have hfirst : P (9 * c₁ - 1) ↔ P (9 * c₂ - 1) := by
    rw [show 9 * c₁ - 1 = 39860 + 2 ^ 9 * (162 * j) by dsimp [c₁]; omega,
      show 9 * c₂ - 1 = 403712 + 2 ^ 6 * (13122 * j) by dsimp [c₂]; omega]
    exact lateClockJoin hp 9 6 39860 162 403712 13122 j (by decide) (by decide)
  have hsecond : P c₂ ↔ P (9 * c₃ - 1) := by
    rw [show c₂ = 44857 + 2 ^ 5 * (2916 * j) by dsimp [c₂]; omega,
      show 9 * c₃ - 1 = 201860 + 2 ^ 4 * (26244 * j) by dsimp [c₃]; omega]
    exact lateClockJoin hp 5 4 44857 2916 201860 26244 j (by decide) (by decide)
  have hthird : P c₃ ↔ P (9 * c₄ - 1) := by
    rw [show c₃ = 22429 + 2 ^ 5 * (1458 * j) by dsimp [c₃]; omega,
      show 9 * c₄ - 1 = 1435571 + 2 ^ 11 * (1458 * j) by dsimp [c₄]; omega]
    exact lateClockJoin hp 5 11 22429 1458 1435571 1458 j (by decide) (by decide)
  have hexit : P c₄ ↔ P Y := by
    rw [show c₄ = 159508 + 2 ^ 10 * (324 * j) by dsimp [c₄]; omega,
      show Y = 1402 + 2 ^ 0 * (2916 * j) by dsimp [Y]; omega]
    exact lateClockJoin hp 10 0 159508 324 1402 2916 j (by decide) (by decide)
  exact hentry.trans (h₁.trans (hfirst.trans (h₂.symm.trans
    (hsecond.trans (h₃.symm.trans (hthird.trans (h₄.symm.trans hexit)))))))

/-- For an even normalized cofactor, the two exact signed paths pay
all their comparisons at the full cap. -/
theorem triplingLateClockSigned_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b Y : ℕ} (hY : 2 ∣ Y) (hres : Y % 729 = 673) (hprice : 2 ^ 28 * Y ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + Y) ↔ P Y := by
  let q := Y / 729
  have hq : Y = 673 + 729 * q := by dsimp [q]; have := Nat.mod_add_div Y 729; omega
  have hqe : q % 4 = 1 ∨ q % 4 = 3 := by
    have h := Nat.mod_eq_zero_of_dvd hY
    omega
  have hquo := Nat.mod_add_div q 4
  rcases hqe with h | h
  · rw [show Y = 1402 + 2916 * (q / 4) by omega] at hprice ⊢
    exact lateClockTwo hp hW _ hprice hbelow
  · rw [show Y = 2860 + 2916 * (q / 4) by omega] at hprice ⊢
    exact lateClockFour hp hW _ hprice hbelow

/-- The profiles whose signed lower landing uses 89 shortcuts. -/
def TriplingLateClockSignedProfile (d D : ℕ) : Prop :=
  (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42))

private theorem triplingAgreement_of_lateClockAtLeast89 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 89 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hD : D = 41 ∨ D = 42 := by
    rcases hprofile with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact h
  have hphase : D = d + 2 ∨ D = d + 3 := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hdBudget : 2 ^ 31 * 3 ^ D ≤ 2 ^ (d + 89) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hu : 0 < u := by
    by_contra! hx
    rw [show u = 0 by omega, mul_zero] at hshape
    omega
  let Y := 2 ^ (g - 89) * v
  have hs : 3 ^ D * u = 1 + 2 ^ 89 * Y := by
    change 3 ^ D * u = 1 + 2 ^ 89 * (2 ^ (g - 89) * v)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 89 ≤ g)]
    exact hshape
  have hYmod : Y % 729 = 673 := by
    have hdiv : (729 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 (by omega : 6 ≤ D)).trans (dvd_mul_right _ _)
    have hm := Nat.mod_eq_zero_of_dvd hdiv
    rw [hs, Nat.add_mod] at hm
    have hlt := Nat.mod_lt (2 ^ 89 * Y) (by decide : 0 < 729)
    have htop : (2 ^ 89 * Y) % 729 = 728 := by change (1 + (2 ^ 89 * Y) % 729) % 729 = 0 at hm; omega
    have he : Nat.ModEq 729 (2 ^ 89 * Y) (2 ^ 89 * 673) := by
      change (2 ^ 89 * Y) % 729 = (2 ^ 89 * 673) % 729
      rw [htop] <;> decide
    exact he.cancel_left_of_coprime ((by decide : Nat.Coprime 729 2).pow_right 89)
  have hprice : 2 ^ 31 * Y ≤ 2 ^ d * u := by
    have hbu : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 89) * Y := by
      rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hs, pow_add]
      ring
    have hh : 3 ^ D * (2 ^ 31 * Y) ≤ 3 ^ D * (2 ^ d * u) := by
      rw [hbu, show 3 ^ D * (2 ^ 31 * Y) = (2 ^ 31 * 3 ^ D) * Y by ring]
      exact (Nat.mul_le_mul_right Y hdBudget).trans (Nat.le_add_left _ _)
    exact Nat.le_of_mul_le_mul_left hh (by positivity)
  obtain ⟨profile⟩ := triplingUpperHalving_landing (D := D) (by omega) (by omega)
  have hclock : triplingUpperHalvingClock D = 89 := by rcases hD with rfl | rfl <;> decide
  have hexcess : triplingUpperHalvingExcess D = 0 := by rcases hD with rfl | rfl <;> decide
  rw [hclock, hexcess] at profile
  have hlo : shortcutStep^[89] u = 1 + Y := by
    simpa [Y] using triplingUpperHalving_lift profile (H := g - 89) (v := v) (by simpa [Y, mul_assoc, pow_add] using hs)
  have hL := (lateClockLabel hp (shortcutFork_halvings d u)).trans (lateClockLabel hp hlo)
  have hU := (triplingUpperHalving_upperLabel hp hu (by omega) hphase hshape).trans
    (lateClockLabel hp (shortcutFork_halvings (g - 89) v)).symm
  have hcore : P (1 + Y) ↔ P Y := by
    by_cases he : Even Y
    · have hYe : 2 ∣ Y := even_iff_two_dvd.mp he
      have hcost : 2 ^ 28 * Y ≤ 2 ^ d * u :=
        (Nat.mul_le_mul_right Y (by decide : (2 : ℕ) ^ 28 ≤ 2 ^ 31)).trans hprice
      exact triplingLateClockSigned_cofactor hp hW hYe hYmod hcost hbelow
    · have ho := Nat.not_even_iff_odd.mp he
      by_cases hl : Y % 512 = 511
      · have hY9 : Y % 9 = 7 := by
          rw [← Nat.mod_mod_of_dvd Y (by decide : 9 ∣ 729), hYmod]
        obtain ⟨h, t, ht, hot⟩ := adaptive_exists_odd_part (Y + 1) (by omega)
        have hdvd : 2 ^ 9 ∣ Y + 1 := ⟨Y / 512 + 1, by
          have hm := Nat.mod_add_div Y 512
          rw [hl] at hm
          change Y + 1 = 512 * (Y / 512 + 1)
          omega⟩
        have hh : 9 ≤ h := by
          by_contra! hlt
          exact adaptive_not_dvd_of_short hlt hot (ht ▸ hdvd)
        have hcost : 2 ^ 30 * Y ≤ 2 ^ d * u :=
          (Nat.mul_le_mul_right Y (by decide : (2 : ℕ) ^ 30 ≤ 2 ^ 31)).trans hprice
        simpa only [add_comm 1] using
          triplingLateClockOddTail_cofactor hp hW hY9 hot hh ht hcost hbelow
      · rw [add_comm 1]
        exact (triplingLateClockOddCharts hp hW ho hYmod hl hprice hbelow).symm
  exact hL.trans (hcore.trans hU.symm)

private theorem triplingAgreement_of_lateClockAtLeast88 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 88 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h89 : 89 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast89 hp hW hprofile h89 hv hshape hbelow
  have he : g = 88 := by omega
  subst g
  exact triplingAgreement_of_lateClockShortWith hp hW hprofile hv hshape
    (fun w hw hd hr hcost => triplingAgreement_of_scaledNegativeFour hp hW hw hd hr hcost hbelow)
    hbelow

private theorem triplingAgreement_of_lateClockAtLeast87 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 87 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h88 : 88 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast88 hp hW hprofile h88 hv hshape hbelow
  have he : g = 87 := by omega
  subst g
  apply triplingAgreement_of_lateClockEarlierWith hp hW hprofile hv hshape _ hbelow
  intro w _ hr h0 h2 hprice
  by_cases h5 : w % 8 = 5
  · exact triplingLateClock_minusTenLane hp hW hr h5
      ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 39 ≤ 2 ^ 62)).trans hprice) hbelow
  · exact triplingLateClockEarlierCharts hp hW hr h5 h0 h2
      ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 29 ≤ 2 ^ 62)).trans hprice) hbelow

private theorem triplingAgreement_of_lateClockAtLeast86 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 86 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h87 : 87 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast87 hp hW hprofile h87 hv hshape hbelow
  have he : g = 86 := by omega
  subst g
  exact triplingAgreement_of_lateClockMixed hp hW hprofile hv hshape hbelow

private theorem triplingAgreement_of_lateClockAtLeast85 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 85 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h86 : 86 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast86 hp hW hprofile h86 hv hshape hbelow
  have he : g = 85 := by omega
  subst g
  exact triplingAgreement_of_lateClockOffset hp hW hprofile hv hshape hbelow

private theorem triplingAgreement_of_lateClockAtLeast84 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 84 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h85 : 85 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast85 hp hW hprofile h85 hv hshape hbelow
  have he : g = 84 := by omega
  subst g
  exact triplingAgreement_of_lateClockPaired hp hW hprofile hv hshape hbelow

private theorem triplingAgreement_of_lateClockAtLeast82 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 82 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h84 : 84 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast84 hp hW hprofile h84 hv hshape hbelow
  have he : g = 82 ∨ g = 83 := by omega
  rcases he with rfl | rfl
  · exact triplingAgreement_of_lateClock82 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock83 hp hW hprofile hv hshape hbelow

/-- Every cofactor on the three late profiles descends from upper depth 79. -/
theorem triplingAgreement_of_lateClockCutoff {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 79 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h82 : 82 ≤ g
  · exact triplingAgreement_of_lateClockAtLeast82 hp hW hprofile h82 hv hshape hbelow
  have he : g = 79 ∨ g = 80 ∨ g = 81 := by omega
  rcases he with rfl | rfl | rfl
  · exact triplingAgreement_of_lateClock79 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock80 hp hW hprofile hv hshape hbelow
  · exact triplingAgreement_of_lateClock81 hp hW hprofile hv hshape hbelow

theorem triplingAgreement_of_lateClockSignedCutoff {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hprofile : TriplingLateClockSignedProfile d D) (hg : 90 ≤ g)
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) :=
  triplingAgreement_of_lateClockCutoff hp hW hprofile (by omega) hv hshape hbelow

#print axioms triplingLateClockSigned_cofactor
#print axioms triplingAgreement_of_lateClockSignedCutoff
#print axioms triplingAgreement_of_lateClockCutoff

example {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : TriplingRaisedWeightCompatible W)
    (hbelow : TriplingAgreementBelowWith W P 6933034570000084908067918616101742706688) :
    P 6933034570000084908067918616101742706688 ↔ P (9 * 6933034570000084908067918616101742706688 - 1) := by
  simpa only [show 2 ^ 39 * (12611116417247257974064120601 : ℕ) = 6933034570000084908067918616101742706688 by decide]
    using triplingAgreement_of_lateClockSignedCutoff hp hW (d := 39) (D := 42) (g := 90)
      (u := 12611116417247257974064120601) (v := 1114670796972994379717)
      (Or.inr ⟨rfl, Or.inr rfl⟩) (by decide) (by decide) (by decide)
      (by simpa only [show 2 ^ 39 * (12611116417247257974064120601 : ℕ) =
        6933034570000084908067918616101742706688 by decide] using hbelow)

end CollatzConjecture
