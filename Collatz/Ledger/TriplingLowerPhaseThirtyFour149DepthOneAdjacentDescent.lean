import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneRankTransfer

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 700

def triplingAdjacentSecondBase (c : ℕ) : ℕ := (27 * c - 2) / 16

def triplingAdjacentContractedBase (c : ℕ) : ℕ := (19683 * c + 21230) / 32768

def triplingAdjacentDisplacement (c : ℕ) : ℕ := 13085 * c - 21230

private theorem depthOneAdjacentDescentLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem depthOneAdjacentDescent_second (k : ℕ) :
    triplingAdjacentSecondBase (27974 + 32768 * k) = 47206 + 55296 * k := by
  unfold triplingAdjacentSecondBase
  rw [show 27 * (27974 + 32768 * k) - 2 = 16 * (47206 + 55296 * k) by omega,
    Nat.mul_div_cancel_left _ (by decide)]

private theorem depthOneAdjacentDescent_output (k : ℕ) :
    triplingAdjacentContractedBase (27974 + 32768 * k) = 16804 + 19683 * k := by
  unfold triplingAdjacentContractedBase
  rw [show 19683 * (27974 + 32768 * k) + 21230 = 32768 * (16804 + 19683 * k) by ring,
    Nat.mul_div_cancel_left _ (by decide)]

private theorem depthOneAdjacentDescent_form {c : ℕ} (hc : c % 32768 = 27974) :
    c = 27974 + 32768 * (c / 32768) := by
  simpa only [hc] using (Nat.mod_add_div c 32768).symm

/-- Two paid comparisons and ordinary paths with clocks 4, 4 and 7
send an adjacent obligation to a strictly smaller adjacent pair. -/
theorem triplingAdjacentDescent_iff_contractedOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b c : ℕ} (hc : c % 32768 = 27974) (hc9 : c % 9 = 1)
    (hprice : W c < W b) (hsecond : W (triplingAdjacentSecondBase c) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P c ↔ P (c + 1)) ↔ (P (triplingAdjacentContractedBase c) ↔ P (triplingAdjacentContractedBase c + 1)) := by
  let k := c / 32768
  have hshape : c = 27974 + 32768 * k := depthOneAdjacentDescent_form hc
  let u := triplingAdjacentSecondBase c
  let v := 79660 + 93312 * k
  let z := triplingAdjacentContractedBase c
  have hu : u = 47206 + 55296 * k := by dsimp only [u]; rw [hshape, depthOneAdjacentDescent_second]
  have hz : z = 16804 + 19683 * k := by dsimp only [z]; rw [hshape, depthOneAdjacentDescent_output]
  have hl1 : shortcutStep^[4] (9 * c - 1) = u := by
    rw [show 9 * c - 1 = 251765 + 2 ^ 4 * (18432 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 251765 = 47206 by decide, show shortcutSlope 4 251765 = 3 by decide, hu]
    ring
  have hr1 : shortcutStep^[4] (c + 1) = u + 3 := by
    rw [show c + 1 = 27975 + 2 ^ 4 * (2048 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 27975 = 47209 by decide, show shortcutSlope 4 27975 = 27 by decide, hu]
    omega
  have hl2 : shortcutStep^[4] (9 * u - 1) = v := by
    rw [show 9 * u - 1 = 424853 + 2 ^ 4 * (31104 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 424853 = 79660 by decide, show shortcutSlope 4 424853 = 3 by decide]
    dsimp only [v]
    ring
  have hr2 : shortcutStep^[4] (u + 3) = v + 7 := by
    rw [show u + 3 = 47209 + 2 ^ 4 * (3456 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 47209 = 79667 by decide, show shortcutSlope 4 47209 = 27 by decide]
    dsimp only [v]
    omega
  have hl3 : shortcutStep^[7] v = z := by
    rw [show v = 79660 + 2 ^ 7 * (729 * k) by dsimp only [v]; ring, shortcutIterate_add_pow,
      show shortcutStep^[7] 79660 = 16804 by decide, show shortcutSlope 7 79660 = 27 by decide, hz]
    ring
  have hr3 : shortcutStep^[7] (v + 7) = z + 1 := by
    rw [show v + 7 = 79667 + 2 ^ 7 * (729 * k) by dsimp only [v]; ring, shortcutIterate_add_pow,
      show shortcutStep^[7] 79667 = 16805 by decide, show shortcutSlope 7 79667 = 27 by decide, hz]
    omega
  have hpaid1 := hbelow c (by omega) hc9 hprice
  have hpaid2 : P u ↔ P (9 * u - 1) := hbelow u (by omega) (by omega) hsecond
  have hleft := hpaid1.trans ((depthOneAdjacentDescentLabel hp hl1).trans
    (hpaid2.trans ((depthOneAdjacentDescentLabel hp hl2).trans (depthOneAdjacentDescentLabel hp hl3))))
  have hright := (depthOneAdjacentDescentLabel hp hr1).trans
    ((depthOneAdjacentDescentLabel hp hr2).trans (depthOneAdjacentDescentLabel hp hr3))
  exact iff_congr hleft hright

private theorem depthOneAdjacentDescent_evenUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {n : ℕ} (h8 : n % 8 = 6) (h81 : n % 81 = 37 ∨ n % 81 = 73) : W n ≤ n := by
  have h2 : n % 2 = 0 := by omega
  have hAvoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : n % m ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd n hm
    rw [h, hr, h2] at he
    contradiction
  have hAvoidEight {r : ℕ} (hr : r % 8 = 0) : n % 1099511627776 ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1099511627776)
    rw [h, hr, h8] at he
    contradiction
  have hAvoidTri {r : ℕ} (ha : r % 81 ≠ 37) (hb : r % 81 ≠ 73) : n % 4782969 ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd n (by decide : 81 ∣ 4782969)
    rw [h] at he
    rcases h81 with h37 | h73
    · rw [h37] at he
      exact ha he
    · rw [h73] at he
      exact hb he
  have h13 : n % 8192 ≠ 2031 := hAvoid (by decide) (by decide)
  have h16 : n % 16 ≠ 1 := hAvoid (by decide) (by decide)
  have h4 : n % 4 ≠ 1 := hAvoid (by decide) (by decide)
  have h18 : n % 262144 ≠ 194543 := hAvoid (by decide) (by decide)
  have hn17 : n % 1099511627776 ≠ 1099511627759 := hAvoid (by decide) (by decide)
  have hn8 : n % 1099511627776 ≠ 1099511627768 := hAvoidEight (by decide)
  have hn1 : n % 1099511627776 ≠ 1099511627775 := hAvoid (by decide) (by decide)
  have hn0 : n % 1099511627776 ≠ 0 := hAvoidEight (by decide)
  have ht1 : n % 4782969 ≠ 1 := hAvoidTri (by decide) (by decide)
  have ht17 : n % 4782969 ≠ 4782952 := hAvoidTri (by decide) (by decide)
  have hlight : extendedTriplingWeight n = n := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hn17, hn8, hn1, hn0, ite_false, one_mul]
  exact hW.2.2 n hlight (Or.inl h4) h18

private theorem depthOneAdjacentDescent_residues {c : ℕ} (hc : c % 32768 = 27974) (hc3 : c % 3 = 1) :
    c % 8 = 6 ∧ triplingAdjacentSecondBase c % 8 = 6 ∧ triplingAdjacentSecondBase c % 81 = 37 ∧
      triplingAdjacentSecondBase c < 2 * c ∧ 2 ≤ triplingAdjacentContractedBase c ∧
      triplingAdjacentContractedBase c < c ∧ triplingAdjacentContractedBase c % 81 = 37 := by
  let k := c / 32768
  have hshape : c = 27974 + 32768 * k := depthOneAdjacentDescent_form hc
  have hu : triplingAdjacentSecondBase c = 47206 + 55296 * k := by rw [hshape, depthOneAdjacentDescent_second]
  have hz : triplingAdjacentContractedBase c = 16804 + 19683 * k := by rw [hshape, depthOneAdjacentDescent_output]
  have hku : k % 3 = 1 := by omega
  refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega⟩
  rw [hu]
  omega

/-- The active dyadic class is precisely the first 15 bits of the
displacement from the fixed point of the affine contraction. -/
theorem triplingAdjacentDescent_guardOfDisplacement {c : ℕ} (hc : 2 ≤ c)
    (hdiv : 32768 ∣ triplingAdjacentDisplacement c) : c % 32768 = 27974 := by
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  have he : 13085 * c = triplingAdjacentDisplacement c + 21230 := by
    unfold triplingAdjacentDisplacement
    omega
  have hm : Nat.ModEq 32768 (13085 * c) (13085 * 27974) := by
    change (13085 * c) % 32768 = 21230
    rw [he, Nat.add_mod, hmod, zero_add]
  exact hm.cancel_left_of_coprime (by decide)

theorem triplingAdjacentDescent_displacement {c : ℕ} (hc : c % 32768 = 27974) :
    32768 * triplingAdjacentDisplacement (triplingAdjacentContractedBase c) =
      19683 * triplingAdjacentDisplacement c := by
  let k := c / 32768
  have hshape : c = 27974 + 32768 * k := depthOneAdjacentDescent_form hc
  rw [hshape, depthOneAdjacentDescent_output]
  unfold triplingAdjacentDisplacement
  have hL : 13085 * (16804 + 19683 * k) - 21230 = 219859110 + (13085 * 19683) * k := by
    rw [show 13085 * (16804 + 19683 * k) = 219859110 + (13085 * 19683) * k + 21230 by ring,
      Nat.add_sub_cancel]
  have hR : 13085 * (27974 + 32768 * k) - 21230 = (32768 * 11170) + (13085 * 32768) * k := by
    rw [show 13085 * (27974 + 32768 * k) = (32768 * 11170) + (13085 * 32768) * k + 21230 by ring,
      Nat.add_sub_cancel]
  rw [hL, hR]
  ring

/-- A variable number of contractions uses the same two strict prices at
every stage, selected by the exact binary depth of one displacement. -/
theorem triplingAdjacentDescent_iff_iterated {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hbelow : TriplingAgreementBelowWith W P b) (j : ℕ) {c : ℕ} (hc : 2 ≤ c)
    (htri : c % 81 = 37 ∨ c % 81 = 73) (hraw : 2 * c < b)
    (hprec : 32768 ^ j ∣ triplingAdjacentDisplacement c) :
    (P c ↔ P (c + 1)) ↔ (P (triplingAdjacentContractedBase^[j] c) ↔ P (triplingAdjacentContractedBase^[j] c + 1)) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
      obtain ⟨u, hu⟩ := hprec
      have hD : triplingAdjacentDisplacement c = 32768 * (32768 ^ j * u) := by rw [hu, pow_succ]; ring
      have hg := triplingAdjacentDescent_guardOfDisplacement hc ⟨_, hD⟩
      have hc9 : c % 9 = 1 := by rcases htri with hm | hm <;> omega
      have hRs := depthOneAdjacentDescent_residues hg (by omega : c % 3 = 1)
      obtain ⟨hc8, hF8, hF81, hFraw, hmin, hsmall, hnew⟩ := hRs
      have hWb : b ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
      have hprice : W c < W b :=
        (depthOneAdjacentDescent_evenUnit hW hc8 htri).trans_lt ((show c < b by omega).trans_le hWb)
      have hsecond : W (triplingAdjacentSecondBase c) < W b :=
        (depthOneAdjacentDescent_evenUnit hW hF8 (Or.inl hF81)).trans_lt ((hFraw.trans hraw).trans_le hWb)
      have hfold := triplingAdjacentDescent_iff_contractedOfPrices hp hg hc9 hprice hsecond hbelow
      have hmetric := triplingAdjacentDescent_displacement hg
      rw [hD, show 19683 * (32768 * (32768 ^ j * u)) = 32768 * (32768 ^ j * (19683 * u)) by ring] at hmetric
      have hnewPrec : 32768 ^ j ∣ triplingAdjacentDisplacement (triplingAdjacentContractedBase c) :=
        ⟨19683 * u, Nat.eq_of_mul_eq_mul_left (by decide) hmetric⟩
      rw [iterate_succ_apply]
      exact hfold.trans (ih hmin (Or.inl hnew) (by omega) hnewPrec)

theorem triplingAdjacentFree_of_modEightFour {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {c : ℕ} (hc : c % 8 = 4) : P c ↔ P (c + 1) := by
  let k := c / 8
  have hshape : c = 4 + 8 * k := by simpa only [k, hc] using (Nat.mod_add_div c 8).symm
  have hl : shortcutStep^[3] c = 2 + 3 * k := by
    rw [hshape, show (8 : ℕ) = 2 ^ 3 by decide, shortcutIterate_add_pow,
      show shortcutStep^[3] 4 = 2 by decide, show shortcutSlope 3 4 = 3 by decide]
  have hr : shortcutStep^[3] (c + 1) = 2 + 3 * k := by
    rw [show c + 1 = 5 + 2 ^ 3 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 5 = 2 by decide, show shortcutSlope 3 5 = 3 by decide]
  exact (depthOneAdjacentDescentLabel hp hl).trans (depthOneAdjacentDescentLabel hp hr).symm

/-- The complementary low-depth parent class starts the adjacent descent
after nine ordinary shortcuts on both labels. -/
theorem triplingDepthOneParent_iff_adjacentDescent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) : (P (2 * (461 + 512 * k) - 1) ↔ P (2 * (461 + 512 * k))) ↔
      (P (73 + 81 * k) ↔ P (73 + 81 * k + 1)) := by
  have hl : shortcutStep^[9] (461 + 512 * k) = 73 + 81 * k + 1 := by
    rw [show (512 : ℕ) = 2 ^ 9 by decide, shortcutIterate_add_pow,
      show shortcutStep^[9] 461 = 74 by decide, show shortcutSlope 9 461 = 81 by decide]
    omega
  have hr : shortcutStep^[9] (9 * (461 + 512 * k) - 1) = 73 + 81 * k := by
    rw [show 9 * (461 + 512 * k) - 1 = 4148 + 2 ^ 9 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[9] 4148 = 73 by decide, show shortcutSlope 9 4148 = 9 by decide]
    ring
  exact (triplingDepthOneNeighbor_iff_oddCofactor hp (by omega)).trans
    ((iff_congr (depthOneAdjacentDescentLabel hp hl) (depthOneAdjacentDescentLabel hp hr)).trans iff_comm)

def TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescentCovered (b : ℕ) : Prop :=
  ∃ d D δ u t k j : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (461 + 512 * k) ∧
    32768 ^ j ∣ triplingAdjacentDisplacement (73 + 81 * k) ∧
    (triplingAdjacentContractedBase^[j] (73 + 81 * k)) % 8 = 4

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneAdjacentDescentCovered
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescentCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, k, j, hδ, hM, hd, rfl, hu, ht, hR, hdepth, hend⟩ := h
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) < 2 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t < 2 * (2 ^ d * u) := calc
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ < (2 * 2 ^ (180 - δ)) * t := Nat.mul_lt_mul_of_pos_right hcoef ht.pos
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  rw [hR] at hsize ⊢
  apply (triplingDepthOneParent_iff_adjacentDescent hp k).mpr
  have hfold := triplingAdjacentDescent_iff_iterated hp hW hbelow j (c := 73 + 81 * k)
    (by omega) (Or.inr (by omega)) (by omega) hdepth
  exact hfold.mpr (triplingAdjacentFree_of_modEightFour hp hend)

#print axioms triplingAdjacentDescent_iff_contractedOfPrices
#print axioms triplingAdjacentDescent_displacement
#print axioms triplingAdjacentDescent_iff_iterated
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneAdjacentDescentCovered

end CollatzConjecture
