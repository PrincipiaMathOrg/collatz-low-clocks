import Collatz.Ledger.TriplingLowerPhaseThirtyFour149
import Collatz.Ledger.TriplingClockSixtyOneReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

private theorem freeNeighbor149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem freeNeighbor149NegativeLanding {A m q j z k o : ℕ}
    (hq : q + 1 = 2 ^ j * z) (hz : 0 < z) (hk : k ≤ j)
    (href : (shortcutRationalNumeratorStep 1)^[k] ((A : ℤ) - 3 ^ m) = -1)
    (hcount : shortcutRationalOddCount 1 k ((A : ℤ) - 3 ^ m) = o) :
    shortcutStep^[j] (A + 3 ^ m * q) = 3 ^ (m + o + (j - k)) * z - 1 := by
  have hcast : (q : ℤ) + 1 = 2 ^ j * (z : ℤ) := by exact_mod_cast hq
  have hinput : (1 : ℤ) * ((A + 3 ^ m * q : ℕ) : ℤ) =
      (A : ℤ) - 3 ^ m + 2 ^ (k + (j - k)) * ((3 ^ m * z : ℕ) : ℤ) := by
    rw [Nat.add_sub_of_le hk]
    simp only [one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = (A : ℤ) - 3 ^ m + 3 ^ m * ((q : ℤ) + 1) := by ring
      _ = _ := by rw [hcast]; ring
  have hland := shortcutRational_lift_numerator (by decide : (1 : ℤ) % 2 = 1) hinput href hcount
  have hlanding : shortcutStep^[k] (A + 3 ^ m * q) + 1 = 2 ^ (j - k) * (3 ^ (m + o) * z) := by
    have he : (shortcutStep^[k] (A + 3 ^ m * q) : ℤ) + 1 =
        ((2 ^ (j - k) * (3 ^ (m + o) * z) : ℕ) : ℤ) := by
      push_cast
      rw [pow_add]
      rw [one_mul] at hland
      rw [hland]
      push_cast
      ring
    exact_mod_cast he
  calc
    _ = shortcutStep^[j - k] (shortcutStep^[k] (A + 3 ^ m * q)) := by
      conv_lhs => rw [show j = j - k + k by omega, iterate_add_apply]
    _ = 3 ^ (j - k) * (3 ^ (m + o) * z) - 1 := by
      rw [show shortcutStep^[k] (A + 3 ^ m * q) = 2 ^ (j - k) * (3 ^ (m + o) * z) - 1 by omega]
      exact adaptive_odd_shift _ _ (by positivity)
    _ = _ := by simp only [pow_add]; ac_rfl

/-- After the signed replay lands at `-1`, equal phases and the merging
adjacent phases give a comparison using only ordinary shortcuts. -/
theorem triplingFreeNegativePhase_of_signedLanding {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {A m q j z k o : ℕ}
    (hq : q + 1 = 2 ^ j * z) (hz : 0 < z) (hk : k ≤ j)
    (href : (shortcutRationalNumeratorStep 1)^[k] ((A : ℤ) - 3 ^ m) = -1)
    (hcount : shortcutRationalOddCount 1 k ((A : ℤ) - 3 ^ m) = o)
    (hphase : let i := m + o + (j - k)
      i = j ∨ (i = j + 1 ∧ (3 ^ j * z) % 4 = 3) ∨ (j = i + 1 ∧ (3 ^ i * z) % 4 = 3)) :
    P q ↔ P (A + 3 ^ m * q) := by
  let i := m + o + (j - k)
  have hl : P q ↔ P (3 ^ j * z - 1) := by
    exact freeNeighbor149Label hp (by
      rw [show q = 2 ^ j * z - 1 by omega]
      exact adaptive_odd_shift j z hz)
  have hr : P (A + 3 ^ m * q) ↔ P (3 ^ i * z - 1) :=
    freeNeighbor149Label hp (freeNeighbor149NegativeLanding hq hz hk href hcount)
  have hphase' : i = j ∨ (i = j + 1 ∧ (3 ^ j * z) % 4 = 3) ∨
      (j = i + 1 ∧ (3 ^ i * z) % 4 = 3) := hphase
  have hmiddle : P (3 ^ j * z - 1) ↔ P (3 ^ i * z - 1) := by
    rcases hphase' with he | ⟨he, hm⟩ | ⟨he, hm⟩
    · rw [he]
    · rw [he]
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using adaptive_free_phase hp hm
    · rw [he]
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using (adaptive_free_phase hp hm).symm
  exact hl.trans (hmiddle.trans hr.symm)

/-- Exact conditions for the free neighboring phase at the six- and
nine-halving lifts. The coefficient `z` is the odd part of `q+1`. -/
def TriplingLowerPhaseThirtyFour149NeighborPhase (r j z : ℕ) : Prop :=
  (r = 6 ∧ (3 ^ j * z) % 4 = 3) ∨ (r = 9 ∧ 3 ≤ j ∧ (3 ^ (j - 1) * z) % 4 = 3)

theorem triplingLowerPhaseThirtyFour149_freeNeighborLift {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {r q j z : ℕ} (hq : q + 1 = 2 ^ j * z)
    (hz : Odd z) (hc : TriplingLowerPhaseThirtyFour149NeighborPhase r j z) :
    P q ↔ P (1 + 2 ^ (r - 5) * q) := by
  rcases hc with ⟨rfl, hm⟩ | ⟨rfl, hj, hm⟩
  · have hstep : shortcutStep^[1] (1 + 2 ^ (6 - 5) * q) = 2 + 3 ^ 1 * q := by
      rw [show 6 - 5 = 1 by decide, shortcutIterate_add_pow,
        show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide, pow_one]
    have hcmp := triplingFreeNegativePhase_of_signedLanding hp (A := 2) (m := 1) (k := 0) (o := 0)
      hq hz.pos (Nat.zero_le j) (by decide) (by decide) (by
        exact Or.inr (Or.inl ⟨by omega, hm⟩))
    exact hcmp.trans (freeNeighbor149Label hp hstep).symm
  · have hstep : shortcutStep^[4] (1 + 2 ^ (9 - 5) * q) = 1 + 3 ^ 2 * q := by
      rw [show 9 - 5 = 4 by decide, shortcutIterate_add_pow,
        show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 3 ^ 2 by decide]
    have hi : 2 + 0 + (j - 3) = j - 1 := by omega
    have hcmp := triplingFreeNegativePhase_of_signedLanding hp (A := 1) (m := 2) (k := 3) (o := 0)
      hq hz.pos hj (by decide) (by decide) (by
        exact Or.inr (Or.inr ⟨by omega, by rwa [hi]⟩))
    exact hcmp.trans (freeNeighbor149Label hp hstep).symm

private def freeNeighbor149Witness (δ : ℕ) : TriplingLowerAffineForm := ⟨383805482, 3 ^ (112 - δ)⟩

private def freeNeighbor149Path (δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨1795032190, 2 ^ 26 * 3 ^ (97 - δ)⟩, true, 0, 26, false⟩,
   ⟨⟨2019411208, 2 ^ 23 * 3 ^ (99 - δ)⟩, false, 26, 23, false⟩]

private theorem freeNeighbor149PathChecked {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (180 - δ)) (freeNeighbor149Witness δ) 23 0
      ⟨1151416451, 3 ^ (113 - δ)⟩ (freeNeighbor149Path δ) = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem freeNeighbor149Normalize {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r q : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : 0 < w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * q) (hr : 5 ≤ r)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P (1 + 2 ^ (r - 5) * q) := by
  let U := (freeNeighbor149Witness δ).value t
  have hknown : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P U :=
    triplingLowerAffinePath_labels hp hW (freeNeighbor149PathChecked hδ) ht hbudget hbelow
  have hU : 3 * U + 5 = triplingLowerPhaseThirtyFour149Neighbor δ t := by
    dsimp [U, freeNeighbor149Witness, TriplingLowerAffineForm.value, triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ]
    ring
  have hpow₂ : (2 : ℕ) ^ h = 4 * 2 ^ (h - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hh]
  let y := 2 ^ (h - 2) * w
  have hUy : 3 * U + 5 = 4 * y := by rw [hU, hR, hpow₂, mul_assoc]
  have he : ¬ Even U := by rw [Nat.even_iff]; omega
  have hfst : shortcutStep U = 2 * (y - 1) := by rw [shortcutStep, ite_eq_right he]; omega
  have htwo : shortcutStep^[2] U = y - 1 := by
    rw [iterate_succ_apply', iterate_one, hfst]
    exact shortcutFork_halvings 1 _
  have hneg : shortcutStep^[h - 2] (y - 1) = 3 ^ (h - 2) * w - 1 := adaptive_odd_shift _ w hw
  let x := 3 ^ (h - 2) * w - 1
  have hx : 9 * x + 9 = 1 + 2 ^ r * q := by
    have hpos : 1 ≤ 3 ^ (h - 2) * w := Nat.succ_le_of_lt (by positivity)
    calc
      _ = 9 * (x + 1) := by ring
      _ = 3 ^ h * w := by
        dsimp only [x]
        rw [Nat.sub_add_cancel hpos, ← mul_assoc, show (9 : ℕ) = 3 ^ 2 by decide,
          ← pow_add, Nat.add_sub_of_le hh]
      _ = _ := hshape
  have hcast : (9 : ℤ) * (x : ℤ) + 9 = 1 + 2 ^ r * (q : ℤ) := by exact_mod_cast hx
  have hfive : (3 : ℤ) ^ 2 * (x : ℤ) = -8 + 2 ^ (5 + 0 : ℕ) * ((2 ^ (r - 5) * q : ℕ) : ℤ) := by
    rw [show (3 : ℤ) ^ 2 = 9 by decide, Nat.add_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    omega
  have hlast : shortcutStep^[5] x = 1 + 2 ^ (r - 5) * q := by
    simpa only [pow_zero, one_mul] using
      (triplingRationalReplay_scaled (m := 2) (k := 0) (g := 5) (E := 0) (A := 1) (a := -8)
        (by decide) hfive (by decide) (by decide))
  exact hknown.trans ((freeNeighbor149Label hp htwo).trans
    ((freeNeighbor149Label hp hneg).trans (freeNeighbor149Label hp hlast)))

theorem triplingLowerPhaseThirtyFour149_freeNeighbor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r q j z : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ h * w = 1 + 2 ^ r * q) (hq : q + 1 = 2 ^ j * z) (hz : Odd z)
    (hc : TriplingLowerPhaseThirtyFour149NeighborPhase r j z) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hsource : P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P q := by
    rw [hR]
    refine (freeNeighbor149Label hp (adaptive_odd_shift h w hw.pos)).trans ?_
    rw [hshape, Nat.add_comm 1, Nat.add_sub_cancel]
    exact freeNeighbor149Label hp (shortcutFork_halvings r q)
  have hr : 5 ≤ r := by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hknown := freeNeighbor149Normalize hp hW hδ ht hh hw.pos hR hshape hr hbudget hbelow
  exact hsource.trans ((triplingLowerPhaseThirtyFour149_freeNeighborLift hp hq hz hc).trans hknown.symm)

/-- The width-149 phase-34 families with an ordinary terminal merger at the
guarded six- and nine-halving checkpoints. -/
def TriplingLowerPhaseThirtyFour149FreeNeighborCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w r q j z : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ h * w = 1 + 2 ^ r * q ∧ Odd q ∧ q + 1 = 2 ^ j * z ∧ Odd z ∧
    TriplingLowerPhaseThirtyFour149NeighborPhase r j z

theorem triplingAgreement_of_lowerPhaseThirtyFour149FreeNeighborCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149FreeNeighborCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, r, q, j, z, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hshape, _, hq, hz, hg⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hbudget => triplingLowerPhaseThirtyFour149_freeNeighbor hp hW hδ ht.pos hh hw
      hR hshape hq hz hg hbudget hbelow) hbelow

#print axioms triplingFreeNegativePhase_of_signedLanding
#print axioms triplingLowerPhaseThirtyFour149_freeNeighborLift
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149FreeNeighborCovered

end CollatzConjecture
