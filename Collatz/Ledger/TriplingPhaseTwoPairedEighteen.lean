import Collatz.Ledger.TriplingPhaseTwoPairedSixteen

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1300000

/-- The adjacent positive fold has an exact clock at either reference. -/
theorem triplingPhaseTwo_positiveAdjacentReplay {i : ℕ} (hi : i = 1 ∨ i = 2) (m a : ℕ) :
    shortcutStep^[2 * m] (i + 4 ^ m * a) = i + 3 ^ m * a := by
  have hseed : shortcutStep^[2] i = i := by
    rcases hi with rfl | rfl <;> decide
  have hslope : shortcutSlope 2 i = 3 := by
    rcases hi with rfl | rfl <;> decide
  have hstep (x : ℕ) : shortcutStep^[2] (i + 4 * x) = i + 3 * x := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow, hseed, hslope]
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, iterate_add_apply,
      show 4 ^ (m + 1) * a = 4 * (4 ^ m * a) by rw [pow_succ']; ring,
      hstep, show 3 * (4 ^ m * a) = 4 ^ m * (3 * a) by ring, ih,
      show 3 ^ m * (3 * a) = 3 ^ (m + 1) * a by rw [pow_succ]; ring]

/-- Refining the sixteen-step helper progression by one binary fold gives
the two eighteen-step contacts for the new parent progression. -/
theorem triplingPhaseTwo_pairedEighteenSteps (k : ℕ) :
    let b := 2662525 + 4782969 * k
    let c := 2626687 + 4718592 * k
    shortcutStep^[18] c = 2 * b ∧ shortcutStep^[18] (9 * c - 1) = 2 * b - 1 := by
  let a := 1775016 + 3188646 * k
  obtain ⟨hl, hr⟩ := triplingPhaseTwo_pairedSixteenSteps (2 + 4 * k)
  change shortcutStep^[16] (267391 + 1179648 * (2 + 4 * k)) = 2 * (361387 + 1594323 * (2 + 4 * k)) at hl
  change shortcutStep^[16] (9 * (267391 + 1179648 * (2 + 4 * k)) - 1) =
    2 * (361387 + 1594323 * (2 + 4 * k)) - 1 at hr
  have hc : 267391 + 1179648 * (2 + 4 * k) = 2626687 + 4718592 * k := by omega
  have hZ : 2 * (361387 + 1594323 * (2 + 4 * k)) = 2 + 4 ^ 1 * a := by
    dsimp only [a]
    norm_num
    omega
  have hZm : 2 * (361387 + 1594323 * (2 + 4 * k)) - 1 = 1 + 4 ^ 1 * a := by
    rw [hZ]
    omega
  rw [hc, hZ] at hl
  rw [hc, hZm] at hr
  dsimp only
  constructor
  · rw [show (18 : ℕ) = 2 * 1 + 16 by decide, iterate_add_apply, hl,
      triplingPhaseTwo_positiveAdjacentReplay (Or.inr rfl) 1 a]
    dsimp only [a]
    norm_num
    omega
  · rw [show (18 : ℕ) = 2 * 1 + 16 by decide, iterate_add_apply, hr,
      triplingPhaseTwo_positiveAdjacentReplay (Or.inl rfl) 1 a]
    dsimp only [a]
    norm_num
    omega

/-- Exactly one residue of the original progression has the even target
needed by the phase-two adjacency after one further fold. -/
theorem triplingPhaseTwo_pairedPositiveFold_evenTarget_iff (k : ℕ) :
    (∃ a b : ℕ, 2 * (361387 + 1594323 * k) = 2 + 4 * a ∧ 2 * b = 2 + 3 * a) ↔
      k % 4 = 2 := by
  constructor
  · rintro ⟨a, b, hsite, hgoal⟩
    have hb : 361387 + 1594323 * k = 1 + 2 * a := by
      generalize 361387 + 1594323 * k = B at hsite ⊢
      omega
    have ha : (1 + 2 * a) % 4 = 1 := by
      clear * - hgoal
      omega
    have hbmod : (361387 + 1594323 * k) % 4 = 1 := by rwa [hb]
    rw [show 361387 + 1594323 * k = 3 + 3 * k + 4 * (90346 + 398580 * k) by ring,
      Nat.add_mul_mod_self_left] at hbmod
    have hc : Nat.ModEq 4 (3 * k) (3 * 2) := by
      change (3 * k) % 4 = (3 * 2) % 4
      clear * - hbmod
      omega
    exact Nat.ModEq.cancel_left_of_coprime (by decide) hc
  · intro hk
    let j := k / 4
    have hj : k = 2 + 4 * j := by dsimp only [j]; omega
    rw [hj]
    exact ⟨1775016 + 3188646 * j, 2662525 + 4782969 * j, by ring, by ring⟩

private theorem pairedEighteen_protected {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hbin : c % 65536 = 5247) (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) :
    W c ≤ c := by
  have avoid {m r : ℕ} (hd : 65536 ∣ m) (h : r % 65536 ≠ 5247) : c % m ≠ r := by
    intro he
    apply h
    exact (congrArg (fun n => n % 65536) he).symm.trans ((Nat.mod_mod_of_dvd c hd).trans hbin)
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 65536), hbin]; decide
  have h16 : c % 16 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 65536), hbin]; decide
  have h8192 : c % 8192 ≠ 2031 := by rw [← Nat.mod_mod_of_dvd c (by decide : 8192 ∣ 65536), hbin]; decide
  apply hW.2.2 c _ (Or.inl h4) (avoid (by decide) (by decide))
  simp only [extendedTriplingWeight, h8192, h16, h1, h17,
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 1099511627759 % 65536 ≠ 5247),
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 1099511627768 % 65536 ≠ 5247),
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 1099511627775 % 65536 ≠ 5247),
    avoid (by decide : 65536 ∣ 1099511627776) (by decide : 0 % 65536 ≠ 5247), ite_false, one_mul]

theorem triplingPhaseTwo_pairedEighteenPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (k : ℕ) (h1 : (2626687 + 4718592 * k) % 4782969 ≠ 1)
    (h17 : (2626687 + 4718592 * k) % 4782969 ≠ 4782952) :
    let c := 2626687 + 4718592 * k
    W c = c ∧ c < 2662525 + 4782969 * k := by
  let c := 2626687 + 4718592 * k
  have hbin : c % 65536 = 5247 := by dsimp only [c]; omega
  have hstrict : c < 2662525 + 4782969 * k := by dsimp only [c]; omega
  exact ⟨le_antisymm (pairedEighteen_protected hW hbin h1 h17) ((extendedTriplingWeight_ge c).trans (hW.1 c)),
    hstrict⟩

/-- At least two added positive folds make the same helper larger than its
prospective raw parent, on every eligible refinement. -/
theorem triplingPhaseTwo_pairedPositiveFolds_priceBarrier {k m a b : ℕ} (hm : 2 ≤ m)
    (hsite : 2 * (361387 + 1594323 * k) = 2 + 4 ^ m * a) (hgoal : 2 * b = 2 + 3 ^ m * a) :
    b < 267391 + 1179648 * k := by
  have hcoef : 16 * 3 ^ m ≤ 9 * (4 : ℕ) ^ m := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add (3 : ℕ) 2 q, pow_add (4 : ℕ) 2 q]
    calc
      _ = 144 * 3 ^ q := by ring
      _ ≤ 144 * 4 ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) q)
      _ = _ := by ring
  have hscaled := Nat.mul_le_mul_right a hcoef
  rw [mul_assoc, mul_assoc] at hscaled
  omega

/-- An exact comparison price may also be supplied independently for this replay. -/
theorem triplingAgreement_of_phaseTwoPairedEighteenPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {d g u v k : ℕ}
    (hb : 2 ^ d * u = 2662525 + 4782969 * k) (hu : 0 < u) (hg : 2 ≤ g)
    (hphysical : 3 ^ (d + 2) * u = 1 + 2 ^ g * v)
    (hprice : W (2626687 + 4718592 * k) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hl, hr⟩ := triplingPhaseTwo_pairedEighteenSteps k
  change shortcutStep^[18] (2626687 + 4718592 * k) = 2 * (2662525 + 4782969 * k) at hl
  change shortcutStep^[18] (9 * (2626687 + 4718592 * k) - 1) = 2 * (2662525 + 4782969 * k) - 1 at hr
  rw [← hb] at hl hr
  exact triplingAgreement_of_fundedPhaseTwoAdjacency hp hu hg hphysical (by omega) (by omega)
    hprice hl hr hbelow

def TriplingPhaseTwoPairedEighteenCovered (b : ℕ) : Prop :=
  ∃ d g u v k : ℕ, b = 2 ^ d * u ∧ b = 2662525 + 4782969 * k ∧ 0 < u ∧ 2 ≤ g ∧
    3 ^ (d + 2) * u = 1 + 2 ^ g * v ∧
    (2626687 + 4718592 * k) % 4782969 ≠ 1 ∧ (2626687 + 4718592 * k) % 4782969 ≠ 4782952

theorem triplingAgreement_of_phaseTwoPairedEighteenCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseTwoPairedEighteenCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, g, u, v, k, rfl, hb, hu, hg, hphysical, h1, h17⟩ := h
  obtain ⟨hc, hstrict⟩ := triplingPhaseTwo_pairedEighteenPrice hW k h1 h17
  change W (2626687 + 4718592 * k) = 2626687 + 4718592 * k at hc
  change 2626687 + 4718592 * k < 2662525 + 4782969 * k at hstrict
  have hprice : W (2626687 + 4718592 * k) < W (2 ^ d * u) := by
    rw [hc]
    exact (hstrict.trans_le hb.ge).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))
  exact triplingAgreement_of_phaseTwoPairedEighteenPrice hp hb hu hg hphysical hprice hbelow

#print axioms triplingPhaseTwo_positiveAdjacentReplay
#print axioms triplingPhaseTwo_pairedEighteenSteps
#print axioms triplingPhaseTwo_pairedPositiveFold_evenTarget_iff
#print axioms triplingPhaseTwo_pairedEighteenPrice
#print axioms triplingPhaseTwo_pairedPositiveFolds_priceBarrier
#print axioms triplingAgreement_of_phaseTwoPairedEighteenPrice
#print axioms triplingAgreement_of_phaseTwoPairedEighteenCovered

end CollatzConjecture
