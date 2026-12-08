import Collatz.Ledger.TriplingG2G4OddRun

namespace CollatzConjecture

open Function

/-- A finite reference replay followed by entry into a negative-one phase. -/
structure TriplingDyadicCycleArm where
  basin : TriplingSignedBasin
  clock : ℕ
  odds : ℕ
  helperTwos : ℕ
  helperThrees : ℕ
  phase : ℕ

namespace TriplingDyadicCycleArm

def mixerFits (a : TriplingDyadicCycleArm) (x : TriplingSignedLift) (limit : ℕ)
    {s : TriplingSignedBasin} (m : TriplingOddRunMixer s) : Prop :=
  5 ≤ a.helperTwos ∧ 4 ≤ a.helperThrees ∧
    m.lowerClock ≤ a.helperTwos ∧ m.upperClock ≤ a.helperTwos ∧
    3 ≤ x.threes + a.odds ∧
    s.index (x.twos - a.clock) (x.threes + a.odds) =
      s.index (a.helperTwos - m.lowerClock) (a.helperThrees + m.lowerOdds) ∧
    a.phase = a.helperTwos - m.upperClock + (a.helperThrees + 2 + m.upperOdds) ∧
    2 ^ a.helperTwos * 3 ^ a.helperThrees < limit

instance (a : TriplingDyadicCycleArm) (x : TriplingSignedLift) (limit : ℕ)
    {s : TriplingSignedBasin} (m : TriplingOddRunMixer s) :
    Decidable (a.mixerFits x limit m) := by
  unfold mixerFits
  infer_instance

def certifies (a : TriplingDyadicCycleArm) (x : TriplingSignedLift) (limit : ℕ) : Prop :=
  x.offset < x.stride ∧ a.clock ≤ x.twos ∧
    TriplingSignedClock x.offset a.basin.offset a.clock a.odds ∧
    match a.basin with
    | .minusOne => a.phase = x.twos - a.clock + (x.threes + a.odds)
    | .minusFive => a.mixerFits x limit triplingOddRunMixerFive
    | .minusSeventeen => a.mixerFits x limit triplingOddRunMixerSeventeen

instance (a : TriplingDyadicCycleArm) (x : TriplingSignedLift) (limit : ℕ) :
    Decidable (a.certifies x limit) := by
  unfold certifies TriplingSignedClock
  cases a.basin <;> infer_instance

end TriplingDyadicCycleArm

private theorem dyadicCycle_price {b : TriplingSignedLift} {price t : ℕ}
    (ht : 0 < t) (hprice : price < b.value 1) : price * t < b.value t := by
  have h₁ : price < b.stride - b.offset := by
    simpa only [TriplingSignedLift.value, mul_one] using hprice
  exact (Nat.mul_lt_mul_of_pos_right h₁ ht).trans_le (by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ ht) _)

private theorem dyadicCycle_iterateLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem dyadicCycle_mixer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (a : TriplingDyadicCycleArm) {s : TriplingSignedBasin} (m : TriplingOddRunMixer s)
    {b x : TriplingSignedLift} {t : ℕ} (ht : 0 < t)
    (h : a.mixerFits x (b.value 1) m) (hbelow : TriplingAgreementBelowWith W P (b.value t)) :
    P ((TriplingSignedLift.mk s.offset (x.twos - a.clock) (x.threes + a.odds)).value t) ↔
      P (3 ^ a.phase * t - 1) := by
  obtain ⟨h5, h4, hl, hr, hq, he, hi, hcost⟩ := h
  have hbasin := triplingSignedBasin_label hp s ht hq (by omega) he
  have hmixer := triplingOddRunMixer_link hp hW m h5 h4 ht hl hr (dyadicCycle_price ht hcost) hbelow
  rw [hi]
  exact hbasin.trans hmixer

private theorem dyadicCycle_arm {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    (a : TriplingDyadicCycleArm) {b x : TriplingSignedLift} {t : ℕ} (ht : 0 < t)
    (h : a.certifies x (b.value 1)) (hbelow : TriplingAgreementBelowWith W P (b.value t)) :
    P (x.value t) ↔ P (3 ^ a.phase * t - 1) := by
  obtain ⟨hx, hclock, hword, he⟩ := h
  let z : TriplingSignedLift := ⟨a.basin.offset, x.twos - a.clock, x.threes + a.odds⟩
  have hlanding : TriplingSignedLanding x z a.clock a.odds :=
    ⟨hx, (Nat.add_sub_of_le hclock).symm, rfl, hword⟩
  have hfirst := dyadicCycle_iterateLabel hp a.clock (x.value t)
  rw [triplingSignedLanding_replay hlanding ht] at hfirst
  refine hfirst.trans ?_
  cases hs : a.basin with
  | minusOne =>
    simp only [hs] at he
    have htrace := adaptive_odd_shift z.twos (3 ^ z.threes * t) (by positivity)
    have hrun := dyadicCycle_iterateLabel hp z.twos (z.value t)
    have heq : z.value t = 2 ^ z.twos * (3 ^ z.threes * t) - 1 := by
      simp only [TriplingSignedLift.value, TriplingSignedLift.stride, mul_assoc, z, hs,
        TriplingSignedBasin.offset]
    conv at hrun => rhs; rw [heq, htrace, ← mul_assoc, ← pow_add]
    simpa only [he, z] using hrun
  | minusFive =>
    simpa only [z, hs] using dyadicCycle_mixer hp hW a triplingOddRunMixerFive ht
      (by simpa only [hs] using he) hbelow
  | minusSeventeen =>
    simpa only [z, hs] using dyadicCycle_mixer hp hW a triplingOddRunMixerSeventeen ht
      (by simpa only [hs] using he) hbelow

/-- Two signed replays and the price of one protected window certify every positive
cofactor of the lift. The target needs no extra ternary precision. -/
theorem triplingAgreement_of_dyadicCycleBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : TriplingSignedLift} (left right : TriplingDyadicCycleArm) {t : ℕ} (ht : 0 < t)
    (hl : left.certifies b (b.value 1)) (hr : right.certifies b.upper (b.value 1))
    (hw : left.phase = right.phase ∨
      (10 ≤ min left.phase right.phase ∧ 1458 * 2 ^ (max left.phase right.phase - 1) < b.value 1))
    (hbelow : TriplingAgreementBelowWith W P (b.value t)) :
    P (b.value t) ↔ P (9 * b.value t - 1) := by
  have hleft := dyadicCycle_arm hp hW left ht hl hbelow
  have hright := dyadicCycle_arm hp hW right ht hr hbelow
  have hw' : TriplingOddRunWindowBudget (b.value t) left.phase right.phase t := by
    rcases hw with he | ⟨hphase, hcost⟩
    · exact Or.inl he
    · exact Or.inr ⟨hphase, by simpa only [mul_assoc] using dyadicCycle_price ht hcost⟩
  have hwindow : P (3 ^ left.phase * t - 1) ↔ P (3 ^ right.phase * t - 1) := by
    rcases le_total left.phase right.phase with h | h
    · apply triplingNegativePhase_lightWindow hp hW h ht _ hbelow
      simpa only [TriplingOddRunWindowBudget, min_eq_left h, max_eq_right h] using hw'
    · apply Iff.symm
      apply triplingNegativePhase_lightWindow hp hW h ht _ hbelow
      simpa only [TriplingOddRunWindowBudget, min_eq_right h, max_eq_left h, eq_comm] using hw'
  rw [← b.upper_value]
  exact hleft.trans (hwindow.trans hright.symm)


/-- A checked route on one odd-cofactor residue, with arbitrary positive lift multiplier. -/
structure TriplingDyadicCycleRow where
  anchor : ℕ
  depth : ℕ
  lift : ℕ
  left : TriplingDyadicCycleArm
  right : TriplingDyadicCycleArm

namespace TriplingDyadicCycleRow

def target (r : TriplingDyadicCycleRow) : TriplingSignedLift :=
  ⟨2 ^ r.depth * r.anchor, r.depth + r.lift, 0⟩

def certified (r : TriplingDyadicCycleRow) : Prop :=
  r.left.certifies r.target (r.target.value 1) ∧
  r.right.certifies r.target.upper (r.target.value 1) ∧
  (r.left.phase = r.right.phase ∨
    (10 ≤ min r.left.phase r.right.phase ∧
      1458 * 2 ^ (max r.left.phase r.right.phase - 1) < r.target.value 1))

instance (r : TriplingDyadicCycleRow) : Decidable r.certified := by
  unfold certified
  infer_instance

end TriplingDyadicCycleRow

/-- The three signed unit-cycle anchors with a certified dyadic budget. -/
def triplingShortDyadicCycleRows : List TriplingDyadicCycleRow := [
  ⟨1, 10, 83, ⟨.minusOne, 10, 0, 0, 0, 83⟩, ⟨.minusSeventeen, 93, 53, 82, 4, 76⟩⟩,
  ⟨1, 11, 83, ⟨.minusOne, 11, 0, 0, 0, 83⟩, ⟨.minusSeventeen, 94, 53, 82, 4, 76⟩⟩,
  ⟨1, 12, 83, ⟨.minusOne, 12, 0, 0, 0, 83⟩, ⟨.minusSeventeen, 95, 53, 82, 4, 76⟩⟩,
  ⟨1, 13, 83, ⟨.minusOne, 13, 0, 0, 0, 83⟩, ⟨.minusSeventeen, 96, 53, 82, 4, 76⟩⟩,
  ⟨1, 14, 129, ⟨.minusOne, 14, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 143, 82, 126, 5, 121⟩⟩,
  ⟨1, 15, 129, ⟨.minusOne, 15, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 144, 82, 126, 5, 121⟩⟩,
  ⟨1, 16, 129, ⟨.minusOne, 16, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 145, 82, 126, 5, 121⟩⟩,
  ⟨1, 17, 129, ⟨.minusOne, 17, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 146, 82, 126, 5, 121⟩⟩,
  ⟨1, 18, 145, ⟨.minusOne, 18, 0, 0, 0, 145⟩, ⟨.minusFive, 163, 91, 136, 4, 133⟩⟩,
  ⟨1, 19, 145, ⟨.minusOne, 19, 0, 0, 0, 145⟩, ⟨.minusFive, 164, 91, 136, 4, 133⟩⟩,
  ⟨1, 20, 213, ⟨.minusOne, 20, 0, 0, 0, 213⟩, ⟨.minusSeventeen, 233, 135, 203, 9, 202⟩⟩,
  ⟨1, 21, 213, ⟨.minusOne, 21, 0, 0, 0, 213⟩, ⟨.minusSeventeen, 234, 135, 203, 9, 202⟩⟩,
  ⟨1, 22, 129, ⟨.minusOne, 22, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 151, 82, 126, 5, 121⟩⟩,
  ⟨1, 23, 129, ⟨.minusOne, 23, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 152, 82, 126, 5, 121⟩⟩,
  ⟨1, 24, 129, ⟨.minusOne, 24, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 153, 82, 126, 5, 121⟩⟩,
  ⟨1, 25, 129, ⟨.minusOne, 25, 0, 0, 0, 129⟩, ⟨.minusSeventeen, 154, 82, 126, 5, 121⟩⟩,
  ⟨1, 26, 164, ⟨.minusOne, 26, 0, 0, 0, 164⟩, ⟨.minusFive, 190, 103, 154, 4, 151⟩⟩,
  ⟨1, 27, 164, ⟨.minusOne, 27, 0, 0, 0, 164⟩, ⟨.minusFive, 191, 103, 154, 4, 151⟩⟩,
  ⟨1, 28, 164, ⟨.minusOne, 28, 0, 0, 0, 164⟩, ⟨.minusFive, 192, 103, 154, 4, 151⟩⟩,
  ⟨1, 29, 164, ⟨.minusOne, 29, 0, 0, 0, 164⟩, ⟨.minusFive, 193, 103, 154, 4, 151⟩⟩,
  ⟨1, 30, 297, ⟨.minusOne, 30, 0, 0, 0, 297⟩, ⟨.minusSeventeen, 327, 188, 291, 6, 287⟩⟩,
  ⟨1, 31, 297, ⟨.minusOne, 31, 0, 0, 0, 297⟩, ⟨.minusSeventeen, 328, 188, 291, 6, 287⟩⟩,
  ⟨1, 32, 389, ⟨.minusOne, 32, 0, 0, 0, 389⟩, ⟨.minusFive, 421, 245, 367, 4, 364⟩⟩,
  ⟨1, 33, 389, ⟨.minusOne, 33, 0, 0, 0, 389⟩, ⟨.minusFive, 422, 245, 367, 4, 364⟩⟩,
  ⟨1, 34, 389, ⟨.minusOne, 34, 0, 0, 0, 389⟩, ⟨.minusFive, 423, 245, 367, 4, 364⟩⟩,
  ⟨1, 35, 389, ⟨.minusOne, 35, 0, 0, 0, 389⟩, ⟨.minusFive, 424, 245, 367, 4, 364⟩⟩,
  ⟨1, 36, 271, ⟨.minusOne, 36, 0, 0, 0, 271⟩, ⟨.minusOne, 307, 169, 0, 0, 171⟩⟩,
  ⟨1, 37, 271, ⟨.minusOne, 37, 0, 0, 0, 271⟩, ⟨.minusOne, 308, 169, 0, 0, 171⟩⟩,
  ⟨1, 38, 297, ⟨.minusOne, 38, 0, 0, 0, 297⟩, ⟨.minusSeventeen, 335, 188, 291, 6, 287⟩⟩,
  ⟨1, 39, 297, ⟨.minusOne, 39, 0, 0, 0, 297⟩, ⟨.minusSeventeen, 336, 188, 291, 6, 287⟩⟩,
  ⟨5, 3, 16, ⟨.minusFive, 9, 4, 11, 5, 9⟩, ⟨.minusFive, 14, 5, 12, 4, 9⟩⟩,
  ⟨5, 4, 60, ⟨.minusFive, 10, 4, 55, 5, 53⟩, ⟨.minusSeventeen, 64, 37, 49, 9, 48⟩⟩,
  ⟨5, 5, 60, ⟨.minusFive, 11, 4, 55, 5, 53⟩, ⟨.minusSeventeen, 65, 37, 49, 9, 48⟩⟩,
  ⟨5, 6, 53, ⟨.minusFive, 12, 4, 48, 5, 46⟩, ⟨.minusOne, 59, 30, 0, 0, 32⟩⟩,
  ⟨5, 7, 53, ⟨.minusFive, 13, 4, 48, 5, 46⟩, ⟨.minusOne, 60, 30, 0, 0, 32⟩⟩,
  ⟨5, 8, 53, ⟨.minusFive, 14, 4, 48, 5, 46⟩, ⟨.minusOne, 61, 30, 0, 0, 32⟩⟩,
  ⟨5, 9, 53, ⟨.minusFive, 15, 4, 48, 5, 46⟩, ⟨.minusOne, 62, 30, 0, 0, 32⟩⟩,
  ⟨5, 10, 76, ⟨.minusFive, 16, 4, 71, 5, 69⟩, ⟨.minusFive, 86, 46, 67, 5, 65⟩⟩,
  ⟨5, 11, 76, ⟨.minusFive, 17, 4, 71, 5, 69⟩, ⟨.minusFive, 87, 46, 67, 5, 65⟩⟩,
  ⟨5, 12, 76, ⟨.minusFive, 18, 4, 71, 5, 69⟩, ⟨.minusFive, 88, 46, 67, 5, 65⟩⟩,
  ⟨5, 13, 76, ⟨.minusFive, 19, 4, 71, 5, 69⟩, ⟨.minusFive, 89, 46, 67, 5, 65⟩⟩,
  ⟨5, 14, 91, ⟨.minusFive, 20, 4, 86, 5, 84⟩, ⟨.minusOne, 105, 54, 0, 0, 56⟩⟩,
  ⟨5, 15, 91, ⟨.minusFive, 21, 4, 86, 5, 84⟩, ⟨.minusOne, 106, 54, 0, 0, 56⟩⟩,
  ⟨5, 16, 91, ⟨.minusFive, 22, 4, 86, 5, 84⟩, ⟨.minusOne, 107, 54, 0, 0, 56⟩⟩,
  ⟨5, 17, 91, ⟨.minusFive, 23, 4, 86, 5, 84⟩, ⟨.minusOne, 108, 54, 0, 0, 56⟩⟩,
  ⟨5, 18, 91, ⟨.minusFive, 24, 4, 86, 5, 84⟩, ⟨.minusOne, 109, 54, 0, 0, 56⟩⟩,
  ⟨5, 19, 91, ⟨.minusFive, 25, 4, 86, 5, 84⟩, ⟨.minusOne, 110, 54, 0, 0, 56⟩⟩,
  ⟨5, 20, 252, ⟨.minusFive, 26, 4, 247, 5, 245⟩, ⟨.minusFive, 272, 157, 235, 4, 232⟩⟩,
  ⟨5, 21, 252, ⟨.minusFive, 27, 4, 247, 5, 245⟩, ⟨.minusFive, 273, 157, 235, 4, 232⟩⟩,
  ⟨5, 22, 152, ⟨.minusFive, 28, 4, 147, 5, 145⟩, ⟨.minusFive, 174, 94, 139, 5, 137⟩⟩,
  ⟨5, 23, 152, ⟨.minusFive, 29, 4, 147, 5, 145⟩, ⟨.minusFive, 175, 94, 139, 5, 137⟩⟩,
  ⟨5, 24, 228, ⟨.minusFive, 30, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 252, 143, 214, 10, 214⟩⟩,
  ⟨5, 25, 228, ⟨.minusFive, 31, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 253, 143, 214, 10, 214⟩⟩,
  ⟨5, 26, 255, ⟨.minusFive, 32, 4, 250, 5, 248⟩, ⟨.minusFive, 281, 159, 238, 4, 235⟩⟩,
  ⟨5, 27, 255, ⟨.minusFive, 33, 4, 250, 5, 248⟩, ⟨.minusFive, 282, 159, 238, 4, 235⟩⟩,
  ⟨5, 28, 252, ⟨.minusFive, 34, 4, 247, 5, 245⟩, ⟨.minusFive, 280, 157, 235, 4, 232⟩⟩,
  ⟨5, 29, 252, ⟨.minusFive, 35, 4, 247, 5, 245⟩, ⟨.minusFive, 281, 157, 235, 4, 232⟩⟩,
  ⟨5, 30, 228, ⟨.minusFive, 36, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 258, 143, 214, 10, 214⟩⟩,
  ⟨5, 31, 228, ⟨.minusFive, 37, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 259, 143, 214, 10, 214⟩⟩,
  ⟨5, 32, 263, ⟨.minusFive, 38, 4, 258, 5, 256⟩, ⟨.minusFive, 295, 164, 244, 5, 242⟩⟩,
  ⟨5, 33, 263, ⟨.minusFive, 39, 4, 258, 5, 256⟩, ⟨.minusFive, 296, 164, 244, 5, 242⟩⟩,
  ⟨5, 34, 263, ⟨.minusFive, 40, 4, 258, 5, 256⟩, ⟨.minusFive, 297, 164, 244, 5, 242⟩⟩,
  ⟨5, 35, 263, ⟨.minusFive, 41, 4, 258, 5, 256⟩, ⟨.minusFive, 298, 164, 244, 5, 242⟩⟩,
  ⟨5, 36, 228, ⟨.minusFive, 42, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 264, 143, 214, 10, 214⟩⟩,
  ⟨5, 37, 228, ⟨.minusFive, 43, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 265, 143, 214, 10, 214⟩⟩,
  ⟨5, 38, 228, ⟨.minusFive, 44, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 266, 143, 214, 10, 214⟩⟩,
  ⟨5, 39, 228, ⟨.minusFive, 45, 4, 223, 5, 221⟩, ⟨.minusSeventeen, 267, 143, 214, 10, 214⟩⟩,
  ⟨17, 2, 31, ⟨.minusSeventeen, 13, 7, 25, 5, 20⟩, ⟨.minusOne, 33, 15, 0, 0, 17⟩⟩,
  ⟨17, 3, 31, ⟨.minusSeventeen, 14, 7, 25, 5, 20⟩, ⟨.minusOne, 34, 15, 0, 0, 17⟩⟩,
  ⟨17, 4, 31, ⟨.minusSeventeen, 15, 7, 25, 5, 20⟩, ⟨.minusOne, 35, 15, 0, 0, 17⟩⟩,
  ⟨17, 5, 31, ⟨.minusSeventeen, 16, 7, 25, 5, 20⟩, ⟨.minusOne, 36, 15, 0, 0, 17⟩⟩,
  ⟨17, 6, 65, ⟨.minusSeventeen, 17, 7, 59, 5, 54⟩, ⟨.minusFive, 71, 38, 55, 5, 53⟩⟩,
  ⟨17, 7, 65, ⟨.minusSeventeen, 18, 7, 59, 5, 54⟩, ⟨.minusFive, 72, 38, 55, 5, 53⟩⟩,
  ⟨17, 8, 65, ⟨.minusSeventeen, 19, 7, 59, 5, 54⟩, ⟨.minusFive, 73, 38, 55, 5, 53⟩⟩,
  ⟨17, 9, 65, ⟨.minusSeventeen, 20, 7, 59, 5, 54⟩, ⟨.minusFive, 74, 38, 55, 5, 53⟩⟩,
  ⟨17, 10, 134, ⟨.minusSeventeen, 21, 7, 128, 5, 123⟩, ⟨.minusOne, 144, 80, 0, 0, 82⟩⟩,
  ⟨17, 11, 134, ⟨.minusSeventeen, 22, 7, 128, 5, 123⟩, ⟨.minusOne, 145, 80, 0, 0, 82⟩⟩,
  ⟨17, 12, 115, ⟨.minusSeventeen, 23, 7, 109, 5, 104⟩, ⟨.minusOne, 127, 68, 0, 0, 70⟩⟩,
  ⟨17, 13, 115, ⟨.minusSeventeen, 24, 7, 109, 5, 104⟩, ⟨.minusOne, 128, 68, 0, 0, 70⟩⟩,
  ⟨17, 14, 115, ⟨.minusSeventeen, 25, 7, 109, 5, 104⟩, ⟨.minusOne, 129, 68, 0, 0, 70⟩⟩,
  ⟨17, 15, 115, ⟨.minusSeventeen, 26, 7, 109, 5, 104⟩, ⟨.minusOne, 130, 68, 0, 0, 70⟩⟩,
  ⟨17, 16, 134, ⟨.minusSeventeen, 27, 7, 128, 5, 123⟩, ⟨.minusOne, 150, 80, 0, 0, 82⟩⟩,
  ⟨17, 17, 134, ⟨.minusSeventeen, 28, 7, 128, 5, 123⟩, ⟨.minusOne, 151, 80, 0, 0, 82⟩⟩,
  ⟨17, 18, 244, ⟨.minusSeventeen, 29, 7, 238, 5, 233⟩, ⟨.minusSeventeen, 262, 152, 236, 5, 231⟩⟩,
  ⟨17, 19, 244, ⟨.minusSeventeen, 30, 7, 238, 5, 233⟩, ⟨.minusSeventeen, 263, 152, 236, 5, 231⟩⟩,
  ⟨17, 20, 233, ⟨.minusSeventeen, 31, 7, 227, 5, 222⟩, ⟨.minusFive, 253, 144, 214, 5, 212⟩⟩,
  ⟨17, 21, 233, ⟨.minusSeventeen, 32, 7, 227, 5, 222⟩, ⟨.minusFive, 254, 144, 214, 5, 212⟩⟩,
  ⟨17, 22, 233, ⟨.minusSeventeen, 33, 7, 227, 5, 222⟩, ⟨.minusFive, 255, 144, 214, 5, 212⟩⟩,
  ⟨17, 23, 233, ⟨.minusSeventeen, 34, 7, 227, 5, 222⟩, ⟨.minusFive, 256, 144, 214, 5, 212⟩⟩,
  ⟨17, 24, 233, ⟨.minusSeventeen, 35, 7, 227, 5, 222⟩, ⟨.minusFive, 257, 144, 214, 5, 212⟩⟩,
  ⟨17, 25, 233, ⟨.minusSeventeen, 36, 7, 227, 5, 222⟩, ⟨.minusFive, 258, 144, 214, 5, 212⟩⟩,
  ⟨17, 26, 233, ⟨.minusSeventeen, 37, 7, 227, 5, 222⟩, ⟨.minusFive, 259, 144, 214, 5, 212⟩⟩,
  ⟨17, 27, 233, ⟨.minusSeventeen, 38, 7, 227, 5, 222⟩, ⟨.minusFive, 260, 144, 214, 5, 212⟩⟩,
  ⟨17, 28, 290, ⟨.minusSeventeen, 39, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 318, 181, 280, 6, 276⟩⟩,
  ⟨17, 29, 290, ⟨.minusSeventeen, 40, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 319, 181, 280, 6, 276⟩⟩,
  ⟨17, 30, 290, ⟨.minusSeventeen, 41, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 320, 181, 280, 6, 276⟩⟩,
  ⟨17, 31, 290, ⟨.minusSeventeen, 42, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 321, 181, 280, 6, 276⟩⟩,
  ⟨17, 32, 290, ⟨.minusSeventeen, 43, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 322, 181, 280, 6, 276⟩⟩,
  ⟨17, 33, 290, ⟨.minusSeventeen, 44, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 323, 181, 280, 6, 276⟩⟩,
  ⟨17, 34, 290, ⟨.minusSeventeen, 45, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 324, 181, 280, 6, 276⟩⟩,
  ⟨17, 35, 290, ⟨.minusSeventeen, 46, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 325, 181, 280, 6, 276⟩⟩,
  ⟨17, 36, 290, ⟨.minusSeventeen, 47, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 326, 181, 280, 6, 276⟩⟩,
  ⟨17, 37, 290, ⟨.minusSeventeen, 48, 7, 284, 5, 279⟩, ⟨.minusSeventeen, 327, 181, 280, 6, 276⟩⟩,
  ⟨17, 38, 493, ⟨.minusSeventeen, 49, 7, 487, 5, 482⟩, ⟨.minusFive, 531, 308, 460, 5, 458⟩⟩,
  ⟨17, 39, 493, ⟨.minusSeventeen, 50, 7, 487, 5, 482⟩, ⟨.minusFive, 532, 308, 460, 5, 458⟩⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 25000000 in
set_option exponentiation.threshold 1200 in
private theorem triplingShortDyadicCycleRows_certified :
    ∀ r ∈ triplingShortDyadicCycleRows, r.certified := by
  decide

def TriplingShortDyadicCycleCovered (b : ℕ) : Prop :=
  ∃ r ∈ triplingShortDyadicCycleRows, ∃ t, 0 < t ∧ r.target.value t = b

theorem triplingAgreement_of_shortDyadicCycleCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingShortDyadicCycleCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨r, hr, t, ht, rfl⟩ := h
  obtain ⟨hl, hr, hw⟩ := triplingShortDyadicCycleRows_certified r hr
  exact triplingAgreement_of_dyadicCycleBudget hp hW r.left r.right ht hl hr hw hbelow

#print axioms triplingAgreement_of_dyadicCycleBudget
#print axioms triplingAgreement_of_shortDyadicCycleCovered

end CollatzConjecture
