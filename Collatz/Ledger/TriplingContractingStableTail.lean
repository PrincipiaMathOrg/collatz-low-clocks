import Collatz.Ledger.TriplingContractingStableEven
import Collatz.Ledger.TriplingMixedStableTernary

namespace CollatzConjecture

open Function

def TriplingContractingStableTailCovered (b x : ℕ) : Prop :=
  TriplingContractingStableRationalCovered (fun y => y % 8 ≠ 5) b x

set_option maxHeartbeats 2200000 in
private theorem contractingStableTail_adjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hy : 0 < y) (h8 : y % 8 = 1) (hternary : 6561 ∣ 5 * y - 1)
    (hbudget : 16384 * y ≤ 243 * b) (hbelow : TriplingAgreementBelowWith W P b) :
    P y ↔ P (9 * y - 1) := by
  let k := y / 8
  have he : y = 8 * k + 1 := by clear * - h8; dsimp only [k]; omega
  have ha : 8 * (9 * k + 1) + 1 = 9 * y := by rw [he]; ring
  have hb : 32 * y ≤ b := by clear * - hbudget; omega
  have hpairs := triplingAgreement_of_adjacentStableContraction hp hW hy ha hternary hb hbelow
  rw [he]
  exact (triplingAgreement_iff_contractingAdjacentExit hp k).mpr hpairs.symm

set_option maxHeartbeats 2200000 in
private theorem contractingStableTail_terminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b y c : ℕ} (hy : 0 < y) (hexit : y % 8 ≠ 5) (hternary : 6561 ∣ 5 * y - 1)
    (hbudget : 16384 * y ≤ 243 * b) (hc : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W b)
    (hshape : 243 * c + 4346 = 16384 * y) (hbelow : TriplingAgreementBelowWith W P b) :
    P y ↔ P (9 * y - 1) := by
  by_cases heven : Even y
  · exact triplingAgreement_of_evenStableRationalHelper hp hy heven hc hc9 hprice hshape hbelow
  by_cases hmixed : y % 4 = 3
  · have hdiv : 243 ∣ 5 * y - 1 := (by decide : 243 ∣ 6561).trans hternary
    exact triplingAgreement_of_mixedStableContact hp hmixed hdiv hshape hc hc9 hprice hbelow
  have hodd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
  have hy8 : y % 8 = 1 := by clear * - hodd hmixed hexit; omega
  exact contractingStableTail_adjacent hp hW hy hy8 hternary hbudget hbelow

set_option maxHeartbeats 2200000 in
/-- Every residue at the end of a funded stabilized run has a comparison. -/
theorem triplingAgreement_of_contractingStableTailCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingStableTailCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) :=
  triplingAgreement_of_contractingStableRationalCovered (exit := fun y => y % 8 ≠ 5)
    hp hW h (fun hy h8 ht hb hc hc9 hprice hs =>
      contractingStableTail_terminal hp hW hy h8 ht hb hc hc9 hprice hs hbelow)

/-- The maximal certified run ends outside the contracting residue. -/
theorem triplingContractingStep_atLast {x r : ℕ} (hx : 0 < x) (hdiv : 8 ^ r ∣ 5 * x - 1)
    (hlast : ¬8 ^ (r + 1) ∣ 5 * x - 1) : triplingContractingStep^[r] x % 8 ≠ 5 := by
  intro he
  let y := triplingContractingStep^[r] x
  change y % 8 = 5 at he
  have h8 : 8 ∣ 5 * y - 1 := ⟨3 + 5 * (y / 8), by clear * - he; omega⟩
  have h := Nat.mul_dvd_mul_left (8 ^ r) h8
  rw [← pow_succ, (triplingContractingStep_iterateMetric hx hdiv).2.2] at h
  exact hlast ((((by decide : Nat.Coprime 8 3).pow_left (r + 1)).pow_right r).dvd_of_dvd_mul_left h)

/-- The number of certified contractions is finite and at least the
length of any certified prefix. -/
theorem triplingContractingStep_existsLast {x R : ℕ} (hx : 0 < x)
    (hprefix : 8 ^ R ∣ 5 * x - 1) :
    ∃ r, R ≤ r ∧ 8 ^ r ∣ 5 * x - 1 ∧ ¬8 ^ (r + 1) ∣ 5 * x - 1 := by
  let n := 5 * x - 1
  have hn : 0 < n := by dsimp only [n]; omega
  have hpow (j : ℕ) : j < (8 : ℕ) ^ j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have he : ∃ j : ℕ, ¬8 ^ j ∣ n :=
    ⟨n, fun h => (not_le_of_gt (hpow n)) (Nat.le_of_dvd hn h)⟩
  let s := Nat.find he
  have hs : ¬8 ^ s ∣ n := Nat.find_spec he
  have hspos : 0 < s := by
    by_contra h
    have h0 : s = 0 := by omega
    rw [h0, pow_zero] at hs
    exact hs (one_dvd _)
  have hsR : R < s := by
    by_contra h
    exact hs ((Nat.pow_dvd_pow 8 (by omega : s ≤ R)).trans hprefix)
  have hbefore : 8 ^ (s - 1) ∣ n := by
    by_contra h
    have hmin := Nat.find_min' he h
    change s ≤ s - 1 at hmin
    omega
  exact ⟨s - 1, by omega, hbefore, by rwa [Nat.sub_add_cancel hspos]⟩

/-- Exact guard in terms of the last contraction and its remaining budget. -/
theorem triplingContractingStableTailCovered_of_last {x b r : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hlast : ¬8 ^ (r + 1) ∣ 5 * x - 1)
    (hternary : 6561 ∣ 5 * (triplingContractingStep^[r] x) - 1)
    (hq : ((5 * (triplingContractingStep^[r] x) - 1) / 6561) % 9 ≠ 7)
    (hbudget : 16384 * (triplingContractingStep^[r] x) ≤ 243 * b) :
    TriplingContractingStableTailCovered b x := by
  obtain ⟨q, he⟩ := hternary
  have hquo : (5 * (triplingContractingStep^[r] x) - 1) / 6561 = q := by
    rw [he]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 6561)
  rw [hquo] at hq
  exact ⟨r, q, hx, hdiv, triplingContractingStep_atLast hx hdiv hlast, he, hq, hbudget⟩

/-- A certified prefix of eight contractions closes every terminal for
an initial base in ternary class two and within the original raw budget. -/
theorem triplingContractingStableTailCovered_of_eight {x b : ℕ} (hx : 0 < x)
    (hxb : x ≤ b) (hternary : x % 3 = 2) (hprefix : 8 ^ 8 ∣ 5 * x - 1) :
    TriplingContractingStableTailCovered b x := by
  obtain ⟨r, hr, hdiv, hlast⟩ := triplingContractingStep_existsLast hx hprefix
  apply triplingContractingStableRationalCovered_of_initial
    (s := 1) (p := 3 + 5 * (x / 3)) hx hxb hdiv (by omega) (by omega) (by omega) _
    (triplingContractingStep_atLast hx hdiv hlast)
  omega

/-- A ninth certified contraction supplies the required ternary digits
without a residue hypothesis on the original coordinate. -/
theorem triplingContractingStableTailCovered_of_nine {x b : ℕ} (hx : 0 < x)
    (hxb : x ≤ b) (hprefix : 8 ^ 9 ∣ 5 * x - 1) : TriplingContractingStableTailCovered b x := by
  obtain ⟨r, hr, hdiv, hlast⟩ := triplingContractingStep_existsLast hx hprefix
  apply triplingContractingStableRationalCovered_of_initial
    (s := 0) (p := 5 * x - 1) hx hxb hdiv (by omega) (by omega) (by simp) _
    (triplingContractingStep_atLast hx hdiv hlast)
  omega

theorem triplingContractingStableTailCovered_clockTwo (k : ℕ)
    (hprefix : 8 ^ 7 ∣ 5 * (14 + 27 * k) - 1) :
    TriplingContractingStableTailCovered (37 + 72 * k) (14 + 27 * k) := by
  have hx : 0 < 14 + 27 * k := by omega
  obtain ⟨r, hr, hdiv, hlast⟩ := triplingContractingStep_existsLast hx hprefix
  exact triplingContractingStableRationalCovered_clockTwo k hr hdiv
    (triplingContractingStep_atLast hx hdiv hlast)

theorem triplingContractingStableTailCovered_clockFour (k : ℕ)
    (hprefix : 8 ^ 7 ∣ 5 * (62 + 243 * k) - 1) :
    TriplingContractingStableTailCovered (73 + 288 * k) (62 + 243 * k) := by
  have hx : 0 < 62 + 243 * k := by omega
  obtain ⟨r, hr, hdiv, hlast⟩ := triplingContractingStep_existsLast hx hprefix
  exact triplingContractingStableRationalCovered_clockFour k hr hdiv
    (triplingContractingStep_atLast hx hdiv hlast)

theorem triplingContractingStableTailCovered_phaseSix {d u v z : ℕ}
    (hd : d = 3 ∨ d = 4) (hshape : 729 * u = 1 + 8 * v) (hv : Odd v)
    (hTv : shortcutStep v = 8 * (6 * z + 1)) (hz : Odd z)
    (hprefix : 8 ^ 6 ∣ 5 * shortcutStep z - 1) :
    TriplingContractingStableTailCovered (2 ^ d * u) (shortcutStep z) := by
  have hx : 0 < shortcutStep z := by
    have hzpos := hz.pos
    simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
    omega
  obtain ⟨r, hr, hdiv, hlast⟩ := triplingContractingStep_existsLast hx hprefix
  exact triplingContractingStableRationalCovered_phaseSix hd hshape hv hTv hz hr hdiv
    (triplingContractingStep_atLast hx hdiv hlast)

def TriplingLowClockStableTailCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry TriplingContractingStableTailCovered b

theorem triplingAgreement_of_lowClockStableTailCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockStableTailCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun ht hb => triplingAgreement_of_contractingStableTailCovered hp hW ht hb) hadm h hbelow

#print axioms triplingAgreement_of_contractingStableTailCovered
#print axioms triplingContractingStep_atLast
#print axioms triplingContractingStep_existsLast
#print axioms triplingContractingStableTailCovered_of_last
#print axioms triplingContractingStableTailCovered_of_eight
#print axioms triplingContractingStableTailCovered_of_nine
#print axioms triplingContractingStableTailCovered_clockTwo
#print axioms triplingContractingStableTailCovered_clockFour
#print axioms triplingContractingStableTailCovered_phaseSix
#print axioms triplingAgreement_of_lowClockStableTailCovered

end CollatzConjecture
