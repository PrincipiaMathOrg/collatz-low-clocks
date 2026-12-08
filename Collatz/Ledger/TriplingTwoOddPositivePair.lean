import Collatz.Ledger.TriplingLowerPositiveRun
import Collatz.Ledger.TriplingUpperTwoOddShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 700

private theorem twoOddPairLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a z n : ℕ} (h : shortcutStep^[n] a = z) : P a ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def twoOddPairPreimage (C A : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 =>
    let r := twoOddPairPreimage C A h
    if ((C * r + A) / 2 ^ h) % 2 = 0 then r else r + 2 ^ h

private theorem twoOddPairPreimage_spec (C A : ℕ) (hC : Odd C) (h : ℕ) :
    twoOddPairPreimage C A h < 2 ^ h ∧ 2 ^ h ∣ C * twoOddPairPreimage C A h + A := by
  induction h with
  | zero => simp [twoOddPairPreimage]
  | succ h ih =>
    let r := twoOddPairPreimage C A h
    obtain ⟨hr, k, hk⟩ := ih
    change C * r + A = 2 ^ h * k at hk
    have hdiv : (C * r + A) / 2 ^ h = k := by
      rw [hk, mul_comm, Nat.mul_div_cancel _ (by positivity)]
    change r < 2 ^ h at hr
    change (if ((C * r + A) / 2 ^ h) % 2 = 0 then r else r + 2 ^ h) < 2 ^ (h + 1) ∧
      2 ^ (h + 1) ∣ C * (if ((C * r + A) / 2 ^ h) % 2 = 0 then r else r + 2 ^ h) + A
    rw [hdiv, pow_succ]
    by_cases he : k % 2 = 0
    · rw [ite_eq_left he, hk]
      have hd : 2 ∣ k := Nat.dvd_of_mod_eq_zero he
      exact ⟨by omega, Nat.mul_dvd_mul_left _ hd⟩
    · rw [ite_eq_right he, show C * (r + 2 ^ h) + A = (C * r + A) + 2 ^ h * C by ring,
        hk, ← Nat.mul_add]
      have hd : 2 ∣ k + C := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hC; omega)
      exact ⟨by omega, Nat.mul_dvd_mul_left _ hd⟩

private theorem twoOddPairPreimage_unique (C A : ℕ) (hC : Odd C) (h : ℕ) {r : ℕ}
    (hr : r < 2 ^ h) (hd : 2 ^ h ∣ C * r + A) : r = twoOddPairPreimage C A h := by
  obtain ⟨hrs, hds⟩ := twoOddPairPreimage_spec C A hC h
  have hc : Nat.Coprime (2 ^ h) C := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro he
    have hz := Nat.mod_eq_zero_of_dvd he
    have ho := Nat.odd_iff.mp hC
    omega)).pow_left h
  have hcompare {x y : ℕ} (hx : x < 2 ^ h) (hab : y ≤ x)
      (hleft : 2 ^ h ∣ C * x + A) (hright : 2 ^ h ∣ C * y + A) : x = y := by
    have hd := Nat.dvd_sub hleft hright
    rw [show C * x + A - (C * y + A) = C * (x - y) by rw [Nat.mul_sub]; omega] at hd
    have h := hc.dvd_of_dvd_mul_left hd
    by_contra he
    have hle := Nat.le_of_dvd (show 0 < x - y by omega) h
    omega
  rcases le_total r (twoOddPairPreimage C A h) with hl | hr'
  · exact (hcompare hrs hl hds hd).symm
  · exact hcompare hr hr' hd hds

/-- The canonical lower residue with exact total upper depth `G`. -/
def triplingTwoOddPositiveReference (D g G : ℕ) : ℕ :=
  twoOddPairPreimage (3 ^ (D + 2)) (triplingTwoOddShallowOffset g + 2 ^ G) (G + 1)

/-- The upper endpoint at the canonical lower reference. -/
def triplingTwoOddPositiveEndpoint (D g G : ℕ) : ℕ :=
  (3 ^ (D + 2) * triplingTwoOddPositiveReference D g G + triplingTwoOddShallowOffset g) / 2 ^ G

theorem triplingTwoOddPositiveReference_spec {D g G : ℕ} (hg : 2 ≤ g) (hG : g + 2 ≤ G) :
    let r := triplingTwoOddPositiveReference D g G
    let R := triplingTwoOddPositiveEndpoint D g G
    r < 2 ^ (G + 1) ∧ Odd r ∧ 3 ^ (D + 2) * r + triplingTwoOddShallowOffset g = 2 ^ G * R ∧ Odd R := by
  let r := triplingTwoOddPositiveReference D g G
  let R := triplingTwoOddPositiveEndpoint D g G
  let M := (3 : ℕ) ^ (D + 2)
  let A := triplingTwoOddShallowOffset g
  have hM : Odd M := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨hr, k, hk⟩ := twoOddPairPreimage_spec M (A + 2 ^ G) hM (G + 1)
  change M * r + (A + 2 ^ G) = 2 ^ (G + 1) * k at hk
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    have hh : 0 < (2 : ℕ) ^ G := by positivity
    omega
  have hshape : M * r + A = 2 ^ G * (2 * k - 1) := by
    rw [pow_succ, mul_assoc] at hk
    rw [Nat.mul_sub, mul_one]
    omega
  have hR : R = 2 * k - 1 := by
    change (M * r + A) / 2 ^ G = 2 * k - 1
    rw [hshape, mul_comm, Nat.mul_div_cancel _ (by positivity)]
  have hoddR : Odd R := ⟨k - 1, by omega⟩
  have hA : A % 2 = 1 := by
    have hpow : (2 : ℕ) ^ g = 2 * 2 ^ (g - 1) := by
      rw [← pow_succ', show g - 1 + 1 = g by omega]
    have hbound : 4 ≤ (2 : ℕ) ^ g := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hg
    change (5 * 2 ^ g - 9) % 2 = 1
    rw [hpow] at hbound ⊢
    omega
  have hv : (2 : ℕ) ∣ 2 ^ G * R :=
    (Nat.pow_dvd_pow 2 (show 1 ≤ G by omega)).trans (dvd_mul_right _ _)
  have hE : M * r + A = 2 ^ G * R := by rw [hR]; exact hshape
  have hmod := congrArg (fun n : ℕ => n % 2) hE
  rw [Nat.add_mod, Nat.mul_mod M r, Nat.odd_iff.mp hM, one_mul, Nat.mod_mod,
    hA, Nat.mod_eq_zero_of_dvd hv] at hmod
  exact ⟨hr, Nat.odd_iff.mpr (by omega), hE, hoddR⟩

/-- Every odd upper endpoint selects the same lower residue at its exact depth. -/
theorem triplingTwoOddPositiveReference_unique {D g G r R : ℕ} (hr : r < 2 ^ (G + 1)) (hR : Odd R)
    (h : 3 ^ (D + 2) * r + triplingTwoOddShallowOffset g = 2 ^ G * R) :
    r = triplingTwoOddPositiveReference D g G := by
  apply twoOddPairPreimage_unique _ _ ((by decide : Odd (3 : ℕ)).pow) _ hr
  obtain ⟨k, hk⟩ := hR
  refine ⟨k + 1, ?_⟩
  rw [← Nat.add_assoc, h, hk, pow_succ]
  ring

/-- Two certified positive reference clocks for arbitrary first and total
halving depths after the upper two-odd prefix. -/
structure TriplingTwoOddPositivePair (D g G : ℕ) where
  lower : ℕ
  upper : ℕ
  lowerOdd : Odd lower
  upperOdd : Odd upper
  shape : 3 ^ (D + 2) * lower + triplingTwoOddShallowOffset g = 2 ^ G * upper
  lowerClock : ℕ
  lowerOdds : ℕ
  upperClock : ℕ
  upperOdds : ℕ
  lowerLanding : shortcutStep^[lowerClock] lower = 1
  lowerSlope : shortcutSlope lowerClock lower = 3 ^ lowerOdds
  upperLanding : shortcutStep^[upperClock] upper = 1
  upperSlope : shortcutSlope upperClock upper = 3 ^ upperOdds

namespace TriplingTwoOddPositivePair

/-- Attach exact reference clocks to the canonical residue. -/
def ofClocks {D g G : ℕ} (hg : 2 ≤ g) (hG : g + 2 ≤ G) (l o r p : ℕ)
    (hL : shortcutStep^[l] (triplingTwoOddPositiveReference D g G) = 1)
    (ho : shortcutSlope l (triplingTwoOddPositiveReference D g G) = 3 ^ o)
    (hR : shortcutStep^[r] (triplingTwoOddPositiveEndpoint D g G) = 1)
    (hp : shortcutSlope r (triplingTwoOddPositiveEndpoint D g G) = 3 ^ p) :
    TriplingTwoOddPositivePair D g G :=
  ⟨triplingTwoOddPositiveReference D g G, triplingTwoOddPositiveEndpoint D g G,
    (triplingTwoOddPositiveReference_spec hg hG).2.1, (triplingTwoOddPositiveReference_spec hg hG).2.2.2,
    (triplingTwoOddPositiveReference_spec hg hG).2.2.1, l, o, r, p, hL, ho, hR, hp⟩

abbrev leftIndex {D g G : ℕ} (p : TriplingTwoOddPositivePair D g G) (s : ℕ) : ℕ :=
  (s - p.lowerClock) / 2 - 2 + p.lowerOdds

abbrev rightIndex {D g G : ℕ} (p : TriplingTwoOddPositivePair D g G) (s : ℕ) : ℕ :=
  (s - G - p.upperClock) / 2 - 2 + (D + 2 + p.upperOdds)

abbrev index {D g G : ℕ} (p : TriplingTwoOddPositivePair D g G) (s : ℕ) : ℕ :=
  max (p.leftIndex s) (p.rightIndex s)

abbrev Precision {D g G : ℕ} (p : TriplingTwoOddPositivePair D g G) (s : ℕ) : Prop :=
  p.lowerClock + 6 ≤ s ∧ G + p.upperClock + 6 ≤ s

abbrev Budget {D g G : ℕ} (p : TriplingTwoOddPositivePair D g G) (d s : ℕ) : Prop :=
  1048576 * 25 * 3 ^ (p.index s) < 2 ^ (d + s)

end TriplingTwoOddPositivePair

/-- Once the two exact finite clocks are supplied, their lifts can be joined
with a common support budget at every upper depth. -/
theorem triplingAgreement_of_twoOddPositivePairWithCost {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D g G u s w : ℕ} (p : TriplingTwoOddPositivePair D g G)
    (hg : 2 ≤ g) (hG : g + 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hs : p.Precision s) (hw : Odd w) (hu : u = p.lower + 2 ^ s * w)
    (hprice : 1048576 * (1 + 24 * (3 ^ (p.index s) * w)) < W (2 ^ d * u))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hsL, hsU⟩ := hs
  let X := p.upper + 2 ^ (s - G) * (3 ^ (D + 2) * w)
  have hX : 3 ^ (D + 2) * u + triplingTwoOddShallowOffset g = 2 ^ G * X := by
    rw [hu, Nat.mul_add, show 3 ^ (D + 2) * p.lower + 3 ^ (D + 2) * (2 ^ s * w) +
      triplingTwoOddShallowOffset g =
        (3 ^ (D + 2) * p.lower + triplingTwoOddShallowOffset g) + 3 ^ (D + 2) * (2 ^ s * w) by ring,
      p.shape, show (2 : ℕ) ^ s = 2 ^ G * 2 ^ (s - G) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    dsimp only [X]
    ring
  have huPos : 0 < u := by have := hw.pos; rw [hu]; positivity
  obtain ⟨v, hv, _, _, hrun, _⟩ := triplingTwoOddShallow_prefix huPos hg hG hX
  have hU := (triplingUpperHalving_upperLabel hp huPos hg hphase hv).trans
    ((twoOddPairLabel hp hrun).trans (twoOddPairLabel hp (shortcutFork_halvings (G - (g + 2)) X)))
  let L := s - p.lowerClock
  let U := s - G - p.upperClock
  let k := L / 2 - 2
  let j := U / 2 - 2
  let e := L % 2
  let f := U % 2
  have hk : 0 < k := by dsimp [k, L]; omega
  have hj : 0 < j := by dsimp [j, U]; omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have hf : f ≤ 1 := by dsimp [f]; omega
  have hL : s = p.lowerClock + 2 * (k + 2) + e := by dsimp [k, e, L]; omega
  have hR : s - G = p.upperClock + 2 * (j + 2) + f := by dsimp [j, f, U]; omega
  have hLeft : u = p.lower + 2 ^ (p.lowerClock + 2 * (k + 2) + e) * (1 * w) := by
    rwa [← hL, one_mul]
  have hRight : X = p.upper + 2 ^ (p.upperClock + 2 * (j + 2) + f) * (3 ^ (D + 2) * w) := by rw [← hR]
  have hmid := triplingLabels_of_positiveExitProfilesWith hp hW (E := p.lowerOdds) (E' := D + 2 + p.upperOdds)
    hj hk he hf hw hLeft hRight p.lowerLanding p.upperLanding (by simpa using p.lowerSlope)
    (by rw [p.upperSlope, mul_comm (3 ^ p.upperOdds), ← pow_add]) hprice hbelow
  exact (twoOddPairLabel hp (shortcutFork_halvings d u)).trans (hmid.trans hU.symm)

/-- The slope comparison pays the whole support at the full weight cap. -/
theorem triplingAgreement_of_twoOddPositivePair {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D g G u s w : ℕ} (p : TriplingTwoOddPositivePair D g G)
    (hg : 2 ≤ g) (hG : g + 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hs : p.Precision s) (hw : Odd w) (hu : u = p.lower + 2 ^ s * w) (hbudget : p.Budget d s)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hwpos := hw.pos
  have h25 : 1 + 24 * (3 ^ (p.index s) * w) ≤ 25 * (3 ^ (p.index s) * w) := by
    have hz : 0 < 3 ^ (p.index s) * w := by positivity
    omega
  have hL : 2 ^ (d + s) * w ≤ 2 ^ d * u := by
    rw [hu, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hprice : 1048576 * (1 + 24 * (3 ^ (p.index s) * w)) < W (2 ^ d * u) := calc
    _ ≤ 1048576 * (25 * (3 ^ (p.index s) * w)) := Nat.mul_le_mul_left _ h25
    _ = (1048576 * 25 * 3 ^ (p.index s)) * w := by ring
    _ < 2 ^ (d + s) * w := Nat.mul_lt_mul_of_pos_right hbudget hwpos
    _ ≤ _ := hL.trans ((extendedTriplingWeight_ge _).trans (hW.1 _))
  exact triplingAgreement_of_twoOddPositivePairWithCost hp hW p hg hG hphase hs hw hu hprice hbelow

private theorem twoOddPair_budgetStep {d D g G s : ℕ} (p : TriplingTwoOddPositivePair D g G)
    (hs : p.Precision s) (h : p.Budget d s) : p.Budget d (s + 2) := by
  obtain ⟨hL, hR⟩ := hs
  have hl : p.leftIndex (s + 2) = p.leftIndex s + 1 := by
    dsimp [TriplingTwoOddPositivePair.leftIndex]
    omega
  have hr : p.rightIndex (s + 2) = p.rightIndex s + 1 := by
    dsimp [TriplingTwoOddPositivePair.rightIndex]
    omega
  have hi : p.index (s + 2) = p.index s + 1 := by
    change max (p.leftIndex (s + 2)) (p.rightIndex (s + 2)) =
      max (p.leftIndex s) (p.rightIndex s) + 1
    rw [hl, hr]
    omega
  change 1048576 * 25 * 3 ^ p.index (s + 2) < 2 ^ (d + (s + 2))
  rw [hi, pow_succ, ← mul_assoc, show d + (s + 2) = d + s + 2 by omega, pow_add]
  exact (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 3)).trans_le
    (Nat.mul_le_mul_left _ (by decide : 3 ≤ 2 ^ 2))

theorem triplingTwoOddPositivePairBudget_of_parities {d D g G S s : ℕ}
    (p : TriplingTwoOddPositivePair D g G) (hS : p.Precision S) (hs : S ≤ s)
    (h0 : p.Budget d S) (h1 : p.Budget d (S + 1)) : p.Budget d s := by
  have hiter (r : ℕ) (hr : S ≤ r) (h : p.Budget d r) (n : ℕ) : p.Budget d (r + 2 * n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hprec : p.Precision (r + 2 * n) := ⟨hS.1.trans (by omega), hS.2.trans (by omega)⟩
      have hn := twoOddPair_budgetStep p hprec ih
      rwa [show r + 2 * n + 2 = r + 2 * (n + 1) by omega] at hn
  let n := (s - S) / 2
  have hcases : s = S + 2 * n ∨ s = S + 1 + 2 * n := by dsimp [n]; omega
  rcases hcases with h | h
  · rw [h]; exact hiter _ le_rfl h0 n
  · rw [h]; exact hiter _ (by omega) h1 n

/-- A finite sufficient precision computed directly from both clocks and
their odd counts. Optimized budgets can use the parity test instead. -/
def triplingTwoOddPositivePairSufficientPrecision {D g G : ℕ} (p : TriplingTwoOddPositivePair D g G) : ℕ :=
  let E := max p.lowerOdds (D + 2 + p.upperOdds)
  max (max (p.lowerClock + 6) (G + p.upperClock + 6)) (6 * (Nat.log2 (1048576 * 25 * 3 ^ E) + 1))

theorem triplingTwoOddPositivePairSufficientPrecision_spec {d D g G s : ℕ}
    (p : TriplingTwoOddPositivePair D g G) (hs : triplingTwoOddPositivePairSufficientPrecision p ≤ s) :
    p.Precision s ∧ p.Budget d s := by
  let E := max p.lowerOdds (D + 2 + p.upperOdds)
  let A := 1048576 * 25 * 3 ^ E
  let K := Nat.log2 A + 1
  let n := s / 2
  change max (max (p.lowerClock + 6) (G + p.upperClock + 6)) (6 * K) ≤ s at hs
  obtain ⟨hclocks, hbits⟩ := max_le_iff.mp hs
  have hprec : p.Precision s := max_le_iff.mp hclocks
  refine ⟨hprec, ?_⟩
  have hN : 3 * K ≤ n := by dsimp [n]; omega
  have hK : A < 2 ^ K := (Nat.log2_lt (by positivity : A ≠ 0)).1 (by dsimp [K]; omega)
  have hseed : 2 ^ K * 3 ^ (3 * K) ≤ 4 ^ (3 * K) := by
    rw [pow_mul 3, pow_mul 4, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2 * 3 ^ 3 ≤ 4 ^ 3) _
  have hN' : (2 : ℕ) ^ K * 3 ^ n ≤ 4 ^ n := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hN
    rw [ha, pow_add 3 (3 * K), pow_add 4 (3 * K), ← mul_assoc]
    exact Nat.mul_le_mul hseed (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) _)
  have hps : p.index s ≤ n + E := by
    have hL : p.lowerOdds ≤ E := le_max_left _ _
    have hR : D + 2 + p.upperOdds ≤ E := le_max_right _ _
    dsimp [TriplingTwoOddPositivePair.index, TriplingTwoOddPositivePair.leftIndex,
      TriplingTwoOddPositivePair.rightIndex, n]
    omega
  have hs' : (4 : ℕ) ^ n ≤ 2 ^ (d + s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by dsimp [n]; omega)
  calc
    1048576 * 25 * 3 ^ p.index s ≤ 1048576 * 25 * 3 ^ (n + E) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hps)
    _ = A * 3 ^ n := by rw [pow_add]; dsimp [A]; ring
    _ < 2 ^ K * 3 ^ n := Nat.mul_lt_mul_of_pos_right hK (by positivity)
    _ ≤ _ := hN'.trans hs'

/-- A single exact congruence about the lower reference suffices after
the two parity budgets have been checked. -/
theorem triplingAgreement_of_twoOddPositivePairNearReference {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D g G u S : ℕ} (p : TriplingTwoOddPositivePair D g G)
    (hg : 2 ≤ g) (hG : g + 2 ≤ G) (hphase : D = d + 2 ∨ D = d + 3)
    (hprec : p.Precision S) (h0 : p.Budget d S) (h1 : p.Budget d (S + 1))
    (hu : u % 2 ^ S = p.lower) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases h : u = p.lower
  · subst u
    obtain ⟨v, hv, _, _, hrun, _⟩ := triplingTwoOddShallow_prefix p.lowerOdd.pos hg hG p.shape
    have hleft := (twoOddPairLabel hp (shortcutFork_halvings d p.lower)).trans (twoOddPairLabel hp p.lowerLanding)
    have hright := (triplingUpperHalving_upperLabel hp p.lowerOdd.pos hg hphase hv).trans
      ((twoOddPairLabel hp hrun).trans ((twoOddPairLabel hp (shortcutFork_halvings (G - (g + 2)) p.upper)).trans
        (twoOddPairLabel hp p.upperLanding)))
    exact hleft.trans hright.symm
  have hl : p.lower < u := lt_of_le_of_ne (hu ▸ Nat.mod_le u (2 ^ S)) (Ne.symm h)
  obtain ⟨s, w, hfactor, hw⟩ := adaptive_exists_odd_part (u - p.lower) (by omega)
  have hdiv : 2 ^ S ∣ 2 ^ s * w := by
    have hform := Nat.mod_add_div u (2 ^ S)
    rw [hu] at hform
    exact ⟨u / 2 ^ S, by omega⟩
  have hs : S ≤ s := by
    by_contra! hshort
    exact (adaptive_not_dvd_of_short hshort hw) hdiv
  exact triplingAgreement_of_twoOddPositivePair hp hW p hg hG hphase
    ⟨hprec.1.trans hs, hprec.2.trans hs⟩ hw (by omega)
    (triplingTwoOddPositivePairBudget_of_parities p hprec hs h0 h1) hbelow

private def twoOddPairG5Example : TriplingTwoOddPositivePair 4 3 5 :=
  TriplingTwoOddPositivePair.ofClocks (by decide) (by decide) 69 40 83 46
    (by decide) (by decide) (by decide) (by decide)

/-- A short upper branch at depth one, with initial depth three and total
depth five. Both positive references are certified at the canonical residue. -/
theorem triplingAgreement_of_twoOddPositiveG5DepthOne {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {u : ℕ} (hu : u % 2 ^ 159 = 41) (hbelow : TriplingAgreementBelowWith W P (2 * u)) :
    P (2 * u) ↔ P (9 * (2 * u) - 1) := by
  exact triplingAgreement_of_twoOddPositivePairNearReference hp hW (d := 1) (S := 159) twoOddPairG5Example
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) hu hbelow

#print axioms triplingTwoOddPositiveReference_spec
#print axioms triplingTwoOddPositiveReference_unique
#print axioms triplingAgreement_of_twoOddPositivePair
#print axioms triplingTwoOddPositivePairSufficientPrecision_spec
#print axioms triplingAgreement_of_twoOddPositivePairNearReference
#print axioms triplingAgreement_of_twoOddPositiveG5DepthOne

end CollatzConjecture
