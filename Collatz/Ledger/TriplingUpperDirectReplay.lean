import Collatz.Ledger.TriplingUpperHalvingDepthZero
import Collatz.Ledger.TriplingUpperHalvingProfiles
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private theorem upperDirectLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (h : shortcutStep^[j] a = b) : P a ↔ P b := by
  subst b
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The largest positive phase index for the direct replay and its shortened
same-cofactor comparison. -/
def triplingUpperDirectIndex (t E L g : ℕ) : ℕ :=
  max ((g - t) / 2 - 2 + E) ((g - L - 3) / 2 - 2)

private abbrev UpperDirectPhaseSlope (d D t E L g : ℕ) : Prop :=
  1048576 * 3 ^ D * (1 + 12 * 3 ^ triplingUpperDirectIndex t E L g) ≤ 2 ^ (d + g)

private theorem upperDirectNumericalPrice
    {d D u g v cost : ℕ} (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hcost : 3 ^ D * cost ≤ 2 ^ (d + g) * v) : cost < 2 ^ d * u := by
  have hb : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := calc
    _ = 2 ^ d * (3 ^ D * u) := by ring
    _ = _ := by rw [hshape, pow_add]; ring
  have hlt : 3 ^ D * cost < 3 ^ D * (2 ^ d * u) := by
    rw [hb]
    have hh : 0 < (2 : ℕ) ^ d := by positivity
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem upperDirectPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g v cost : ℕ} (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hcost : 3 ^ D * cost ≤ 2 ^ (d + g) * v) : cost < W (2 ^ d * u) :=
  (upperDirectNumericalPrice hshape hcost).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))

/-- A bridge between the two lower replay states pays for the direct comparison. -/
private theorem upperDirectReplayWithEndpointLink {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g L v : ℕ} {t E : ℕ} (p : TriplingUpperHalvingLanding D t E)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hclock : t ≤ g) (hshort : L + 3 ≤ g)
    (hres : (2 ^ (g - L) * v) % 81 = 8)
    (hsmall : 2097152 * 3 ^ D ≤ 2 ^ (d + L))
    (hlink : P (1 + 2 ^ (g - t) * (3 ^ E * v)) ↔ P (1 + 2 ^ (g - L - 3) * v))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let Y := 2 ^ (g - L) * v
  let c := (1 + Y) / 9
  have hvpos := hv.pos
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hmod := Nat.mod_add_div Y 81
  change Y % 81 = 8 at hres
  rw [hres] at hmod
  have hc : 9 * c = 1 + Y := by dsimp [c]; omega
  have hcpos : 0 < c := by omega
  have hc9 : c % 9 = 1 := by omega
  have hNum : 3 ^ D * (1048576 * c) ≤ 2 ^ (d + g) * v := calc
    _ ≤ (2097152 * 3 ^ D) * Y := by
      rw [show (2097152 * 3 ^ D : ℕ) * Y = 3 ^ D * (1048576 * (2 * Y)) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 2 ^ (d + L) * Y := Nat.mul_le_mul_right _ hsmall
    _ = _ := by
      dsimp only [Y]
      rw [← mul_assoc, ← pow_add, show d + L + (g - L) = d + g by omega]
  have hprice : W c < W (2 ^ d * u) := (hW.2.1 _).trans_lt (upperDirectPrice hW hshape hNum)
  have hUpos : 0 < u := by
    by_contra! h
    have hzero : u = 0 := by omega
    rw [hzero, mul_zero] at hshape
    omega
  have hU := triplingUpperHalving_upperLabel hp hUpos (by omega) hphase hshape
  have hcU : P (9 * c - 1) ↔ P v := by
    rw [hc, show 1 + Y - 1 = Y by omega]
    exact upperDirectLabel hp (shortcutFork_halvings (g - L) v)
  have hTl : shortcutStep^[t] u = 1 + 2 ^ (g - t) * (3 ^ E * v) :=
    triplingUpperHalving_lift p (by rwa [show t + (g - t) = g by omega])
  have hland : TriplingUpperHalvingLanding 2 3 0 := ⟨1, 1, by decide, by decide, by decide, by decide⟩
  have hTr : shortcutStep^[3] c = 1 + 2 ^ (g - L - 3) * v := by
    simpa only [pow_zero, one_mul] using
      (triplingUpperHalving_lift hland (H := g - L - 3) (by
        rw [show 3 + (g - L - 3) = g - L by omega]
        exact hc))
  have hL := (upperDirectLabel hp (shortcutFork_halvings d u)).trans (upperDirectLabel hp hTl)
  have hR := upperDirectLabel hp hTr
  exact hL.trans (hlink.trans (hR.symm.trans
    ((hbelow c hcpos hc9 hprice).trans (hcU.trans hU.symm))))

/-- The tighter highest-phase budget pays for the direct same-cofactor comparison. -/
theorem triplingAgreement_of_upperDirectReplayWithTightPrice {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g L v : ℕ} {t E : ℕ} (p : TriplingUpperHalvingLanding D t E)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hclock : t + 6 ≤ g) (hshort : L + 9 ≤ g)
    (hres : (2 ^ (g - L) * v) % 81 = 8)
    (hsmall : 2097152 * 3 ^ D ≤ 2 ^ (d + L))
    (hphasePrice : 1048576 * 3 ^ D * (1 + 12 * 3 ^ triplingUpperDirectIndex t E L g) ≤ 2 ^ (d + g))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply upperDirectReplayWithEndpointLink hp hW p hphase hshape hv (by omega) (by omega) hres hsmall ?_ hbelow
  let J := triplingUpperDirectIndex t E L g
  have hlinear : 1 + 12 * (3 ^ J * v) ≤ (1 + 12 * 3 ^ J) * v := by
    rw [Nat.add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_right hv.pos _
  have hphaseNum : 3 ^ D * (1048576 * (1 + 12 * (3 ^ J * v))) ≤ 2 ^ (d + g) * v := calc
    _ ≤ 3 ^ D * (1048576 * ((1 + 12 * 3 ^ J) * v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlinear)
    _ = (1048576 * 3 ^ D * (1 + 12 * 3 ^ J)) * v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hphasePrice
  have hlarge := upperDirectPrice hW hshape hphaseNum
  let H := g - t
  let R := g - L - 3
  let k := H / 2 - 2
  let j := R / 2 - 2
  let e := H % 2
  let f := R % 2
  have hk : 0 < k := by dsimp [k, H]; omega
  have hj : 0 < j := by dsimp [j, R]; omega
  have he : e ≤ 1 := by dsimp [e]; omega
  have hf : f ≤ 1 := by dsimp [f]; omega
  have hsL : 2 ^ H = 4 ^ (k + 2) * 2 ^ e := by
    rw [show H = 2 * (k + 2) + e by dsimp [k, e, H]; omega, pow_add, pow_mul]
    rfl
  have hsR : 2 ^ R = 4 ^ (j + 2) * 2 ^ f := by
    rw [show R = 2 * (j + 2) + f by dsimp [j, f, R]; omega, pow_add, pow_mul]
    rfl
  change P (1 + 2 ^ H * (3 ^ E * v)) ↔ P (1 + 2 ^ R * v)
  rw [hsL, hsR, mul_assoc, mul_assoc]
  simpa only [pow_zero, one_mul] using (triplingMixedPositiveEndpointsWithTightBudget hp hW
    (j := j) (k := k) (E := E) (E' := 0) hj hk he hf hv hlarge hbelow)

/-- The previous sufficient price implies the exact highest-phase budget. -/
theorem triplingAgreement_of_upperDirectReplayWithPrice {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g L v : ℕ} {t E : ℕ} (p : TriplingUpperHalvingLanding D t E)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hclock : t + 6 ≤ g) (hshort : L + 9 ≤ g)
    (hres : (2 ^ (g - L) * v) % 81 = 8)
    (hsmall : 2097152 * 3 ^ D ≤ 2 ^ (d + L))
    (hphasePrice : 1048576 * 25 * 3 ^ (D + triplingUpperDirectIndex t E L g) ≤ 2 ^ (d + g))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply triplingAgreement_of_upperDirectReplayWithTightPrice hp hW p hphase hshape hv hclock hshort
    hres hsmall ?_ hbelow
  let J := triplingUpperDirectIndex t E L g
  have hpos : 0 < (3 : ℕ) ^ J := by positivity
  have hle : 1 + 12 * 3 ^ J ≤ 25 * 3 ^ J := by omega
  calc
    _ ≤ (1048576 * 3 ^ D) * (25 * 3 ^ J) := Nat.mul_le_mul_left _ hle
    _ = 1048576 * 25 * 3 ^ (D + J) := by rw [pow_add]; ring
    _ ≤ _ := hphasePrice

private abbrev upperDirectLeftIndex (t E g : ℕ) := (g - t) / 2 + E - 1

private abbrev upperDirectRightIndex (L g : ℕ) := (g - L - 3) / 2 - 1

private abbrev UpperDirectProtectedSlope (d D t E L g : ℕ) : Prop :=
  3 ^ D * triplingPositiveMixedProxy (max (upperDirectLeftIndex t E g) (upperDirectRightIndex L g)) 1
    ≤ 2 ^ (d + g)

/-- When both replay phases reach the protected window, pay only its numerical proxy price. -/
theorem triplingAgreement_of_upperDirectReplayWithProtectedPrice {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {d D u g L v : ℕ} {t E : ℕ} (p : TriplingUpperHalvingLanding D t E)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hclock : t ≤ g) (hshort : L + 3 ≤ g)
    (hres : (2 ^ (g - L) * v) % 81 = 8) (hsmall : 2097152 * 3 ^ D ≤ 2 ^ (d + L))
    (hi : 13 ≤ upperDirectLeftIndex t E g) (hj : 13 ≤ upperDirectRightIndex L g)
    (hprice : UpperDirectProtectedSlope d D t E L g)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply upperDirectReplayWithEndpointLink hp hW p hphase hshape hv hclock hshort hres hsmall ?_ hbelow
  let i := upperDirectLeftIndex t E g
  let j := upperDirectRightIndex L g
  have hi' : (g - t) / 2 + E = i + 1 := by
    dsimp only [i, upperDirectLeftIndex] at hi ⊢
    omega
  have hj' : (g - L - 3) / 2 + 0 = j + 1 := by
    dsimp only [j, upperDirectRightIndex] at hj ⊢
    omega
  have hl := triplingRationalBridgePhase hp (n := g - t) (E := E) (i := i) hv hi'
  have hr := triplingRationalBridgePhase hp (n := g - L - 3) (E := 0) (i := j) hv hj'
  simp only [pow_zero, one_mul] at hr
  have hlin : triplingPositiveMixedProxy (max i j) v ≤ triplingPositiveMixedProxy (max i j) 1 * v := by
    simp only [triplingPositiveMixedProxy, Nat.add_mul, mul_one, mul_assoc]
    have hv1 : 1 ≤ v := hv.pos
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 172 hv1) _
  have hcost : triplingPositiveMixedProxy (max i j) v < 2 ^ d * u := upperDirectNumericalPrice hshape
    ((Nat.mul_le_mul_left _ hlin).trans (by simpa only [mul_assoc] using Nat.mul_le_mul_right v hprice))
  exact hl.trans ((triplingPositive_protectedPhaseWindow hp hW hi hj (by omega) (by omega) hv hcost hbelow).trans hr.symm)

/-- A full-cap shortening in the required residue modulo the order of two
modulo eighty-one. -/
def triplingUpperDirectDrop (d D : ℕ) : ℕ :=
  if D = 2 then 54 else if D = 3 then if d = 0 then 60 else 42 else 78

/-- Exact starting precision for the two parity prices. -/
def triplingUpperDirectThreshold (d D : ℕ) : ℕ :=
  match d, D with
  | 0, 2 => 85
  | 0, 3 => 91
  | 1, 3 => 73
  | 1, 4 => 90
  | 2, 5 => 92
  | 3, 5 => 88
  | 3, 6 => 88
  | _, 41 => 95
  | _, 42 => 95
  | _, _ => 87

private theorem upperDirectResidue {d D u g v : ℕ}
    (hphase : D = d + 2 ∨ D = d + 3) (h9 : (2 ^ d * u) % 9 = 1)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hg : triplingUpperDirectDrop d D ≤ g) :
    (2 ^ (g - triplingUpperDirectDrop d D) * v) % 81 = 8 := by
  let L := triplingUpperDirectDrop d D
  let Y := 2 ^ (g - L) * v
  have heq : 2 ^ L * Y = 2 ^ g * v := by
    rw [show 2 ^ L * Y = 2 ^ (L + (g - L)) * v by dsimp [Y]; rw [pow_add, mul_assoc],
      Nat.add_sub_of_le hg]
  have hm : (2 ^ g * v) % 81 = (2 ^ L * 8) % 81 := by
    have h (r : ℕ) (hr : r < 81)
        (hu : (3 ^ D * u) % 81 = (r + 1) % 81) : (2 ^ g * v) % 81 = r := by
      rw [hshape, Nat.add_mod] at hu
      have hlt := Nat.mod_lt (2 ^ g * v) (by decide : 0 < 81)
      omega
    rcases (show (d = 0 ∧ D = 2) ∨ (d = 0 ∧ D = 3) ∨ (d = 1 ∧ D = 3) ∨ 4 ≤ D by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hD
    · rw [show (2 : ℕ) ^ L * 8 % 81 = 8 by dsimp only [L]; decide]
      have hm : u % 9 = 1 := by simpa using h9
      exact h 8 (by decide) (by rw [show (3 : ℕ) ^ 2 = 9 by decide]; omega)
    · rw [show (2 : ℕ) ^ L * 8 % 81 = 26 by dsimp only [L]; decide]
      have hm : u % 9 = 1 := by simpa using h9
      exact h 26 (by decide) (by rw [show (3 : ℕ) ^ 3 = 27 by decide]; omega)
    · rw [show (2 : ℕ) ^ L * 8 % 81 = 53 by dsimp only [L]; decide]
      have hm : (2 * u) % 9 = 1 := h9
      exact h 53 (by decide) (by rw [show (3 : ℕ) ^ 3 = 27 by decide]; omega)
    · have hL : L = 78 := by
        simp [L, triplingUpperDirectDrop, show D ≠ 2 by omega, show D ≠ 3 by omega]
      rw [hL, show (2 : ℕ) ^ 78 * 8 % 81 = 80 by decide]
      have hz : (81 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
      exact h 80 (by decide) (Nat.mod_eq_zero_of_dvd hz)
  have hm' : Nat.ModEq 81 (2 ^ L * Y) (2 ^ L * 8) := by
    change (2 ^ L * Y) % 81 = (2 ^ L * 8) % 81
    rwa [heq]
  have hc : Nat.Coprime 81 (2 ^ L) := (by decide : Nat.Coprime 81 2).pow_right _
  exact hm'.cancel_left_of_coprime hc

private theorem upperDirectStep {d D t E L g : ℕ} (ht : t + 6 ≤ g) (hL : L + 9 ≤ g)
    (h : UpperDirectPhaseSlope d D t E L g) : UpperDirectPhaseSlope d D t E L (g + 2) := by
  have hj : triplingUpperDirectIndex t E L (g + 2) = triplingUpperDirectIndex t E L g + 1 := by
    unfold triplingUpperDirectIndex
    omega
  change 1048576 * 3 ^ D * (1 + 12 * 3 ^ triplingUpperDirectIndex t E L (g + 2)) ≤ 2 ^ (d + (g + 2))
  rw [hj, pow_succ 3, ← Nat.add_assoc d, pow_add 2 (d + g)]
  let Q := (3 : ℕ) ^ triplingUpperDirectIndex t E L g
  have hle : 1 + 12 * (Q * 3) ≤ (1 + 12 * Q) * 3 := by omega
  calc
    _ ≤ (1048576 * 3 ^ D) * ((1 + 12 * Q) * 3) := Nat.mul_le_mul_left _ hle
    _ = (1048576 * 3 ^ D * (1 + 12 * Q)) * 3 := by ring
    _ ≤ 2 ^ (d + g) * 3 := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide : 3 ≤ 2 ^ 2)

private theorem upperDirectBudgetOfParities {B : ℕ → Prop} {G g : ℕ}
    (hstep : ∀ r, G ≤ r → B r → B (r + 2))
    (hg : G ≤ g) (h0 : B G) (h1 : B (G + 1)) : B g := by
  have hiter (r : ℕ) (hr : G ≤ r) (h : B r) (n : ℕ) : B (r + 2 * n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hn := hstep (r + 2 * n) (by omega) ih
      rwa [show r + 2 * n + 2 = r + 2 * (n + 1) by omega] at hn
  let n := (g - G) / 2
  have hs : g = G + 2 * n ∨ g = G + 1 + 2 * n := by dsimp [n]; omega
  rcases hs with h | h
  · rw [h]; exact hiter _ le_rfl h0 n
  · rw [h]; exact hiter _ (by omega) h1 n

private theorem upperDirectProtectedStep {d D t E L g : ℕ}
    (ht : t + 6 ≤ g) (hL : L + 9 ≤ g) (hi : 13 ≤ upperDirectLeftIndex t E g)
    (h : UpperDirectProtectedSlope d D t E L g) : UpperDirectProtectedSlope d D t E L (g + 2) := by
  let I := max (upperDirectLeftIndex t E g) (upperDirectRightIndex L g)
  have hI : 13 ≤ I := hi.trans (le_max_left _ _)
  have hgI : max (upperDirectLeftIndex t E (g + 2)) (upperDirectRightIndex L (g + 2)) = I + 1 := by
    dsimp [I, upperDirectLeftIndex, upperDirectRightIndex]
    omega
  change 3 ^ D * triplingPositiveMixedProxy _ 1 ≤ 2 ^ (d + (g + 2))
  rw [hgI, ← Nat.add_assoc d, pow_add 2 (d + g)]
  have hproxy : triplingPositiveMixedProxy (I + 1) 1 ≤ 3 * triplingPositiveMixedProxy I 1 := by
    simp only [triplingPositiveMixedProxy, mul_one, show I + 1 - 9 = I - 9 + 1 by omega, pow_succ]
    omega
  exact ((Nat.mul_le_mul_left (3 ^ D) hproxy).trans (by
    rw [show 3 ^ D * (3 * triplingPositiveMixedProxy I 1) = (3 ^ D * triplingPositiveMixedProxy I 1) * 3 by ring]
    exact Nat.mul_le_mul_right _ h)).trans (Nat.mul_le_mul_left _ (by decide : 3 ≤ 2 ^ 2))

private abbrev UpperDirectRow (d D : ℕ) : Prop :=
  let t := triplingUpperHalvingClock D
  let E := triplingUpperHalvingExcess D
  let L := triplingUpperDirectDrop d D
  let G := triplingUpperDirectThreshold d D
  2 ≤ G ∧ t + 6 ≤ G ∧ L + 9 ≤ G ∧ 2097152 * 3 ^ D ≤ 2 ^ (d + L) ∧
    (if D ≤ 3 then
      13 ≤ upperDirectLeftIndex t E G ∧ 13 ≤ upperDirectRightIndex L G ∧
      UpperDirectProtectedSlope d D t E L G ∧ UpperDirectProtectedSlope d D t E L (G + 1)
    else UpperDirectPhaseSlope d D t E L G ∧ UpperDirectPhaseSlope d D t E L (G + 1))

private theorem upperDirectRows_valid : ∀ d : Fin 40, ∀ phase : Bool, UpperDirectRow d (d + 2 + phase.toNat) := by
  decide

/-- The direct cofactor return covers the full high-\(g\) strip of every
shallow phase using its exact parity budget. -/
def TriplingUpperDirectReplayCovered (b : ℕ) : Prop :=
  ∃ d D u g v : ℕ, d ≤ 39 ∧ b = 2 ^ d * u ∧ (D = d + 2 ∨ D = d + 3) ∧
    Odd v ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧ triplingUpperDirectThreshold d D ≤ g

theorem triplingAgreement_of_upperDirectReplayCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingUpperDirectReplayCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, v, hd, rfl, hphase, hv, hshape, hg⟩ := h
  let i : Fin 40 := ⟨d, by omega⟩
  have hrow : UpperDirectRow d D := by
    rcases hphase with rfl | rfl
    · exact upperDirectRows_valid i false
    · exact upperDirectRows_valid i true
  obtain ⟨_, ht, hl, hcap, hbudget⟩ := hrow
  obtain ⟨p⟩ := triplingUpperHalving_landing (D := D) (by omega) (by omega)
  have hres := upperDirectResidue hphase hb9 hshape (show triplingUpperDirectDrop d D ≤ g by omega)
  by_cases hD : D ≤ 3
  · rw [if_pos hD] at hbudget
    obtain ⟨hi, hj, h0, h1⟩ := hbudget
    have hleft (r : ℕ) (hr : triplingUpperDirectThreshold d D ≤ r) :
        13 ≤ upperDirectLeftIndex (triplingUpperHalvingClock D) (triplingUpperHalvingExcess D) r := by
      dsimp only [upperDirectLeftIndex] at hi ⊢
      omega
    have hright : 13 ≤ upperDirectRightIndex (triplingUpperDirectDrop d D) g := by
      dsimp only [upperDirectRightIndex] at hj ⊢
      omega
    have hstep := fun r hr => upperDirectProtectedStep (d := d) (D := D) (g := r)
      (ht.trans hr) (hl.trans hr) (hleft r hr)
    exact triplingAgreement_of_upperDirectReplayWithProtectedPrice hp hW p hphase hshape hv
      (by omega) (by omega) hres hcap (hleft g hg) hright (upperDirectBudgetOfParities hstep hg h0 h1) hbelow
  · rw [if_neg hD] at hbudget
    obtain ⟨h0, h1⟩ := hbudget
    have hstep := fun r hr => upperDirectStep (d := d) (D := D) (E := triplingUpperHalvingExcess D)
      (g := r) (ht.trans hr) (hl.trans hr)
    have hprice := upperDirectBudgetOfParities
      (B := UpperDirectPhaseSlope d D (triplingUpperHalvingClock D) (triplingUpperHalvingExcess D)
        (triplingUpperDirectDrop d D)) hstep hg h0 h1
    exact triplingAgreement_of_upperDirectReplayWithTightPrice hp hW p hphase hshape hv (ht.trans hg) (hl.trans hg)
      hres hcap hprice hbelow

#print axioms triplingAgreement_of_upperDirectReplayWithPrice
#print axioms triplingAgreement_of_upperDirectReplayWithTightPrice
#print axioms triplingAgreement_of_upperDirectReplayWithProtectedPrice
#print axioms triplingAgreement_of_upperDirectReplayCovered

end CollatzConjecture
