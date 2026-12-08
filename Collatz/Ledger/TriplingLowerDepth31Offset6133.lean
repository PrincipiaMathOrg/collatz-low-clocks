import Collatz.Ledger.TriplingRationalSignedReturn
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 450

private theorem upperTerminalLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n a b : ℕ} (he : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An actual upper halving tail supplies a comparison after any rational lower replay to one. -/
theorem triplingAgreement_of_protectedUpperTerminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b u X M G clock E drop : ℕ} {A : ℤ}
    (hleft : P b ↔ P u) (hupper : P (9 * b - 1) ↔ P X) (hX : Odd X)
    (hshape : (3 : ℤ) ^ M * (u : ℤ) + A = 2 ^ G * (X : ℤ))
    (hlanding : (shortcutRationalNumeratorStep ((3 : ℤ) ^ M))^[clock] (-A) = 3 ^ M)
    (hcount : shortcutRationalOddCount ((3 : ℤ) ^ M) clock (-A) = M + E)
    (hclock : clock ≤ G) (hdrop : drop + 3 ≤ G)
    (hmod : (2 ^ (G - drop) * X) % 81 = 8)
    (hprice : W ((1 + 2 ^ (G - drop) * X) / 9) < W b)
    (hi : 13 ≤ (G - clock) / 2 + E - 1) (hj : 13 ≤ (G - drop - 3) / 2 - 1)
    (hwindow : triplingPositiveMixedProxy (max ((G - clock) / 2 + E - 1) ((G - drop - 3) / 2 - 1)) X < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let Y := (2 : ℕ) ^ (G - drop) * X
  let c := (1 + Y) / 9
  let n := G - clock
  let p := G - drop - 3
  let i := n / 2 + E - 1
  let j := p / 2 - 1
  change Y % 81 = 8 at hmod
  have hY := Nat.mod_add_div Y 81
  rw [hmod] at hY
  have hc : 9 * c = 1 + Y := by dsimp [c]; omega
  have hcpos : 0 < c := by omega
  have hc9 : c % 9 = 1 := by dsimp [c]; omega
  have hleftShape : (3 : ℤ) ^ M * (u : ℤ) + A = 2 ^ (clock + n) * (X : ℤ) := by
    simpa only [n, Nat.add_sub_of_le hclock] using hshape
  have hleftReplay := shortcutRational_lift_to_integer (z := (1 : ℤ)) hleftShape
    (by simpa using hlanding) hcount
  have hleftNat : shortcutStep^[clock] u = 1 + 2 ^ n * (3 ^ E * X) := by exact_mod_cast hleftReplay
  have hhelperShape : 3 ^ 2 * c = 1 + 2 ^ (3 + p) * X := by
    change 9 * c = _
    rw [hc, show 3 + p = G - drop by dsimp [p]; omega]
  have hhelperReplay := triplingUpperHalving_lift (⟨1, 1, by decide, by decide, by decide, by decide⟩ :
    TriplingUpperHalvingLanding 2 3 0) hhelperShape
  have hi' : n / 2 + E = i + 1 := by dsimp [i, n]; omega
  have hj' : p / 2 + 0 = j + 1 := by dsimp [j, p]; omega
  have hL := hleft.trans ((upperTerminalLabel hp hleftNat).trans (triplingRationalBridgePhase hp hX hi'))
  have hC := (upperTerminalLabel hp hhelperReplay).trans (triplingRationalBridgePhase hp hX hj')
  have hU : P (9 * c - 1) ↔ P X := by
    rw [show 9 * c - 1 = Y by omega]
    exact upperTerminalLabel hp (shortcutFork_halvings (G - drop) X)
  have hphase := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j)
    (e := n % 2) (f := p % 2) hi hj (by omega) (by omega) hX hwindow hbelow
  exact hL.trans (hphase.trans (hC.symm.trans
    ((hbelow c hcpos hc9 hprice).trans (hU.trans hupper.symm))))

def triplingProtectedUpperTerminalIndex (clock E drop G : ℕ) : ℕ :=
  max ((G - clock) / 2 + E - 1) ((G - drop - 3) / 2 - 1)

private theorem protectedUpperTerminalWindowPrice {clock E drop base G X scale : ℕ}
    (hG : base ≤ G) (hX : 0 < X) (hscaleBase : scale ≤ base) (hclock : clock ≤ base)
    (hdrop : drop + 3 ≤ base) (hi : 13 ≤ (base - clock) / 2 + E - 1)
    (h0 : triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex clock E drop base) 1 < 2 ^ (base - scale))
    (h1 : triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex clock E drop (base + 1)) 1 <
      2 ^ (base + 1 - scale)) :
    triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex clock E drop G) X < 2 ^ (G - scale) * X := by
  let B := if G % 2 = base % 2 then base else base + 1
  let k := (G - B) / 2
  let J := triplingProtectedUpperTerminalIndex clock E drop B
  have hB : base ≤ B := by dsimp [B]; split_ifs <;> omega
  have hGeq : G = B + 2 * k := by dsimp only [B, k]; split_ifs <;> omega
  have hJ : 9 ≤ J := by dsimp [J, triplingProtectedUpperTerminalIndex]; omega
  have hidx : triplingProtectedUpperTerminalIndex clock E drop G = J + k := by
    dsimp [J, triplingProtectedUpperTerminalIndex]
    omega
  have hb : triplingPositiveMixedProxy J 1 < 2 ^ (B - scale) := by
    dsimp only [J, B]
    split_ifs <;> assumption
  rw [hidx, triplingPositiveMixedProxy, show J + k - 9 = (J - 9) + k by omega, pow_add]
  let C := (2 : ℕ) ^ 24 * 3 ^ (J - 9)
  have hscale : 0 < (4 : ℕ) ^ k * X := by positivity
  have h172 : 172 ≤ 172 * (4 ^ k * X) := by
    simpa only [mul_one] using Nat.mul_le_mul_left 172 hscale
  have h3 : 3 ^ k * X ≤ (4 : ℕ) ^ k * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = 172 + C * (3 ^ k * X) := by dsimp [C]; ring
    _ ≤ (172 + C) * (4 ^ k * X) := by rw [add_mul]; exact Nat.add_le_add h172 (Nat.mul_le_mul_left _ h3)
    _ < 2 ^ (B - scale) * (4 ^ k * X) :=
      Nat.mul_lt_mul_of_pos_right (by simpa [triplingPositiveMixedProxy, C] using hb) hscale
    _ = _ := by
      rw [show G - scale = (B - scale) + 2 * k by omega, pow_add, pow_mul]
      ring

/-- Two parity-base prices and one size bound extend a protected terminal return to every greater total clock. -/
theorem triplingAgreement_of_protectedUpperTerminalFromBases {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b u X M G clock E drop base scale : ℕ} {A : ℤ}
    (hleft : P b ↔ P u) (hupper : P (9 * b - 1) ↔ P X) (hX : Odd X)
    (hshape : (3 : ℤ) ^ M * (u : ℤ) + A = 2 ^ G * (X : ℤ))
    (hlanding : (shortcutRationalNumeratorStep ((3 : ℤ) ^ M))^[clock] (-A) = 3 ^ M)
    (hcount : shortcutRationalOddCount ((3 : ℤ) ^ M) clock (-A) = M + E)
    (hG : base ≤ G) (hclock : clock ≤ base) (hdrop : drop + 3 ≤ base) (hsc : scale + 20 ≤ drop)
    (hmod : (2 ^ (G - drop) * X) % 81 = 8) (hsize : 2 ^ G * X < 2 ^ scale * b)
    (hi : 13 ≤ (base - clock) / 2 + E - 1) (hj : 13 ≤ (base - drop - 3) / 2 - 1)
    (h0 : triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex clock E drop base) 1 < 2 ^ (base - scale))
    (h1 : triplingPositiveMixedProxy (triplingProtectedUpperTerminalIndex clock E drop (base + 1)) 1 <
      2 ^ (base + 1 - scale))
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  let Y := (2 : ℕ) ^ (G - drop) * X
  let c := (1 + Y) / 9
  have hXpos := hX.pos
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  have hc_le : c ≤ Y := by dsimp [c]; omega
  have hYeq : (2 : ℕ) ^ drop * Y = 2 ^ G * X := by
    dsimp only [Y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hhelperPrice : W c < W b := by
    have hsmall : (2 : ℕ) ^ scale * (1048576 * c) < 2 ^ scale * b := calc
      _ ≤ 2 ^ scale * (1048576 * Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc_le)
      _ = 2 ^ (scale + 20) * Y := by rw [pow_add, mul_assoc]; rfl
      _ ≤ 2 ^ drop * Y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsc)
      _ < _ := hYeq.trans_lt hsize
    exact (hW.2.1 c).trans_lt
      ((Nat.lt_of_mul_lt_mul_left hsmall).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hclockPrice : 2 ^ (G - scale) * X < b := by
    have hscaled : (2 : ℕ) ^ scale * (2 ^ (G - scale) * X) < 2 ^ scale * b := by
      rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    exact Nat.lt_of_mul_lt_mul_left hscaled
  have hprice := (protectedUpperTerminalWindowPrice hG hXpos (by omega) hclock hdrop hi h0 h1).trans hclockPrice
  exact triplingAgreement_of_protectedUpperTerminal hp hW hleft hupper hX hshape hlanding hcount
    (by omega) (by omega) hmod hhelperPrice (by omega) (by omega) hprice hbelow

/-- At depth 31 and lower precision 12, the short upper prefix has an arbitrarily long terminal tail. -/
def TriplingLowerDepth31Offset6133Covered (b : ℕ) : Prop :=
  ∃ k G X : ℕ, b = 2 ^ 31 * (4097 + 8192 * k) ∧ 120 ≤ G ∧ Odd X ∧
    3 ^ 39 * (4097 + 8192 * k) + 6133 = 2 ^ G * X

theorem triplingAgreement_of_lowerDepth31Offset6133Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingLowerDepth31Offset6133Covered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, G, X, rfl, hG, hX, hshape⟩ := hcovered
  let u := 4097 + 8192 * k
  let b := (2 : ℕ) ^ 31 * u
  let v := 8540801677941741649 + 2 ^ 10 * (3 ^ 34 * k)
  let w := 8107089092733762584 + 2 ^ 2 * (3 ^ 39 * k)
  change 3 ^ 39 * u + 6133 = 2 ^ G * X at hshape
  have hXpos := hX.pos
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 3 ^ 34 * u = 1 + 2 ^ 3 * v := by
    dsimp only [u, v]
    rw [Nat.mul_add, show (3 : ℕ) ^ 34 * 4097 = 1 + 2 ^ 3 * 8540801677941741649 by decide]
    norm_num
    ring
  have hvw : shortcutStep^[8] v = w := by
    dsimp only [v, w]
    rw [show (2 : ℕ) ^ 10 = 2 ^ 8 * 2 ^ 2 by decide, mul_assoc, shortcutIterate_add_pow,
      show shortcutStep^[8] 8540801677941741649 = 8107089092733762584 by decide,
      show shortcutSlope 8 8540801677941741649 = 3 ^ 5 by decide]
    norm_num
    ring
  have hw : 2 ^ 11 * w = 3 ^ 39 * u + 6133 := by
    dsimp only [w, u]
    rw [Nat.mul_add (2 ^ 11), show (2 : ℕ) ^ 11 * 8107089092733762584 = 3 ^ 39 * 4097 + 6133 by decide]
    norm_num
    ring
  have htail : w = 2 ^ (G - 11) * X := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ 11)
    rw [hw, hshape, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hU : P (9 * b - 1) ↔ P X :=
    (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 3) (Or.inr rfl) hv).trans
      ((upperTerminalLabel hp hvw).trans (by rw [htail]; exact upperTerminalLabel hp (shortcutFork_halvings (G - 11) X)))
  have hL : P b ↔ P u := upperTerminalLabel hp (shortcutFork_halvings 31 u)
  have hsize : 2 ^ G * X < 2 ^ 31 * b := calc
    _ = 3 ^ 39 * u + 6133 := hshape.symm
    _ ≤ (3 ^ 39 + 6133) * u := by
      rw [add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 6133 hu) _
    _ < 2 ^ 62 * u := Nat.mul_lt_mul_of_pos_right (by decide) hu
    _ = _ := by dsimp only [b]; rw [← mul_assoc, ← pow_add]
  let Y := (2 : ℕ) ^ (G - 89) * X
  have hYeq : (2 : ℕ) ^ 89 * Y = 2 ^ G * X := by
    dsimp only [Y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hmod : Y % 81 = 8 := by
    have heq : Nat.ModEq 81 (2 ^ 89 * Y) (2 ^ 89 * 8) := by
      change (2 ^ 89 * Y) % 81 = (2 ^ 89 * 8) % 81
      have hz : (3 ^ 39 * u) % 81 = 0 := Nat.mod_eq_zero_of_dvd
        ((show 81 ∣ (3 : ℕ) ^ 39 by decide).trans (dvd_mul_right _ _))
      rw [hYeq, ← hshape, Nat.add_mod, hz]
      decide
    have heq := heq.cancel_left_of_coprime (by decide : Nat.Coprime 81 (2 ^ 89))
    exact heq
  have hsigned : (3 : ℤ) ^ 39 * (u : ℤ) + 6133 = 2 ^ G * (X : ℤ) := by exact_mod_cast hshape
  exact triplingAgreement_of_protectedUpperTerminalFromBases hp hW hL hU hX hsigned
    (clock := 86) (E := 2) (drop := 89) (base := 120) (scale := 31)
    (by decide) (by decide) hG (by decide) (by decide) (by decide) hmod hsize
    (by decide) (by decide) (by decide) (by decide) hbelow

#print axioms triplingAgreement_of_protectedUpperTerminal
#print axioms triplingAgreement_of_protectedUpperTerminalFromBases
#print axioms triplingAgreement_of_lowerDepth31Offset6133Covered

end CollatzConjecture
