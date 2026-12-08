import Collatz.Ledger.TriplingUpperPrefixZero
import Collatz.Ledger.TriplingMixedPhasePath
import Collatz.Ledger.TriplingShortUpperAdjacentGeneral

namespace CollatzConjecture

open Function

private theorem rationalBridgeLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t u v : ℕ} (h : shortcutStep^[t] u = v) : P u ↔ P v := by
  subst v
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem rationalBridgeWeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    (b : ℕ) : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem rationalBridgeAvoid {u m k r : ℕ} (hm : k ∣ m) (hr : u % k ≠ r % k) :
    u % m ≠ r := by
  intro h
  have hh := congrArg (fun n : ℕ => n % k) h
  rw [Nat.mod_mod_of_dvd _ hm] at hh
  exact hr hh

private theorem rationalBridgeWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 3) (h1 : c % 81 ≠ 1) (h17 : c % 81 ≠ 64) : W c = c := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 3) : c % m ≠ r :=
    rationalBridgeAvoid hm (by rw [h16]; exact hr.symm)
  have h4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (show 4 ∣ 16 by decide), h16]
    decide
  have hc : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide),
      show c % 16 ≠ 1 by omega,
      rationalBridgeAvoid (m := 4782969) (r := 1) (show 81 ∣ 4782969 by decide) h1,
      rationalBridgeAvoid (m := 4782969) (r := 4782952) (show 81 ∣ 4782969 by decide) h17,
      avoid 1099511627776 1099511627759 (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hc (Or.inl h4) (avoid 262144 194543 (by decide) (by decide)))
    (rationalBridgeWeightLower hW c)

private theorem rationalBridgeReplay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k x : ℕ) : P (1 + 4 ^ k * x) ↔ P (1 + 3 ^ k * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hs : shortcutStep^[2] (1 + 4 * (4 ^ k * x)) = 1 + 3 * (4 ^ k * x) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, shortcutIterate_add_pow,
        show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    rw [show 4 ^ (k + 1) * x = 4 * (4 ^ k * x) by rw [pow_succ]; ring,
      show 3 ^ (k + 1) * x = 3 ^ k * (3 * x) by rw [pow_succ]; ring]
    rw [show 3 * (4 ^ k * x) = 4 ^ k * (3 * x) by ring] at hs
    exact (rationalBridgeLabel hp hs).trans (ih (3 * x))

/-- Positive replay converts binary precision and ternary excess to a mixed phase label. -/
theorem triplingRationalBridgePhase {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {X n E i : ℕ} (hX : Odd X) (hi : n / 2 + E = i + 1) :
    P (1 + 2 ^ n * (3 ^ E * X)) ↔ P (triplingMixedPhaseLabel X i (n % 2)) := by
  let k := n / 2
  let e := n % 2
  change k + E = i + 1 at hi
  change P (1 + 2 ^ n * (3 ^ E * X)) ↔ P (triplingMixedPhaseLabel X i e)
  have hpow : (2 : ℕ) ^ n = 4 ^ k * 2 ^ e := by
    have h := Nat.mod_add_div n 2
    have heq : n = 2 * k + e := by dsimp [k, e]; omega
    rw [heq, pow_add, pow_mul]
    rfl
  rw [hpow, mul_assoc]
  have h := rationalBridgeReplay hp k (2 ^ e * (3 ^ E * X))
  have hscale : 3 ^ k * (2 ^ e * (3 ^ E * X)) = 2 ^ e * (3 ^ (i + 1) * X) := by
    rw [← hi, pow_add]
    ring
  rw [hscale] at h
  have he : e = 0 ∨ e = 1 := by dsimp [e]; omega
  rcases he with hz | ho
  · rw [hz] at h ⊢
    simp only [pow_zero, one_mul] at h ⊢
    simp only [triplingMixedPhaseLabel, ite_true]
    have hodd : Odd (3 ^ i * X) := ((by decide : Odd 3).pow).mul hX
    have hparent : shortcutStep (1 + 3 ^ (i + 1) * X) = shortcutStep (3 ^ i * X) := by
      rw [pow_succ, show 3 ^ i * 3 * X = 3 * (3 ^ i * X) by ring, add_comm 1]
      simp [shortcutStep, Nat.not_even_iff_odd.mpr hodd, Nat.even_iff,
        show (3 * (3 ^ i * X) + 1) % 2 = 0 by have := Nat.odd_iff.mp hodd; omega]
    have hh := hp (1 + 3 ^ (i + 1) * X)
    rw [hparent] at hh
    exact h.trans (hh.trans (hp (3 ^ i * X)).symm)
  · have hstep : shortcutStep^[1] (1 + 2 ^ 1 * (3 ^ (i + 1) * X)) = 2 + 3 ^ (i + 2) * X := by
      rw [shortcutIterate_add_pow, show shortcutStep^[1] 1 = 2 by decide,
        show shortcutSlope 1 1 = 3 by decide, show i + 2 = (i + 1) + 1 by omega, pow_succ]
      ring
    rw [ho] at h ⊢
    simpa [triplingMixedPhaseLabel] using h.trans (rationalBridgeLabel hp hstep)

private theorem rationalBridgeProxy_mono {X i j : ℕ} (hij : i ≤ j) :
    triplingPositiveMixedProxy i X ≤ triplingPositiveMixedProxy j X :=
  Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ 24) (Nat.mul_le_mul_right X
    (Nat.pow_le_pow_right (by decide) (show i - 9 ≤ j - 9 by omega)))) 172

/-- A protected integer anchor links a mixed phase directly to the next pure
phase, below the range of the protected pure-to-pure window as well. -/
theorem triplingPositive_nextFromMixedOfPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b i X : ℕ} (hi : 8 ≤ i) (hX : Odd X) (hprice : 19 + 2 ^ 14 * (3 ^ (i - 4) * X) < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel X i 1) ↔ P (3 ^ (i + 1) * X) := by
  let m := i - 4
  let a := 19 + 2 ^ 14 * (3 ^ m * X)
  have hmod16 : a % 16 = 3 := by dsimp [a]; omega
  have hdiv : 81 ∣ 3 ^ m * X := (show (81 : ℕ) ∣ 3 ^ m from
    Nat.pow_dvd_pow 3 (show 4 ≤ m by dsimp [m]; omega)).trans (dvd_mul_right _ _)
  have hmod81 : a % 81 = 19 := by
    obtain ⟨z, hz⟩ := hdiv
    dsimp [a]
    rw [hz]
    omega
  have hmod9 : a % 9 = 1 := by rw [← Nat.mod_mod_of_dvd a (show 9 ∣ 81 by decide), hmod81]
  have hW_a := rationalBridgeWeight hW hmod16 (by omega) (by omega)
  have hcost : W a < W b := hW_a.le.trans_lt (hprice.trans_le (rationalBridgeWeightLower hW _))
  have h := triplingPositive_mixedAnchorBridge hp (A := 19) (H := 14) (m := m)
    (l := 14) (r := 9) (ol := 6) (or := 1) (kl := 0) (kr := 2)
    (el := 0) (er := 1) (il := i + 1) (ir := i) (by decide) hX (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by dsimp [m]; omega) (by dsimp [m]; omega) hmod9 hcost hbelow
  simpa [triplingMixedPhaseLabel] using h.symm

/-- A protected integer anchor and the positive proxy give an adjacent phase edge from index 13. -/
theorem triplingPositive_oneIndexOfProtectedProxy {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b i X : ℕ} (hi : 13 ≤ i) (hX : Odd X) (hprice : triplingPositiveMixedProxy i X < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * X) ↔ P (3 ^ (i + 1) * X) := by
  have hscale : (2 : ℕ) ^ 14 * (3 ^ (i - 4) * X) = (2 ^ 14 * 3 ^ 5) * (3 ^ (i - 9) * X) := by
    rw [show i - 4 = 5 + (i - 9) by omega, pow_add (3 : ℕ) 5]
    ring
  have hnum : 19 + 2 ^ 14 * (3 ^ (i - 4) * X) ≤ triplingPositiveMixedProxy i X := by
    unfold triplingPositiveMixedProxy
    rw [hscale]
    exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  exact (triplingPositive_mixedEndpoint_ofProxy hp hW hi hX hprice hbelow).trans
    (triplingPositive_nextFromMixedOfPrice hp hW (by omega) hX (hnum.trans_lt hprice) hbelow)

/-- The highest proxy price controls an entire window of pure and mixed phases above index 12. -/
theorem triplingPositive_protectedPhaseWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i j e f X : ℕ} (hi : 13 ≤ i) (hj : 13 ≤ j) (he : e ≤ 1) (hf : f ≤ 1) (hX : Odd X)
    (hprice : triplingPositiveMixedProxy (max i j) X < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel X i e) ↔ P (triplingMixedPhaseLabel X j f) := by
  have hcost (k : ℕ) (hk : k ≤ max i j) : triplingPositiveMixedProxy k X < b :=
    (rationalBridgeProxy_mono hk).trans_lt hprice
  have hdir (a z : ℕ) (ha : 13 ≤ a) (hz : z ≤ max i j) (haz : a ≤ z) :
      P (3 ^ a * X) ↔ P (3 ^ z * X) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le haz
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (ih (by omega) (by omega)).trans (triplingPositive_oneIndexOfProtectedProxy hp hW
        (by omega) hX (hcost (a + n) (by omega)) hbelow)
  have hpure : P (3 ^ i * X) ↔ P (3 ^ j * X) := by
    rcases le_total i j with hij | hji
    · exact hdir i j hi (le_max_right _ _) hij
    · exact (hdir j i hj (le_max_left _ _) hji).symm
  have hreplay (k p : ℕ) (hk : 13 ≤ k) (hk' : k ≤ max i j) (hp' : p ≤ 1) :
      P (triplingMixedPhaseLabel X k p) ↔ P (3 ^ k * X) := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · rfl
    · exact (triplingPositive_mixedEndpoint_ofProxy hp hW hk hX (hcost k hk') hbelow).symm
  exact (hreplay i e hi (le_max_left _ _) he).trans (hpure.trans (hreplay j f hj (le_max_right _ _) hf).symm)

private def rationalBridge503 : TriplingShiftedZeroLanding 5 503 :=
  ⟨8, 19, 20, by decide, by decide, by decide, by decide⟩

private def rationalBridge530 : TriplingShiftedPositiveLanding 3 530 :=
  ⟨11, 0, 1194, 16, by decide, by decide, by decide, by decide⟩

/-- The comparison around the signed lower reference `-503/243`. -/
def triplingRationalPhaseZeroBase (H X : ℕ) : ℕ := (2 ^ H * X - 503) / 243

private theorem rationalBridge_anchorShape {H X : ℕ} (hmod : (2 ^ H * X) % 2187 = 746) :
    243 * triplingRationalPhaseZeroBase H X + 503 = 2 ^ H * X ∧
      0 < triplingRationalPhaseZeroBase H X ∧ triplingRationalPhaseZeroBase H X % 9 = 1 := by
  have h := Nat.mod_add_div (2 ^ H * X) 2187
  rw [hmod] at h
  unfold triplingRationalPhaseZeroBase
  omega

/-- A rational zero landing on the lower arm reaches phase zero without an integer-anchor edge. -/
theorem triplingPositive_rationalZeroAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b H X : ℕ} (hH : 11 ≤ H) (hX : 0 < X)
    (hmod : (2 ^ H * X) % 2187 = 746) (hprice : W (triplingRationalPhaseZeroBase H X) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P X ↔ P (1 + 2 ^ (H - 11) * X) := by
  let c := triplingRationalPhaseZeroBase H X
  obtain ⟨hcEq, hc, hc9⟩ := rationalBridge_anchorShape hmod
  change 243 * c + 503 = 2 ^ H * X at hcEq
  change 0 < c at hc
  change c % 9 = 1 at hc9
  have hQl : (3 : ℤ) ^ 5 * c + 503 = 2 ^ (rationalBridge503.clock + (H - 8)) * X := by
    have hs : rationalBridge503.clock + (H - 8) = H := by change 8 + (H - 8) = H; omega
    rw [hs]
    have hEq : (3 : ℕ) ^ 5 * c + 503 = 2 ^ H * X := hcEq
    exact_mod_cast hEq
  have hQr : (3 : ℤ) ^ 3 * ((9 * c - 1 : ℕ) : ℤ) + 530 =
      2 ^ (rationalBridge530.clock + (H - 11)) * X := by
    have hs : rationalBridge530.clock + (H - 11) = H := by change 11 + (H - 11) = H; omega
    rw [hs]
    have hEq : (3 : ℕ) ^ 3 * (9 * c - 1) + 530 = 2 ^ H * X := by omega
    exact_mod_cast hEq
  have hl := rationalBridgeLabel hp (triplingShiftedZero_lift rationalBridge503 hX hQl)
  have hR := rationalBridgeLabel hp (triplingShiftedPositive_lift rationalBridge530 hQr)
  change P (9 * c - 1) ↔ P (1 + 2 ^ (H - 11) * (3 ^ 0 * X)) at hR
  simp only [pow_zero, one_mul] at hR
  have hLeft : P c ↔ P X := hl.trans (rationalBridgeLabel hp (shortcutFork_halvings (H - 8) X))
  exact hLeft.symm.trans ((hbelow c hc hc9 hprice).trans hR)

/-- A chosen dyadic shift attaches phase zero to any affordable pure positive phase. -/
theorem triplingPositive_rationalPhaseAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b i X : ℕ} (hX : Odd X)
    (hmod : (2 ^ (13 + 2 * i) * X) % 2187 = 746)
    (hprice : W (triplingRationalPhaseZeroBase (13 + 2 * i) X) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P X ↔ P (3 ^ i * X) := by
  have ha := triplingPositive_rationalZeroAttachment hp (by omega) hX.pos hmod hprice hbelow
  rw [show 13 + 2 * i - 11 = 2 * (i + 1) by omega] at ha
  have h := triplingRationalBridgePhase hp (n := 2 * (i + 1)) (E := 0) (i := i) hX (by omega)
  rw [show (2 * (i + 1)) % 2 = 0 by omega] at h
  exact ha.trans (by simpa [triplingMixedPhaseLabel] using h)

private theorem rationalBridge_mod {D u G X : ℕ} (hD : 7 ≤ D) (hG : 18 ≤ G)
    (hZ : 3 ^ (D + 2) * u + 71 = 2 ^ G * X) : (2 ^ (G - 18) * X) % 2187 = 746 := by
  have hdiv : 2187 ∣ 3 ^ (D + 2) * u := (show (2187 : ℕ) ∣ 3 ^ (D + 2) from
    Nat.pow_dvd_pow 3 (show 7 ≤ D + 2 by omega)).trans (dvd_mul_right _ _)
  have hm : Nat.ModEq 2187 (2 ^ 18 * (2 ^ (G - 18) * X)) (2 ^ 18 * 746) := by
    rw [← mul_assoc, ← pow_add, show 18 + (G - 18) = G by omega, ← hZ]
    change (3 ^ (D + 2) * u + 71) % 2187 = (2 ^ 18 * 746) % 2187
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  exact hm.cancel_left_of_coprime (by decide : Nat.Coprime 2187 (2 ^ 18))

private theorem rationalBridge_price {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {D d u G X : ℕ} (hD : 7 ≤ D) (hG : 29 ≤ G) (hZ : 3 ^ (D + 2) * u + 71 = 2 ^ G * X)
    (hslope : 3 ^ (D - 3) ≤ 2 ^ (d + 18)) :
    W (triplingRationalPhaseZeroBase (G - 18) X) < W (2 ^ d * u) := by
  let c := triplingRationalPhaseZeroBase (G - 18) X
  obtain ⟨hcEq, _, _⟩ := rationalBridge_anchorShape (rationalBridge_mod hD (by omega) hZ)
  change 243 * c + 503 = 2 ^ (G - 18) * X at hcEq
  have hcScale : 2 ^ 18 * (243 * c + 503) = 3 ^ (D + 2) * u + 71 := by
    rw [hcEq, ← mul_assoc, ← pow_add, show 18 + (G - 18) = G by omega, hZ]
  have hcLinear : 2 ^ 18 * c + 542627 = 3 ^ (D - 3) * u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 243)
    apply Nat.add_right_cancel (m := 71)
    calc
      _ = 2 ^ 18 * (243 * c + 503) := by ring
      _ = 3 ^ (D + 2) * u + 71 := hcScale
      _ = _ := by rw [show D + 2 = 5 + (D - 3) by omega, pow_add]; ring
  have hc16Mod : Nat.ModEq 16 (243 * c + 503) (243 * 3 + 503) := by
    rw [hcEq]
    have hdiv : 16 ∣ 2 ^ (G - 18) * X := (show (16 : ℕ) ∣ 2 ^ (G - 18) from
      Nat.pow_dvd_pow 2 (show 4 ≤ G - 18 by omega)).trans (dvd_mul_right _ _)
    exact Nat.mod_eq_zero_of_dvd hdiv
  have hc16 : c % 16 = 3 := (Nat.ModEq.add_right_cancel' 503 hc16Mod).cancel_left_of_coprime (by decide)
  have hc81Mod : Nat.ModEq 81 (2 ^ 18 * c + 542627) (2 ^ 18 * 46 + 542627) := by
    rw [hcLinear]
    have hdiv : 81 ∣ 3 ^ (D - 3) * u := (show (81 : ℕ) ∣ 3 ^ (D - 3) from
      Nat.pow_dvd_pow 3 (show 4 ≤ D - 3 by omega)).trans (dvd_mul_right _ _)
    exact Nat.mod_eq_zero_of_dvd hdiv
  have hc81 : c % 81 = 46 := (Nat.ModEq.add_right_cancel' 542627 hc81Mod).cancel_left_of_coprime (by decide)
  have hW_c := rationalBridgeWeight hW hc16 (by omega) (by omega)
  have hcap : 2 ^ 18 * c < 2 ^ 18 * (2 ^ d * u) := calc
    _ < 3 ^ (D - 3) * u := by omega
    _ ≤ 2 ^ (d + 18) * u := Nat.mul_le_mul_right _ hslope
    _ = _ := by rw [pow_add]; ring
  exact hW_c.le.trans_lt ((Nat.lt_of_mul_lt_mul_left hcap).trans_le (rationalBridgeWeightLower hW _))

private theorem rationalBridgeTwiceOdd {n : ℕ} (hn : Odd n) : 2 * shortcutStep n = 3 * n + 1 := by
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  have := Nat.odd_iff.mp hn
  omega

private theorem rationalBridgeUpperLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D u G X : ℕ} (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3) (hG : 6 ≤ G)
    (hZ : 3 ^ (D + 2) * u + 71 = 2 ^ G * X) : P (9 * (2 ^ d * u) - 1) ↔ P X := by
  let n := 3 ^ D * u - 1
  have hn : 3 ^ D * u = 1 + n := by
    have h := Nat.mul_pos (by positivity : 0 < (3 : ℕ) ^ D) hu
    dsimp [n]
    omega
  let Y := 2 ^ (G - 6) * X
  have hfac : 2 ^ G * X = 16 * (4 * Y) := by
    have hpow := (congrArg (fun j : ℕ => (2 : ℕ) ^ j) (show G = 6 + (G - 6) by omega)).trans
      (pow_add _ _ _)
    rw [hpow]
    dsimp [Y]
    ring
  have heq : 9 * n + 16 * 5 = 16 * (4 * Y) := by
    rw [← hfac, ← hZ, pow_add, show (3 : ℕ) ^ 2 = 9 by decide, mul_assoc,
      show (3 : ℕ) ^ D * (9 * u) = 9 * (3 ^ D * u) by ring, hn]
    omega
  have hd : 16 ∣ 9 * n := by
    have ht : 16 ∣ 9 * n + 16 * 5 := by rw [heq]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub ht (dvd_mul_right (16 : ℕ) 5)
  obtain ⟨v, hv⟩ := (by decide : Nat.Coprime 16 9).dvd_of_dvd_mul_left hd
  have hV : 3 ^ D * u = 1 + 2 ^ 4 * v := by rw [hn, hv]; rfl
  have hz : 16 * (9 * v + 5) = 16 * (4 * Y) := by rw [← heq, hv]; ring
  have hmove := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) hz
  have hv4 : v % 4 = 3 := by have := Nat.mod_add_div v 4; omega
  have h1 := rationalBridgeTwiceOdd (n := v) (Nat.odd_iff.mpr (by omega))
  have h2 := rationalBridgeTwiceOdd (n := shortcutStep v) (Nat.odd_iff.mpr (by omega))
  have hrun : shortcutStep^[2] v = Y := by change shortcutStep (shortcutStep v) = Y; omega
  exact (triplingUpperHalving_upperLabel hp hu (by decide) hphase hV).trans
    ((rationalBridgeLabel hp hrun).trans (rationalBridgeLabel hp (shortcutFork_halvings (G - 6) X)))

/-- In first depth four the shifted rational comparison and protected phase window suffice. -/
theorem triplingAgreement_of_twoOddG4RationalBridge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u G X : ℕ} (p : TriplingShiftedPositiveLanding (D + 2) 71)
    (hD : 7 ≤ D) (hu : 0 < u) (hphase : D = d + 2 ∨ D = d + 3) (hX : Odd X)
    (hZ : 3 ^ (D + 2) * u + 71 = 2 ^ G * X)
    (hslope : 3 ^ (D - 3) ≤ 2 ^ (d + 18)) (hG : 29 ≤ G) (hclock : p.clock ≤ G)
    (hi : 13 ≤ (G - 29) / 2 - 1) (hj : 13 ≤ (G - p.clock) / 2 + p.excess - 1)
    (hbudget : triplingPositiveMixedProxy (max ((G - 29) / 2 - 1) ((G - p.clock) / 2 + p.excess - 1)) X <
      2 ^ d * u) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let i := (G - 29) / 2 - 1
  let j := (G - p.clock) / 2 + p.excess - 1
  have hmod := rationalBridge_mod hD (by omega) hZ
  have hprice := rationalBridge_price hW hD hG hZ hslope
  have hattach := triplingPositive_rationalZeroAttachment hp (by omega) hX.pos hmod hprice hbelow
  have hAttachPhase : P X ↔ P (triplingMixedPhaseLabel X i ((G - 29) % 2)) := by
    rw [show G - 18 - 11 = G - 29 by omega] at hattach
    have h := triplingRationalBridgePhase hp (n := G - 29) (E := 0) (i := i) hX (by dsimp [i]; omega)
    simp only [pow_zero, one_mul] at h
    exact hattach.trans h
  have hshape : (3 : ℤ) ^ (D + 2) * u + 71 = 2 ^ (p.clock + (G - p.clock)) * X := by
    rw [Nat.add_sub_of_le hclock]
    exact_mod_cast hZ
  have hStart := rationalBridgeLabel hp (triplingShiftedPositive_lift p hshape)
  have hTargetPhase := triplingRationalBridgePhase hp (i := j) (n := G - p.clock) (E := p.excess) hX (by dsimp [j]; omega)
  have hpath := triplingPositive_protectedPhaseWindow hp hW hi hj
    (e := (G - 29) % 2) (f := (G - p.clock) % 2)
    (by omega) (by omega) hX hbudget hbelow
  calc
    P (2 ^ d * u) ↔ P u := rationalBridgeLabel hp (shortcutFork_halvings d u)
    _ ↔ P (triplingMixedPhaseLabel X j ((G - p.clock) % 2)) := hStart.trans hTargetPhase
    _ ↔ P (triplingMixedPhaseLabel X i ((G - 29) % 2)) := hpath.symm
    _ ↔ P X := hAttachPhase.symm
    _ ↔ P (9 * (2 ^ d * u) - 1) := (rationalBridgeUpperLabel hp hu hphase (by omega) hZ).symm

private def rationalBridgeD9Profile : TriplingShiftedPositiveLanding (9 + 2) 71 :=
  ⟨23, 2, 628955, 13282, by decide, by decide, by decide, by decide⟩

private theorem rationalBridgeD9_budget {d u G X : ℕ} (hd : 6 ≤ d) (hu : 0 < u) (hG : 57 ≤ G)
    (hX : 0 < X) (hZ : 3 ^ (9 + 2) * u + 71 = 2 ^ G * X) :
    triplingPositiveMixedProxy ((G - 19) / 2 - 1) X < 2 ^ d * u := by
  let K := (G - 19) / 2
  have hK : 19 ≤ K := by dsimp [K]; omega
  have hG' : 19 + 2 * K ≤ G := by dsimp [K]; omega
  have hpow : (2 : ℕ) ^ 18 * 3 ^ (K - 10) ≤ 4 ^ K := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hK
    rw [ht, show 19 + t - 10 = 9 + t by omega, pow_add 3 9, pow_add 4 19, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) t)
  let Y := 3 ^ (K - 10) * X
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hy : 172 + 2 ^ 24 * Y ≤ 2 ^ 25 * Y := by omega
  have hZupper : 2 ^ G * X < 2 ^ 12 * (2 ^ d * u) := by
    rw [← hZ]
    have hconst : 71 ≤ 71 * u := by simpa only [Nat.mul_one] using
      (Nat.mul_le_mul_left 71 (show 1 ≤ u from hu))
    have hpowD : 3 ^ (9 + 2) + 71 < 2 ^ (d + 12) := (by decide : 3 ^ (9 + 2) + 71 < (2 : ℕ) ^ 18).trans_le
      (Nat.pow_le_pow_right (by decide) (show 18 ≤ d + 12 by omega))
    calc
      _ ≤ (3 ^ (9 + 2) + 71) * u := by rw [Nat.add_mul]; exact Nat.add_le_add_left hconst _
      _ < 2 ^ (d + 12) * u := Nat.mul_lt_mul_of_pos_right hpowD hu
      _ = _ := by rw [pow_add]; ring
  have hpriced : 2 ^ 12 * triplingPositiveMixedProxy (K - 1) X < 2 ^ 12 * (2 ^ d * u) := calc
    _ ≤ 2 ^ 12 * (2 ^ 25 * Y) := by unfold triplingPositiveMixedProxy; rw [show K - 1 - 9 = K - 10 by omega]; exact Nat.mul_le_mul_left _ hy
    _ = 2 ^ 19 * (2 ^ 18 * 3 ^ (K - 10)) * X := by dsimp [Y]; ring
    _ ≤ 2 ^ 19 * 4 ^ K * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = 2 ^ (19 + 2 * K) * X := by rw [pow_add, pow_mul]; rfl
    _ ≤ 2 ^ G * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hG')
    _ < _ := hZupper
  exact Nat.lt_of_mul_lt_mul_left hpriced

/-- The two depth-nine profiles with first depth four and total clock at least 57. -/
def TriplingTwoOddRationalD9Covered (b : ℕ) : Prop :=
  ∃ d u G X : ℕ, (d = 6 ∨ d = 7) ∧ b = 2 ^ d * u ∧ 57 ≤ G ∧ Odd X ∧
    3 ^ (9 + 2) * u + 71 = 2 ^ G * X

/-- The protected rational comparison gives strict descent on the entire depth-nine intermediate strip. -/
theorem triplingAgreement_of_twoOddRationalD9Covered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : 0 < b) (h : TriplingTwoOddRationalD9Covered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, G, X, hd, rfl, hG, hX, hZ⟩ := h
  have hu : 0 < u := by
    by_contra! hzero
    have he : u = 0 := by omega
    simp [he] at hb
  have hphase : 9 = d + 2 ∨ 9 = d + 3 := by omega
  have hslope : 3 ^ (9 - 3) ≤ 2 ^ (d + 18) := by rcases hd with rfl | rfl <;> decide
  have hbudget := rationalBridgeD9_budget (show 6 ≤ d by omega) hu hG hX.pos hZ
  refine triplingAgreement_of_twoOddG4RationalBridge hp hW rationalBridgeD9Profile (by decide)
    hu hphase hX hZ hslope (by omega) (show 23 ≤ G by omega) (by omega) ?_ ?_ hbelow
  · change 13 ≤ (G - 23) / 2 + 2 - 1
    omega
  · change triplingPositiveMixedProxy (max ((G - 29) / 2 - 1) ((G - 23) / 2 + 2 - 1)) X < 2 ^ d * u
    rw [show max ((G - 29) / 2 - 1) ((G - 23) / 2 + 2 - 1) = (G - 19) / 2 - 1 by omega]
    exact hbudget

#print axioms triplingPositive_oneIndexOfProtectedProxy
#print axioms triplingRationalBridgePhase
#print axioms triplingPositive_protectedPhaseWindow
#print axioms triplingPositive_rationalZeroAttachment
#print axioms triplingPositive_rationalPhaseAttachment
#print axioms triplingAgreement_of_twoOddG4RationalBridge
#print axioms triplingAgreement_of_twoOddRationalD9Covered

end CollatzConjecture
