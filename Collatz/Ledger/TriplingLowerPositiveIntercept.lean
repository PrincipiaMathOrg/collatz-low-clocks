import Collatz.Ledger.TriplingLowerPositiveProfiles
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private theorem lowerInterceptLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private structure LowerReplay where
  a : ℕ
  clock : ℕ
  odds : ℕ
  destination : ℕ

private structure LowerProxy where
  anchor : ℕ
  leftClock : ℕ
  leftOdds : ℕ
  rightClock : ℕ
  rightOdds : ℕ

private def lowerInterceptSchedule : ℕ → LowerReplay × Option LowerProxy
  | 2 => (⟨3, 0, 0, 1⟩, none)
  | 4 => (⟨4, 4, 1, 1⟩, none)
  | 6 => (⟨3, 59, 33, 1⟩, none)
  | 8 => (⟨5, 19, 7, 1⟩, none)
  | 10 => (⟨3, 29, 10, 1⟩, none)
  | 12 => (⟨4, 85, 44, 1⟩, none)
  | 14 => (⟨3, 86, 42, 1⟩, none)
  | 16 => (⟨6, 64, 28, 1⟩, none)
  | 18 => (⟨3, 124, 62, 1⟩, none)
  | 20 => (⟨4, 93, 41, 1⟩, none)
  | 22 => (⟨3, 170, 87, 1⟩, none)
  | 24 => (⟨5, 200, 111, 506⟩, some ⟨100, 18, 7, 4, 2⟩)
  | 26 => (⟨3, 199, 106, 155⟩, some ⟨46, 12, 4, 3, 1⟩)
  | 28 => (⟨4, 215, 110, 1⟩, none)
  | 30 => (⟨3, 199, 102, 155⟩, some ⟨46, 12, 4, 3, 1⟩)
  | 32 => (⟨7, 195, 100, 155⟩, some ⟨46, 12, 4, 3, 1⟩)
  | 34 => (⟨3, 223, 116, 3431⟩, some ⟨658, 35, 16, 42, 26⟩)
  | 36 => (⟨4, 222, 114, 3431⟩, some ⟨658, 35, 16, 42, 26⟩)
  | 38 => (⟨3, 223, 112, 3431⟩, some ⟨658, 35, 16, 42, 26⟩)
  | 40 => (⟨5, 221, 110, 3431⟩, some ⟨658, 35, 16, 42, 26⟩)
  | 42 => (⟨3, 223, 108, 3431⟩, some ⟨658, 35, 16, 42, 26⟩)
  | _ => (⟨0, 0, 0, 0⟩, none)

private def LowerReplay.seed (r : LowerReplay) (M : ℕ) : ℕ := (3 ^ M - 1) / 2 ^ r.a
private def LowerReplay.bit (r : LowerReplay) (s : ℕ) : ℕ := s - (r.a + r.clock)
private def LowerProxy.shift (p : LowerProxy) (M : ℕ) (r : LowerReplay) : ℕ := M + r.odds - (2 + p.rightOdds)

private def lowerInterceptIndex (h e s : ℕ) : ℕ := max (s / 2 - 1) (h / 2 + e - 1)

private def LowerWindowGate (M h e : ℕ) : Prop :=
  13 ≤ h / 2 + (e - 1) - 1 ∧
    triplingPositiveMixedProxy (lowerInterceptIndex h e 226) 1 < 2 ^ (226 + (M - 4)) ∧
    triplingPositiveMixedProxy (lowerInterceptIndex (h + 1) e 227) 1 < 2 ^ (227 + (M - 4))

private instance (M h e : ℕ) : Decidable (LowerWindowGate M h e) := by
  unfold LowerWindowGate
  infer_instance

private def LowerInterceptValid (M : ℕ) (r : LowerReplay) (proxy : Option LowerProxy) : Prop :=
  2 ≤ r.a ∧ 3 ^ M = 1 + 2 ^ r.a * r.seed M ∧
    shortcutStep^[r.clock] (r.seed M) = r.destination ∧ shortcutSlope r.clock (r.seed M) = 3 ^ r.odds ∧
    r.a + r.clock ≤ 226 ∧
    match proxy with
    | none => r.destination = 1 ∧ LowerWindowGate M (r.bit 226) (M + r.odds)
    | some p =>
        p.anchor % 9 = 1 ∧ (p.anchor % 16 = 2 ∨ p.anchor % 16 = 4 ∨ p.anchor % 16 = 14) ∧
        p.anchor % 81 ≠ 1 ∧ p.anchor % 81 ≠ 64 ∧
        shortcutStep^[p.leftClock] p.anchor = 1 ∧ shortcutSlope p.leftClock p.anchor = 3 ^ p.leftOdds ∧
        shortcutStep^[p.rightClock] (9 * p.anchor - 1) = r.destination ∧
        shortcutSlope p.rightClock (9 * p.anchor - 1) = 3 ^ p.rightOdds ∧
        p.rightClock + r.bit 226 ≥ max 4 p.leftClock ∧ 5 ≤ p.shift M r ∧
        p.anchor + 2 ^ (p.rightClock + r.bit 226) * 3 ^ p.shift M r < 2 ^ (226 + (M - 4)) ∧
        LowerWindowGate M (p.rightClock + r.bit 226 - p.leftClock) (p.shift M r + p.leftOdds)

private instance (M : ℕ) (r : LowerReplay) (p : Option LowerProxy) :
    Decidable (LowerInterceptValid M r p) := by
  cases p <;> unfold LowerInterceptValid <;> infer_instance

private theorem lowerInterceptSchedule_valid {M : ℕ} (hmin : 2 ≤ M) (hmax : M ≤ 42)
    (he : Even M) : LowerInterceptValid M (lowerInterceptSchedule M).1 (lowerInterceptSchedule M).2 := by
  have hm := Nat.even_iff.mp he
  interval_cases M <;> first | decide | norm_num at hm

private theorem lowerInterceptAvoid {c m d r : ℕ} (hd : d ∣ m) (h : c % d ≠ r % d) : c % m ≠ r := by
  intro hr
  exact h (by rw [← Nat.mod_mod_of_dvd c hd, hr])

private theorem lowerInterceptWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h16 : c % 16 = 2 ∨ c % 16 = 4 ∨ c % 16 = 14)
    (h1 : c % 81 ≠ 1) (h17 : c % 81 ≠ 64) : W c ≤ c := by
  have avoid (m r : ℕ) (hm : 16 ∣ m) (hr : r % 16 ≠ 2 ∧ r % 16 ≠ 4 ∧ r % 16 ≠ 14) : c % m ≠ r :=
    lowerInterceptAvoid hm (by omega)
  have hc4 : c % 4 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd c (show 4 ∣ 16 by decide)]
    rcases h16 with h | h | h <;> rw [h] <;> decide
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2031 (by decide) (by decide), show c % 16 ≠ 1 by omega,
      lowerInterceptAvoid (m := 4782969) (r := 1) (show 81 ∣ 4782969 by decide) h1,
      lowerInterceptAvoid (m := 4782969) (r := 4782952) (show 81 ∣ 4782969 by decide) h17,
      avoid 1099511627776 1099511627759 (by decide) (by decide),
      avoid 1099511627776 1099511627768 (by decide) (by decide),
      avoid 1099511627776 1099511627775 (by decide) (by decide),
      avoid 1099511627776 0 (by decide) (by decide), ite_false, one_mul]
  exact hW.2.2 c hbase (Or.inl hc4) (avoid 262144 194543 (by decide) (by decide))

private theorem lowerInterceptWindowPrice {M h e s t : ℕ} (hg : LowerWindowGate M h e)
    (hs : 226 ≤ s) (ht : 0 < t) :
    triplingPositiveMixedProxy (lowerInterceptIndex (h + (s - 226)) e s) t < 2 ^ (s + (M - 4)) * t := by
  let S := if s % 2 = 0 then 226 else 227
  let k := (s - S) / 2
  let J := lowerInterceptIndex (h + (S - 226)) e S
  have hS : 226 ≤ S := by dsimp [S]; split_ifs <;> decide
  have hsEq : s = S + 2 * k := by dsimp only [S, k]; split_ifs <;> omega
  have hJ : 9 ≤ J := (show 9 ≤ S / 2 - 1 by omega).trans (le_max_left _ _)
  have hidx : lowerInterceptIndex (h + (s - 226)) e s = J + k := by
    have ht0 := hg.1
    dsimp [J, lowerInterceptIndex] at *
    omega
  have hbase : triplingPositiveMixedProxy J 1 < 2 ^ (S + (M - 4)) := by
    dsimp only [J, S]
    split_ifs
    · simpa only [Nat.sub_self, add_zero] using hg.2.1
    · exact hg.2.2
  rw [hidx, triplingPositiveMixedProxy, show J + k - 9 = (J - 9) + k by omega, pow_add]
  let A := (2 : ℕ) ^ 24 * 3 ^ (J - 9)
  have hX : 0 < (4 : ℕ) ^ k * t := by positivity
  have h172 : 172 ≤ 172 * (4 ^ k * t) := by simpa only [mul_one] using Nat.mul_le_mul_left 172 hX
  have h3 : 3 ^ k * t ≤ (4 : ℕ) ^ k * t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = 172 + A * (3 ^ k * t) := by dsimp [A]; ring
    _ ≤ (172 + A) * (4 ^ k * t) := by rw [add_mul]; exact Nat.add_le_add h172 (Nat.mul_le_mul_left _ h3)
    _ < 2 ^ (S + (M - 4)) * (4 ^ k * t) :=
      Nat.mul_lt_mul_of_pos_right (by simpa [triplingPositiveMixedProxy, A] using hbase) hX
    _ = _ := by
      rw [show s + (M - 4) = (S + (M - 4)) + 2 * k by omega,
        pow_add (2 : ℕ) (S + (M - 4)) (2 * k), pow_mul]
      ring

private theorem lowerInterceptFunding {M d δ u s t : ℕ} (hM : M ≤ d + 4)
    (hu : u = 3 ^ δ + 2 ^ s * t) : 2 ^ (s + (M - 4)) * t ≤ 2 ^ d * u := by
  have hs : 2 ^ s * t ≤ u := by rw [hu]; exact Nat.le_add_left _ _
  rw [add_comm s, pow_add, mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hs

private theorem lowerIntercept_finish {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {M d δ u s t h e e' : ℕ} (hM : M ≤ d + 4) (hδ : δ ≤ 1)
    (hs : 226 ≤ s) (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t)
    (hg : LowerWindowGate M h e) (hee : e' ≤ e) (hee' : e ≤ e' + 1)
    (hv : P (9 * (2 ^ d * u) - 1) ↔ P (1 + 2 ^ (h + (s - 226)) * (3 ^ e' * t)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let k := s - 5 * δ
  let l := h + (s - 226)
  let i := k / 2 + 2 * δ - 1
  let j := l / 2 + e' - 1
  have hi : 13 ≤ i := by dsimp [i, k]; omega
  have hj : 13 ≤ j := by have hh := hg.1; dsimp [j, l]; omega
  have hindices : max i j ≤ lowerInterceptIndex l e s := by dsimp [i, j, k, lowerInterceptIndex]; omega
  have hmono : triplingPositiveMixedProxy (max i j) t ≤ triplingPositiveMixedProxy (lowerInterceptIndex l e s) t := by
    unfold triplingPositiveMixedProxy
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))) _
  have hprice := hmono.trans_lt ((lowerInterceptWindowPrice hg hs ht.pos).trans_le (lowerInterceptFunding hM hu))
  have hl : shortcutStep^[5 * δ] u = 1 + 2 ^ k * (3 ^ (2 * δ) * t) := by
    have hcert : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
      rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
    rw [hu, show s = 5 * δ + k by dsimp [k]; omega, pow_add, mul_assoc, shortcutIterate_add_pow, hcert.1, hcert.2]
    ring
  have hL := (lowerInterceptLabel hp hl).trans
    (triplingRationalBridgePhase hp (i := i) ht (by change 13 ≤ i at hi; dsimp [i] at hi ⊢; omega))
  have hR := hv.trans
    (triplingRationalBridgePhase hp (i := j) ht (by change 13 ≤ j at hj; dsimp [j] at hj ⊢; omega))
  have hmid := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j) (e := k % 2) (f := l % 2)
    hi hj (by omega) (by omega) ht hprice hbelow
  exact (lowerInterceptLabel hp (shortcutFork_halvings d u)).trans (hL.trans (hmid.trans hR.symm))

private theorem lowerIntercept_apply {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u s t : ℕ} (r : LowerReplay) (p : Option LowerProxy)
    (hr : LowerInterceptValid (D + δ) r p) (hδ : δ ≤ 1) (hd : D = d + 2 ∨ D = d + 3)
    (hs : 226 ≤ s) (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let M := D + δ
  let v := r.seed M + 2 ^ (s - r.a) * (3 ^ D * t)
  obtain ⟨ha, hfactor, hdest, hslope, hstart, hpaid⟩ := hr
  have hbit : r.bit s = r.bit 226 + (s - 226) := by dsimp [LowerReplay.bit]; omega
  have hM : M ≤ d + 4 := by dsimp [M]; omega
  have hshape : 3 ^ D * u = 1 + 2 ^ r.a * v := by
    rw [hu, mul_add, ← pow_add, hfactor]
    dsimp only [v]
    rw [show (2 : ℕ) ^ s = 2 ^ r.a * 2 ^ (s - r.a) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hU := triplingUpperHalving_upperLabel hp (by rw [hu]; positivity) ha hd hshape
  have hv : shortcutStep^[r.clock] v = r.destination + 2 ^ (r.bit s) * (3 ^ (D + r.odds) * t) := by
    dsimp only [v]
    rw [show s - r.a = r.clock + r.bit s by dsimp [LowerReplay.bit]; omega,
      pow_add, mul_assoc, shortcutIterate_add_pow, hdest, hslope, pow_add]
    ring
  cases p with
  | none =>
      obtain ⟨hOne, hgate⟩ := hpaid
      rw [hOne, hbit] at hv
      have hlabel := hU.trans (lowerInterceptLabel hp hv)
      exact lowerIntercept_finish hp hW hM hδ hs hu ht hgate (by omega) (by omega) hlabel hbelow
  | some p =>
      obtain ⟨h9, h16, h81, h81', hL, hLo, hR, hRo, hK, hp5, hbase, hgate⟩ := hpaid
      let K := p.rightClock + r.bit s
      let K0 := p.rightClock + r.bit 226
      let q := p.shift M r
      let c := p.anchor + 2 ^ K * (3 ^ (q - δ) * t)
      change 5 ≤ q at hp5
      have hKeq : K = K0 + (s - 226) := by dsimp only [K, K0]; omega
      have hK4 : 4 ≤ K := by have hk := le_max_left 4 p.leftClock; omega
      have hKL : p.leftClock ≤ K := by have hk := le_max_right 4 p.leftClock; omega
      have hq : q + 2 + p.rightOdds = M + r.odds := by dsimp [q, LowerProxy.shift] at hp5 ⊢; omega
      have hc16 : c % 16 = p.anchor % 16 := by
        have hdiv : 16 ∣ 2 ^ K * (3 ^ (q - δ) * t) :=
          (show 16 ∣ 2 ^ K from Nat.pow_dvd_pow 2 hK4).trans (dvd_mul_right _ _)
        simp only [c, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
      have hc81 : c % 81 = p.anchor % 81 := by
        have hExp : 4 ≤ q - δ := by omega
        have hdiv : 81 ∣ 2 ^ K * (3 ^ (q - δ) * t) := dvd_mul_of_dvd_right
          ((show (3 : ℕ) ^ 4 ∣ 3 ^ (q - δ) from Nat.pow_dvd_pow 3 hExp).trans (dvd_mul_right _ _)) _
        simp only [c, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod]
      have hc9 : c % 9 = 1 := by
        rw [← Nat.mod_mod_of_dvd c (show 9 ∣ 81 by decide), hc81, Nat.mod_mod_of_dvd _ (show 9 ∣ 81 by decide), h9]
      have hcheap : c < 2 ^ (s + (M - 4)) * t := by
        let X := (2 : ℕ) ^ (s - 226) * t
        have hx : 0 < X := Nat.mul_pos (by positivity) ht.pos
        have hA : p.anchor ≤ p.anchor * X := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.anchor (show 1 ≤ X from hx)
        have he : 3 ^ (q - δ) ≤ (3 : ℕ) ^ q := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
        have hb : p.anchor + 2 ^ K0 * 3 ^ q < 2 ^ (226 + (M - 4)) := hbase
        calc
          c = p.anchor + 2 ^ K0 * (3 ^ (q - δ) * X) := by
            dsimp only [c, X]
            rw [hKeq, pow_add]
            ring
          _ ≤ (p.anchor + 2 ^ K0 * 3 ^ q) * X := by
            rw [add_mul, mul_assoc]
            exact Nat.add_le_add hA (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he))
          _ < 2 ^ (226 + (M - 4)) * X := Nat.mul_lt_mul_of_pos_right hb hx
          _ = _ := by
            dsimp only [X]
            rw [← mul_assoc, ← pow_add, show 226 + (M - 4) + (s - 226) = s + (M - 4) by omega]
      have hWc := lowerInterceptWeight hW (c := c) (by rwa [hc16]) (by rwa [hc81]) (by rwa [hc81])
      have hcost : W c < W (2 ^ d * u) := hWc.trans_lt
        (hcheap.trans_le ((lowerInterceptFunding hM hu).trans
          ((extendedTriplingWeight_ge _).trans (hW.1 _))))
      have hcPos : 0 < c := by have ht' := ht.pos; dsimp [c]; positivity
      have hcomp := hbelow c hcPos hc9 hcost
      have hm : shortcutStep^[p.rightClock] (9 * c - 1) = shortcutStep^[r.clock] v := by
        have hBig : 1 ≤ 9 * p.anchor := by omega
        have hScale : 9 * c = 9 * p.anchor + 2 ^ K * (9 * (3 ^ (q - δ) * t)) := by
          dsimp [c]
          ring
        have hShape : 9 * c - 1 = (9 * p.anchor - 1) + 2 ^ K * (9 * (3 ^ (q - δ) * t)) := by omega
        rw [hv, hShape, show K = p.rightClock + r.bit s by rfl, pow_add, mul_assoc,
          shortcutIterate_add_pow, hR, hRo]
        rw [show (3 : ℕ) ^ (D + r.odds) = 3 ^ p.rightOdds * 3 ^ (q - δ) * 9 by
          rw [show D + r.odds = p.rightOdds + (q - δ) + 2 by dsimp [M] at hq; omega, pow_add, pow_add]
          rfl]
        ring
      have hl : shortcutStep^[p.leftClock] c = 1 + 2 ^ (K - p.leftClock) * (3 ^ (q - δ + p.leftOdds) * t) := by
        dsimp only [c]
        rw [show (2 : ℕ) ^ K = 2 ^ p.leftClock * 2 ^ (K - p.leftClock) by rw [← pow_add, Nat.add_sub_of_le hKL],
          mul_assoc, shortcutIterate_add_pow, hL, hLo, pow_add]
        ring
      have hphase : K - p.leftClock = (K0 - p.leftClock) + (s - 226) := by omega
      rw [hphase] at hl
      have hlabel := hU.trans ((lowerInterceptLabel hp hv).trans
        ((lowerInterceptLabel hp (hm.trans hv)).symm.trans (hcomp.symm.trans (lowerInterceptLabel hp hl))))
      have hgate' : LowerWindowGate M (K0 - p.leftClock) (q + p.leftOdds) := hgate
      exact lowerIntercept_finish hp hW hM hδ hs hu ht hgate' (by omega) (by omega) hlabel hbelow

/-- Three suffix attachments and the direct small profiles cover the lower strip from 226. -/
def TriplingLowerPositiveInterceptCovered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 226 ≤ s

theorem triplingAgreement_of_lowerPositiveInterceptCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveInterceptCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, h39, hδ, hd, he, rfl, hu, ht, hs⟩ := hc
  have hmax : D + δ ≤ 42 := by have h := Nat.even_iff.mp he; omega
  have hp' := lowerInterceptSchedule_valid (show 2 ≤ D + δ by omega) hmax he
  exact lowerIntercept_apply hp hW _ _ hp' hδ hd hs hu ht hbelow

#print axioms triplingAgreement_of_lowerPositiveInterceptCovered

end CollatzConjecture
