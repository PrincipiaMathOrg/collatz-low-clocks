import Collatz.Ledger.TriplingG2G4MixedReturn
import Collatz.Ledger.TriplingScaledNegativeWindow

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private theorem middle65Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem middle65DyadicUnit (w : ℕ) (hw : w % 3 ≠ 0) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ 11 ∧ (2 ^ k * w) % 9 = 1 := by
  have h : ∀ r : Fin 9, r.val % 3 ≠ 0 →
      ∃ k : Fin 12, 6 ≤ k.val ∧ (2 ^ k.val * r.val) % 9 = 1 := by decide
  have hr : (w % 9) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  obtain ⟨k, hk, hm⟩ := h ⟨w % 9, Nat.mod_lt _ (by decide)⟩ hr
  exact ⟨k.val, hk, by omega, by rw [← Nat.mul_mod_mod]; exact hm⟩

private theorem middle65DyadicPhase {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k w : ℕ} (hw : 0 < w) (hcmp : P (2 ^ k * w) ↔ P (9 * (2 ^ k * w) - 1)) :
    P w ↔ P (3 ^ (k + 2) * w - 1) := by
  have hl := middle65Label hp (shortcutFork_halvings k w)
  have hr := adaptive_odd_shift k (9 * w) (by positivity)
  rw [show (2 : ℕ) ^ k * (9 * w) = 9 * (2 ^ k * w) by ring,
    show (3 : ℕ) ^ k * (9 * w) = 3 ^ (k + 2) * w by rw [pow_add]; ring] at hr
  exact hl.symm.trans (hcmp.trans (middle65Label hp hr))

private theorem middle65MinusOneWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : 0 < w) (hunit : w % 3 ≠ 0)
    (hprice : 1048576 * (2654208 * w) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 8 * w - 1) ↔ P w := by
  obtain ⟨k, hk, hkmax, hmod⟩ := middle65DyadicUnit w hunit
  have hpow₁ : (2 : ℕ) ^ k ≤ 2048 := Nat.pow_le_pow_right (by decide) hkmax
  have hcost : W (2 ^ k * w) < W b := (hW.2.1 _).trans_lt
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hpow₁.trans (by decide)))).trans_lt hprice)
  have hpow₂ : (2 : ℕ) ^ (k + 2 - 1) ≤ 4096 :=
    Nat.pow_le_pow_right (by decide) (by omega : k + 2 - 1 ≤ 12)
  have hscale : 648 * 2 ^ (k + 2 - 1) ≤ 2654208 := Nat.mul_le_mul_left _ hpow₂
  have hwindow := triplingNegativePhase_capWindow hp hW (i := 8) (j := k + 2) hw
    (by omega) (Or.inr ⟨by decide, ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hscale))).trans_lt hprice⟩)
    hbelow
  have hpaid := middle65DyadicPhase hp hw (hbelow (2 ^ k * w) (by positivity) hmod hcost)
  exact hwindow.trans hpaid.symm

private theorem middle65Mixer {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a c : TriplingSignedLift} {b w h q H Q R E τ m : ℕ} (hw : 0 < w)
    (hword : TriplingSignedLanding a ⟨5, h, q⟩ τ m)
    (hl : TriplingSignedLanding c ⟨5, H, Q⟩ 7 3)
    (hr : TriplingSignedLanding c.upper ⟨1, R, E⟩ 11 2)
    (hindex : 2 * h + 3 * q = 2 * H + 3 * Q) (hq : 3 ≤ q) (hQ : 3 ≤ Q)
    (hoff : c.offset = 26) (hdiv : 9 ∣ c.stride)
    (hprice : 1048576 * (c.stride * w) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (a.value w) ↔ P (3 ^ (R + E) * w - 1) := by
  have hpos : c.offset < c.stride * w := hl.1.trans_le (Nat.le_mul_of_pos_right _ hw)
  have hmod : c.value w % 9 = 1 := by
    obtain ⟨k, hk⟩ := hdiv
    change (c.stride * w - c.offset) % 9 = 1
    rw [hoff, hk, mul_assoc]
    rw [hoff, hk, mul_assoc] at hpos
    omega
  have hcost : W (c.value w) < W b := (hW.2.1 _).trans_lt
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt hprice)
  have hbridge := triplingNegativePhase_of_signedComparison hp .minusFive hw hl hr hq hQ hindex
    (Nat.sub_pos_of_lt hpos) hmod hcost hbelow
  exact (middle65Label hp (triplingSignedLanding_replay hword hw)).trans hbridge

/-- At the low middle clock-65 landing, replay of `-13` and a `-26` mixer
give agreement for all positive lifts divisible by `2 ^ 15`. -/
theorem triplingMiddle65_lowSignedTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v w : ℕ} (hw : 0 < w) (hshape : v + 13 = 32768 * w) (hres : v % 243 = 169)
    (hraw : 2 ^ 32 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  have hbudget : 2 ^ 32 * v ≤ W b := hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hwindow : 1048576 * (2654208 * w) < W b :=
    (show 1048576 * (2654208 * w) < 4294967296 * v by omega).trans_le hbudget
  have hunit : w % 3 ≠ 0 := by
    have hv : v % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 243), hres]
    omega
  let a : TriplingSignedLift := ⟨13, 15, 0⟩
  let c : TriplingSignedLift := ⟨26, 13, 2⟩
  have hcost : 1048576 * (c.stride * w) < W b :=
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (by decide : c.stride ≤ 2654208))).trans_lt hwindow)
  have hbridge : P (a.value w) ↔ P (3 ^ 8 * w - 1) := middle65Mixer hp hW hw
    (by decide : TriplingSignedLanding a ⟨5, 9, 3⟩ 6 3)
    (by decide : TriplingSignedLanding c ⟨5, 6, 5⟩ 7 3)
    (by decide : TriplingSignedLanding c.upper ⟨1, 2, 6⟩ 11 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) hcost hbelow
  have hav : a.value w = v := by change 32768 * w - 13 = v; omega
  rw [hav] at hbridge
  exact (hbridge.trans (middle65MinusOneWindow hp hW hw hunit hwindow hbelow)).symm

/-- At the high middle clock-65 landing, replay of `-47` and the phase-seven
bridge give agreement at every positive lift divisible by `27 * 2 ^ 12`. -/
theorem triplingMiddle65_highSignedTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v w : ℕ} (hw : 0 < w) (hshape : v + 47 = 110592 * w) (hres : v % 243 = 169)
    (hraw : 2 ^ 32 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  have hbudget : 2 ^ 32 * v ≤ W b := hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hshort : 2 ^ 35 * (32 * w) ≤ b := by
    rw [← mul_assoc, show (2 : ℕ) ^ 35 * 32 = 1099511627776 by decide]
    exact (show 1099511627776 * w ≤ 4294967296 * v by omega).trans hraw
  have hrem : 4096 * w = 8 + 9 * (v / 243) := by omega
  have hmod : w % 9 = 8 := by
    have he := congrArg (fun n : ℕ => n % 9) hrem
    change (4096 * w) % 9 = (8 + 9 * (v / 243)) % 9 at he
    simpa only [Nat.mul_mod 4096 w, show 4096 % 9 = 1 by decide, one_mul,
      Nat.mod_mod, Nat.add_mul_mod_self_left, show 8 % 9 = 8 by decide] using he
  have hmod' : (32 * w) % 9 = 4 := by rw [Nat.mul_mod, hmod]
  have hentry := triplingAgreement_of_scaledNegativeFour hp hW
    (by positivity : 0 < 32 * w) ⟨w, rfl⟩ hmod' hshort hbelow
  have hentry' : P w ↔ P (3 ^ 7 * w - 1) := middle65DyadicPhase hp (k := 5) hw hentry
  let a : TriplingSignedLift := ⟨47, 12, 3⟩
  let c : TriplingSignedLift := ⟨26, 11, 3⟩
  have hcost : 1048576 * (c.stride * w) < W b := by
    rw [← mul_assoc, show 1048576 * c.stride = 57982058496 by decide]
    exact (show 57982058496 * w < 4294967296 * v by omega).trans_le hbudget
  have hbridge : P (a.value w) ↔ P (3 ^ 7 * w - 1) := middle65Mixer hp hW hw
    (by decide : TriplingSignedLanding a ⟨5, 1, 8⟩ 11 5)
    (by decide : TriplingSignedLanding c ⟨5, 4, 6⟩ 7 3)
    (by decide : TriplingSignedLanding c.upper ⟨1, 0, 7⟩ 11 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) hcost hbelow
  have hav : a.value w = v := by change 110592 * w - 47 = v; omega
  rw [hav] at hbridge
  exact hentry'.trans hbridge.symm

/-- Two rational predecessors with a common upper landing improve the
low middle precision to ten bits. The terminal cofactor may be even. -/
theorem triplingMiddle65_lowRationalTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v w : ℕ} (hw : 0 < w) (hshape : v + 13 = 1024 * w) (hres : v % 27 = 7)
    (hraw : 2 ^ 32 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  have hmod : Nat.ModEq 27 (1024 * w) (1024 * 17) := by
    change (1024 * w) % 27 = (1024 * 17) % 27
    rw [← hshape, Nat.add_mod, hres]
  have hwmod : w % 27 = 17 := hmod.cancel_left_of_coprime (by decide)
  let c₁ := (32 * w - 1) / 3
  let c₂ := (16384 * w - 209) / 3
  have he₁ : 3 * c₁ + 1 = 32 * w := by dsimp [c₁]; omega
  have he₂ : 3 * c₂ + 209 = 16384 * w := by dsimp [c₂]; omega
  have hodd₁ : Odd c₁ := Nat.odd_iff.mpr (by omega)
  have hodd₂ : Odd c₂ := Nat.odd_iff.mpr (by omega)
  have hstep₁ : shortcutStep c₁ = 16 * w := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd₁)]
    omega
  have hstep₂ : shortcutStep c₂ = 8 * v := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd₂)]
    omega
  have hl₁ := hp c₁
  have hl₂ := hp c₂
  rw [hstep₁] at hl₁
  rw [hstep₂] at hl₂
  have hq₁ : 9 * c₁ - 1 = 2 ^ 5 * (3 * w) - 4 := by norm_num; omega
  have hq₂ : 9 * c₂ - 1 = 2 ^ 14 * (3 * w) - 628 := by norm_num; omega
  have hj₁ : shortcutStep^[5] (9 * c₁ - 1) = 81 * w - 1 := by
    rw [hq₁]
    have h := triplingSignedClock_replay (w := 3 * w)
      (by decide : TriplingSignedClock 4 1 5 3) (by norm_num; omega)
    rwa [show (3 : ℕ) ^ 3 * (3 * w) = 81 * w by ring] at h
  have hj₂ : shortcutStep^[14] (9 * c₂ - 1) = 81 * w - 1 := by
    rw [hq₂]
    have h := triplingSignedClock_replay (w := 3 * w)
      (by decide : TriplingSignedClock 628 1 14 3) (by norm_num; omega)
    rwa [show (3 : ℕ) ^ 3 * (3 * w) = 81 * w by ring] at h
  have hbudget : 2 ^ 32 * v ≤ W b := hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hp₁ := hbelow c₁ (by omega) (by omega)
    ((hW.2.1 c₁).trans_lt ((show 1048576 * c₁ < 4294967296 * v by omega).trans_le hbudget))
  have hp₂ := hbelow c₂ (by omega) (by omega)
    ((hW.2.1 c₂).trans_lt ((show 1048576 * c₂ < 4294967296 * v by omega).trans_le hbudget))
  have hl := hl₁.trans (middle65Label hp (shortcutFork_halvings 4 w))
  have hr := hl₂.trans (middle65Label hp (shortcutFork_halvings 3 v))
  have hjoin := (middle65Label hp hj₁).trans (middle65Label hp hj₂).symm
  exact hl.symm.trans (hp₁.trans (hjoin.trans (hp₂.symm.trans hr)))

/-- A single rational predecessor covers the complete low middle clock-65
progression at four bits of lower halving precision. -/
theorem triplingMiddle65_lowShortReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v w : ℕ} (hshape : v + 13 = 16 * w) (hres : v % 243 = 169)
    (hraw : 2 ^ 32 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P w ↔ P v := by
  have hmod : Nat.ModEq 243 (16 * w) (16 * 224) := by
    change (16 * w) % 243 = (16 * 224) % 243
    rw [← hshape, Nat.add_mod, hres]
  have hwmod : w % 243 = 224 := hmod.cancel_left_of_coprime (by decide)
  let k := w / 243
  have hw : w = 224 + 243 * k := by rw [← hwmod]; exact (Nat.mod_add_div _ _).symm
  have hv : v = 3571 + 2 ^ 4 * (243 * k) := by norm_num; omega
  let c := 2116 + 2304 * k
  have hc : c = 2116 + 2 ^ 8 * (9 * k) := by dsimp [c]; ring
  have hQc : 9 * c - 1 = 19043 + 2 ^ 8 * (81 * k) := by dsimp [c]; norm_num; omega
  have hl : shortcutStep^[8] c = w := by
    rw [hc, shortcutIterate_add_pow, show shortcutStep^[8] 2116 = 224 by decide,
      show shortcutSlope 8 2116 = 27 by decide, hw]
    ring
  have hr : shortcutStep^[8] (9 * c - 1) = shortcutStep^[4] v := by
    rw [hQc, hv, shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[8] 19043 = 2009 by decide, show shortcutStep^[4] 3571 = 2009 by decide,
      show shortcutSlope 8 19043 = 27 by decide, show shortcutSlope 4 3571 = 9 by decide]
    ring
  have hbudget : 2 ^ 32 * v ≤ W b := hraw.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hcost : W c < W b := (hW.2.1 c).trans_lt
    ((show 1048576 * c < 4294967296 * v by dsimp [c]; omega).trans_le hbudget)
  have hpay := hbelow c (by dsimp [c]; positivity) (by dsimp [c]; omega) hcost
  exact (middle65Label hp hl).symm.trans (hpay.trans ((middle65Label hp hr).trans
    (middle65Label hp (rfl : shortcutStep^[4] v = shortcutStep^[4] v)).symm))

#print axioms triplingMiddle65_lowSignedTail
#print axioms triplingMiddle65_highSignedTail
#print axioms triplingMiddle65_lowRationalTail
#print axioms triplingMiddle65_lowShortReturn

end CollatzConjecture
