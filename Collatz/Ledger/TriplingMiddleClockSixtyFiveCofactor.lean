import Collatz.Ledger.TriplingMiddleClockSixtyFiveReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 11000
set_option maxHeartbeats 5000000

private theorem cofactorTailLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem cofactorTailUnit (t : ℕ) (ht : t % 3 ≠ 0) :
    ∃ k : ℕ, 6 ≤ k ∧ k ≤ 11 ∧ (2 ^ k * t) % 9 = 1 := by
  have h : ∀ r : Fin 9, r.val % 3 ≠ 0 →
      ∃ k : Fin 12, 6 ≤ k.val ∧ (2 ^ k.val * r.val) % 9 = 1 := by decide
  have hr : (t % 9) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
  obtain ⟨k, hk, hm⟩ := h ⟨t % 9, Nat.mod_lt _ (by decide)⟩ hr
  exact ⟨k.val, hk, by omega, by rw [← Nat.mul_mod_mod]; exact hm⟩

private theorem cofactorTailPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {a : TriplingSignedLift} {b v t L K : ℕ} (ht : 0 < t)
    (hshape : v + a.offset = a.stride * t) (hsmall : 2 * a.offset ≤ a.stride)
    (hcap : 1048576 * K < 2 ^ L * a.stride) (hraw : 2 ^ (L + 1) * v ≤ b) :
    1048576 * (K * t) < W b := by
  have htwo := hsmall.trans (Nat.le_mul_of_pos_right _ ht)
  have hle : a.stride * t ≤ 2 * v := by omega
  calc
    _ < (2 ^ L * a.stride) * t := by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hcap ht
    _ ≤ 2 ^ L * (2 * v) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hle
    _ = 2 ^ (L + 1) * v := by rw [pow_succ, mul_assoc]
    _ ≤ b := hraw
    _ ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem cofactorTailMinusOne {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h q t : ℕ} (ht : 0 < t) :
    P ((TriplingSignedLift.mk 1 h q).value t) ↔ P (3 ^ (h + q) * t - 1) := by
  have h := adaptive_odd_shift h (3 ^ q * t) (by positivity)
  exact cofactorTailLabel hp (by
    simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, pow_add, mul_assoc] using h)

/-- An economical negative-one label of a normalized signed lift suffices to
join it to the unscaled positive cofactor of that lift. -/
theorem triplingSignedCofactorPhaseReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : TriplingSignedLift} {b v t L J : ℕ} (ht : 0 < t) (hunit : t % 3 ≠ 0)
    (hshape : v + a.offset = a.stride * t) (hsmall : 2 * a.offset ≤ a.stride) (hJ : 8 ≤ J)
    (hcap : 1048576 * (648 * 2 ^ (max J 13 - 1)) < 2 ^ L * a.stride)
    (hraw : 2 ^ (L + 1) * v ≤ b) (hupper : P v ↔ P (3 ^ J * t - 1))
    (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P v := by
  obtain ⟨k, hk, hkmax, hmod⟩ := cofactorTailUnit t hunit
  let j := max J 13
  have hprice := cofactorTailPrice hW ht hshape hsmall hcap hraw
  have hj : 13 ≤ j := le_max_right _ _
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow := hpow.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (648 : ℕ)))
  have hcost : W (2 ^ k * t) < W b := (hW.2.1 _).trans_lt
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)).trans_lt hprice)
  have hpay := hbelow (2 ^ k * t) (by positivity) hmod hcost
  have hleft := cofactorTailLabel hp (shortcutFork_halvings k t)
  have hstep := cofactorTailMinusOne hp (h := k) (q := 2) ht
  have heq : (TriplingSignedLift.mk 1 k 2).value t = 9 * (2 ^ k * t) - 1 := by
    simp only [TriplingSignedLift.value, TriplingSignedLift.stride]
    ring_nf
  rw [heq] at hstep
  have hlow := triplingNegativePhase_capWindow hp hW (i := k + 2) (j := j) ht
    (by omega) (Or.inr ⟨by omega, hprice⟩) hbelow
  have hhigh := triplingNegativePhase_capWindow hp hW (i := J) (j := j) ht
    (le_max_left _ _) (Or.inr ⟨hJ, hprice⟩) hbelow
  exact hleft.symm.trans (hpay.trans (hstep.trans (hlow.trans (hhigh.symm.trans hupper.symm))))

private theorem cofactorTailOfOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {a : TriplingSignedLift} {b v t L h q clock odds : ℕ} (ht : 0 < t) (hunit : t % 3 ≠ 0)
    (hshape : v + a.offset = a.stride * t) (hsmall : 2 * a.offset ≤ a.stride)
    (hword : TriplingSignedLanding a ⟨1, h, q⟩ clock odds) (hindex : 8 ≤ h + q)
    (hcap : 1048576 * (648 * 2 ^ (max (h + q) 13 - 1)) < 2 ^ L * a.stride)
    (hraw : 2 ^ (L + 1) * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P v := by
  have hs := cofactorTailLabel hp (triplingSignedLanding_replay hword ht)
  have hv : a.value t = v := by change a.stride * t - a.offset = v; omega
  rw [hv] at hs
  exact triplingSignedCofactorPhaseReturn hp hW ht hunit hshape hsmall hindex hcap hraw
    (hs.trans (cofactorTailMinusOne hp ht)) hbelow

private theorem cofactorTailOfMixed {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (s : TriplingSignedBasin) {a c : TriplingSignedLift} {b v t L h q H Q R E clock odds lc lo rc ro : ℕ}
    (ht : 0 < t) (hunit : t % 3 ≠ 0) (hshape : v + a.offset = a.stride * t)
    (hsmall : 2 * a.offset ≤ a.stride) (hword : TriplingSignedLanding a ⟨s.offset, h, q⟩ clock odds)
    (hl : TriplingSignedLanding c ⟨s.offset, H, Q⟩ lc lo) (hr : TriplingSignedLanding c.upper ⟨1, R, E⟩ rc ro)
    (hq : 3 ≤ q) (hQ : 3 ≤ Q) (hindex : s.index h q = s.index H Q)
    (hoff : c.offset % 9 = 8) (hdiv : 9 ∣ c.stride) (hJ : 8 ≤ R + E)
    (hmix : 1048576 * c.stride < 2 ^ L * a.stride)
    (hcap : 1048576 * (648 * 2 ^ (max (R + E) 13 - 1)) < 2 ^ L * a.stride)
    (hraw : 2 ^ (L + 1) * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P v := by
  have hc : c.offset < c.stride * t := hl.1.trans_le (Nat.le_mul_of_pos_right _ ht)
  have hcongr : c.value t % 9 = 1 := by
    have he : c.offset + c.value t = c.stride * t := by
      rw [TriplingSignedLift.value]
      omega
    have hm := congrArg (fun n : ℕ => n % 9) he
    rw [Nat.add_mod, hoff, Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _))] at hm
    have hlt := Nat.mod_lt (c.value t) (by decide : 0 < (9 : ℕ))
    omega
  have hcost : W (c.value t) < W b := (hW.2.1 _).trans_lt
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt (cofactorTailPrice hW ht hshape hsmall hmix hraw))
  have hs := cofactorTailLabel hp (triplingSignedLanding_replay hword ht)
  have hv : a.value t = v := by change a.stride * t - a.offset = v; omega
  rw [hv] at hs
  have hcmp := triplingNegativePhase_of_signedComparison hp s ht hl hr hq hQ hindex
    (Nat.sub_pos_of_lt hc) hcongr hcost hbelow
  exact triplingSignedCofactorPhaseReturn hp hW ht hunit hshape hsmall hJ hcap hraw
    (hs.trans hcmp) hbelow

private theorem cofactorTailFirstOdd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {S w t : ℕ} (hS : 1 ≤ S) (hw : Odd w) (hshape : 3 * w + 1 = 2 ^ S * t) :
    0 < t ∧ t % 3 ≠ 0 ∧ (P w ↔ P t) := by
  have ht : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    omega
  have hunit : t % 3 ≠ 0 := by
    intro he
    have hd : 3 ∣ 2 ^ S * t := (Nat.dvd_of_mod_eq_zero he).trans (dvd_mul_left _ _)
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [← hshape] at hm
    omega
  have hpow : (2 : ℕ) ^ S = 2 * 2 ^ (S - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hS]
  have hstep : shortcutStep w = 2 ^ (S - 1) * t := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hw), hshape, hpow, mul_assoc]
    omega
  have he := hp w
  rw [hstep] at he
  exact ⟨ht, hunit, he.trans (cofactorTailLabel hp (shortcutFork_halvings (S - 1) t))⟩

/-- The remaining short low middle width has an unbounded cofactor return
after its first odd shortcut. -/
theorem triplingAgreement_of_middle65LowSecondary {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v w : ℕ} (hD : D = 31 ∨ D = 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hscaled : v + 13 = 8 * w) (hw : Odd w)
    (hdiv : 2 ^ 23 ∣ 3 * w + 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨t, htshape⟩ := hdiv
  obtain ⟨ht, hunit, hl⟩ := cofactorTailFirstOdd hp (S := 23) (by decide) hw htshape
  let n := 9 * w - 14
  have hv : 169 ≤ v := by
    rw [← triplingMiddle65_cofactor (by omega : 5 ≤ D) hshape]
    exact Nat.mod_le _ _
  have hn : n + 17 = 2 ^ 23 * 3 ^ 1 * t := by
    change 9 * w - 14 + 17 = _
    rw [show (2 : ℕ) ^ 23 * 3 ^ 1 * t = 3 * (2 ^ 23 * t) by ring, ← htshape]
    omega
  have hnlt : n ≤ 2 * v := by dsimp [n]; omega
  have hbudget := triplingMiddle65_price (N := 32) (loss := 19) (C := 43) (d := d)
    (by omega : D ≤ 32) (by decide) (by decide) hphase hshape
  have hraw : 2 ^ 42 * n ≤ 2 ^ d * u := by
    apply le_trans (Nat.mul_le_mul_left _ hnlt)
    rwa [← mul_assoc, show (2 : ℕ) ^ 42 * 2 = 2 ^ 43 by decide]
  have hvstep : shortcutStep^[3] v = n := by
    rw [show v = 2 ^ 3 * w - 13 by omega]
    exact triplingSignedClock_replay (by decide : TriplingSignedClock 13 14 3 2) (by omega)
  have hupper : P t ↔ P n := cofactorTailOfMixed hp hW .minusSeventeen
    (a := ⟨17, 23, 1⟩) (c := ⟨62, 17, 6⟩) (L := 41) ht hunit hn (by decide)
    (by decide : TriplingSignedLanding ⟨17, 23, 1⟩ ⟨17, 12, 8⟩ 11 7)
    (by decide : TriplingSignedLanding ⟨62, 17, 6⟩ ⟨17, 12, 8⟩ 5 2)
    (by decide : TriplingSignedLanding (TriplingSignedLift.mk 62 17 6).upper ⟨1, 0, 13⟩ 17 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hraw hbelow
  apply triplingMiddle65_join hp hphase hshape
  rw [triplingMiddle65_lowLanding hD hshape, hscaled]
  exact (cofactorTailLabel hp (shortcutFork_halvings 3 w)).trans
    (hl.trans (hupper.trans (cofactorTailLabel hp hvstep).symm))

/-- A sufficient cofactor first-odd precision for each remaining high width. -/
def triplingMiddle65HighSecondaryWidth : ℕ → Option ℕ
  | 1 => some 24
  | 2 => some 20
  | 3 => some 22
  | 7 => some 26
  | 8 => some 26
  | 9 => some 20
  | 10 => some 45
  | 11 => some 20
  | _ => none

private theorem cofactorTailHighCase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {H S b v t : ℕ} (hmax : H ≤ 11) (hs : triplingMiddle65HighSecondaryWidth H = some S)
    (ht : 0 < t) (hunit : t % 3 ≠ 0)
    (hn : v + (9 * 2 ^ H + 47) = 2 ^ (H + S) * 3 ^ 2 * t)
    (hraw : 2 ^ 38 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P t ↔ P v := by
  interval_cases H <;> simp only [triplingMiddle65HighSecondaryWidth, Option.some.injEq] at hs
  all_goals try contradiction
  all_goals subst S
  · exact cofactorTailOfOne hp hW (a := ⟨65, 25, 2⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨65, 25, 2⟩ ⟨1, 0, 14⟩ 25 12)
      (by decide) (by decide) hraw hbelow
  · exact cofactorTailOfMixed hp hW .minusSeventeen
      (a := ⟨83, 22, 2⟩) (c := ⟨62, 20, 3⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨83, 22, 2⟩ ⟨17, 15, 5⟩ 7 3)
      (by decide : TriplingSignedLanding ⟨62, 20, 3⟩ ⟨17, 15, 5⟩ 5 2)
      (by decide : TriplingSignedLanding (TriplingSignedLift.mk 62 20 3).upper ⟨1, 3, 10⟩ 17 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hraw hbelow
  · exact cofactorTailOfMixed hp hW .minusFive
      (a := ⟨119, 25, 2⟩) (c := ⟨26, 22, 2⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨119, 25, 2⟩ ⟨5, 0, 15⟩ 25 13)
      (by decide : TriplingSignedLanding ⟨26, 22, 2⟩ ⟨5, 15, 5⟩ 7 3)
      (by decide : TriplingSignedLanding (TriplingSignedLift.mk 26 22 2).upper ⟨1, 11, 6⟩ 11 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hraw hbelow
  · exact cofactorTailOfMixed hp hW .minusSeventeen
      (a := ⟨1199, 33, 2⟩) (c := ⟨62, 27, 3⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨1199, 33, 2⟩ ⟨17, 0, 19⟩ 33 17)
      (by decide : TriplingSignedLanding ⟨62, 27, 3⟩ ⟨17, 22, 5⟩ 5 2)
      (by decide : TriplingSignedLanding (TriplingSignedLift.mk 62 27 3).upper ⟨1, 10, 10⟩ 17 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hraw hbelow
  · exact cofactorTailOfMixed hp hW .minusSeventeen
      (a := ⟨2351, 34, 2⟩) (c := ⟨62, 27, 3⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨2351, 34, 2⟩ ⟨17, 0, 19⟩ 34 17)
      (by decide : TriplingSignedLanding ⟨62, 27, 3⟩ ⟨17, 22, 5⟩ 5 2)
      (by decide : TriplingSignedLanding (TriplingSignedLift.mk 62 27 3).upper ⟨1, 10, 10⟩ 17 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hraw hbelow
  · exact cofactorTailOfMixed hp hW .minusSeventeen
      (a := ⟨4655, 29, 2⟩) (c := ⟨62, 18, 5⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨4655, 29, 2⟩ ⟨17, 13, 7⟩ 16 5)
      (by decide : TriplingSignedLanding ⟨62, 18, 5⟩ ⟨17, 13, 7⟩ 5 2)
      (by decide : TriplingSignedLanding (TriplingSignedLift.mk 62 18 5).upper ⟨1, 1, 12⟩ 17 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hraw hbelow
  · exact cofactorTailOfMixed hp hW .minusSeventeen
      (a := ⟨9263, 55, 2⟩) (c := ⟨62, 38, 8⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨9263, 55, 2⟩ ⟨17, 0, 31⟩ 55 29)
      (by decide : TriplingSignedLanding ⟨62, 38, 8⟩ ⟨17, 33, 10⟩ 5 2)
      (by decide : TriplingSignedLanding (TriplingSignedLift.mk 62 38 8).upper ⟨1, 21, 15⟩ 17 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hraw hbelow
  · exact cofactorTailOfOne hp hW (a := ⟨18479, 31, 2⟩) (L := 37) ht hunit hn (by decide)
      (by decide : TriplingSignedLanding ⟨18479, 31, 2⟩ ⟨1, 1, 12⟩ 30 10)
      (by decide) (by decide) hraw hbelow

/-- A long first-odd cofactor run handles each previously open high width
through the same affordable signed phase window. -/
theorem triplingAgreement_of_middle65HighSecondary {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v H S w : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hH : H ≤ 11) (hS : 1 ≤ S)
    (hs : triplingMiddle65HighSecondaryWidth H = some S)
    (hscaled : v + 47 = 2 ^ H * 3 ^ 3 * w) (hw : Odd w)
    (hdiv : 2 ^ S ∣ 3 * w + 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨t, htshape⟩ := hdiv
  obtain ⟨ht, hunit, hl⟩ := cofactorTailFirstOdd hp hS hw htshape
  have hn : v + (9 * 2 ^ H + 47) = 2 ^ (H + S) * 3 ^ 2 * t := calc
    _ = (v + 47) + 9 * 2 ^ H := by ring
    _ = 9 * 2 ^ H * (3 * w + 1) := by rw [hscaled]; ring
    _ = _ := by rw [htshape, pow_add]; ring
  have hraw := triplingMiddle65_price (N := 40) (loss := 24) (C := 38) (d := d)
    hmax (by decide) (by decide) hphase hshape
  have hupper := cofactorTailHighCase hp hW hH hs ht hunit hn hraw hbelow
  have hland : shortcutStep^[65] u = 2 ^ H * w := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (27 : ℕ))
    rw [triplingMiddle65_highLanding hD hmax hshape, hscaled, show (3 : ℕ) ^ 3 = 27 by decide]
    ring
  apply triplingMiddle65_join hp hphase hshape
  rw [hland]
  exact (cofactorTailLabel hp (shortcutFork_halvings H w)).trans (hl.trans hupper)

#print axioms triplingSignedCofactorPhaseReturn
#print axioms triplingAgreement_of_middle65LowSecondary
#print axioms triplingAgreement_of_middle65HighSecondary

end CollatzConjecture
