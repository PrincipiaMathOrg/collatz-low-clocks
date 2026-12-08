import Collatz.Ledger.TriplingClockFortySixShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

private theorem clock45Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem clock45PureFromLanding {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {E v : ℕ} (hE : 1 ≤ E) (hv : Odd v) : P (1 + 3 ^ E * v) ↔ P (3 ^ (E - 1) * v) := by
  have h := triplingRationalBridgePhase hp (X := v) (n := 0) (E := E) (i := E - 1) hv (by omega)
  simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using h

private theorem clock45WeightLower {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) (b : ℕ) :
    b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)

private theorem clock45AffinePrice {a s B b v : ℕ} (hv : Odd v) (hcoef : a + s < B)
    (hprice : B * v ≤ b) : a + s * v < b := by
  have h : a + s * v ≤ (a + s) * v := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  exact h.trans_lt ((Nat.mul_lt_mul_of_pos_right hcoef hv.pos).trans_le hprice)

/-- An even helper with these residue exclusions can be paid at its numerical price. -/
theorem triplingEvenHelper_weight_of_residues {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (he : c % 2 = 0) (h0 : c % 16 ≠ 0) (h8 : c % 16 ≠ 8)
    (h1 : c % 243 ≠ 1) (h17 : c % 243 ≠ 226) : W c = c := by
  have avoid (m n r : ℕ) (hm : n ∣ m) (hr : c % n ≠ r % n) : c % m ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c hm]
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2 2031 (by decide) (by omega),
      avoid 16 2 1 (by decide) (by omega),
      avoid 4782969 243 1 (by decide) h1, avoid 4782969 243 4782952 (by decide) h17,
      avoid 1099511627776 2 1099511627775 (by decide) (by omega),
      avoid 1099511627776 2 1099511627759 (by decide) (by omega),
      avoid 1099511627776 16 1099511627768 (by decide) h8,
      avoid 1099511627776 16 0 (by decide) h0, ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hbase (Or.inl (avoid 4 2 1 (by decide) (by omega)))
    (avoid 262144 2 194543 (by decide) (by omega))) (clock45WeightLower hW c)

/-- The two reference orbits at 2 and 17 give adjacent pure phases using one paid helper. -/
theorem triplingPositive_nextPure_fromTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i : ℕ} (hi : 3 ≤ i) (hv : Odd v)
    (hmod : (2 + 2 ^ (2 * i + 3) * v) % 9 = 1)
    (hprice : W (2 + 2 ^ (2 * i + 3) * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  have h := triplingPositive_mixedAnchorBridge hp (A := 2) (H := 2 * i + 3) (m := 0)
    (l := 1) (r := 9) (ol := 0) (or := 3) (kl := i + 1) (kr := i - 3)
    (il := i) (ir := i + 1) (el := 0) (er := 0) (by decide) hv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_zero, one_mul] using hmod) (by simpa only [pow_zero, one_mul] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, ite_true] using h

/-- The even reference 212 and its odd upper arm compare a pure phase with
the following mixed phase. -/
theorem triplingPositive_mixedNext_from212 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b v i : ℕ} (hi : 7 ≤ i) (hv : Odd v)
    (hmod : (212 + 2 ^ (2 * i + 9) * v) % 9 = 1)
    (hprice : W (212 + 2 ^ (2 * i + 9) * v) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (triplingMixedPhaseLabel v (i + 1) 1) := by
  have h := triplingPositive_mixedAnchorBridge hp (A := 212) (H := 2 * i + 9) (m := 0)
    (l := 11) (r := 22) (ol := 2) (or := 7) (kl := i - 1) (kr := i - 7)
    (il := i) (ir := i + 1) (el := 0) (er := 1) (by decide) hv (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa only [pow_zero, one_mul] using hmod) (by simpa only [pow_zero, one_mul] using hprice) hbelow
  simpa only [triplingMixedPhaseLabel, ite_true] using h

private theorem clock45AnchorPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c r : ℕ} (he : c % 2 = 0) (h0 : c % 16 ≠ 0) (h8 : c % 16 ≠ 8)
    (hr : c % 243 = r) (h1 : r ≠ 1) (h17 : r ≠ 226) (hr9 : r % 9 = 1) (hprice : c < b) :
    c % 9 = 1 ∧ W c < W b := by
  constructor
  · rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 243), hr, hr9]
  have hweight := triplingEvenHelper_weight_of_residues hW he h0 h8
    (by rw [hr]; exact h1) (by rw [hr]; exact h17)
  exact hweight.le.trans_lt (hprice.trans_le (clock45WeightLower hW b))

private theorem clock45NextPure {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hi : i = 9 ∨ i = 12) (hv : Odd v) (hr : v % 243 = 136)
    (hraw : 2 ^ 30 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  let c := 2 + 2 ^ (2 * i + 3) * v
  have hc : c % 243 = (if i = 9 then 172 else 190) := by
    rcases hi with rfl | rfl <;> dsimp [c] <;> omega
  have h16 : c % 16 = 2 := by rcases hi with rfl | rfl <;> dsimp [c] <;> omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hcoef : 2 + 2 ^ (2 * i + 3) < 2 ^ 30 := by rcases hi with rfl | rfl <;> decide
  obtain ⟨hc9, hprice⟩ := clock45AnchorPrice hW he (by omega) (by omega) hc
    (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
    (by rcases hi with rfl | rfl <;> decide) (clock45AffinePrice hv hcoef hraw)
  exact triplingPositive_nextPure_fromTwo hp (by omega) hv hc9 hprice hbelow

private theorem clock45MixedNext {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hi : i = 7 ∨ i = 10) (hv : Odd v) (hr : v % 243 = 136)
    (hraw : 2 ^ 30 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (triplingMixedPhaseLabel v (i + 1) 1) := by
  let c := 212 + 2 ^ (2 * i + 9) * v
  have hc : c % 243 = (if i = 7 then 163 else 235) := by
    rcases hi with rfl | rfl <;> dsimp [c] <;> omega
  have h16 : c % 16 = 4 := by rcases hi with rfl | rfl <;> dsimp [c] <;> omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hcoef : 212 + 2 ^ (2 * i + 9) < 2 ^ 30 := by rcases hi with rfl | rfl <;> decide
  obtain ⟨hc9, hprice⟩ := clock45AnchorPrice hW he (by omega) (by omega) hc
    (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
    (by rcases hi with rfl | rfl <;> decide) (clock45AffinePrice hv hcoef hraw)
  exact triplingPositive_mixedNext_from212 hp (by omega) hv hc9 hprice hbelow

private theorem clock45NextFromMixed {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hi : 8 ≤ i) (hmax : i ≤ 12) (hv : Odd v)
    (hprice : 2 ^ 29 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i 1) ↔ P (3 ^ (i + 1) * v) := by
  have hcoef : 19 + 2 ^ 14 * 3 ^ (i - 4) < 2 ^ 29 := by interval_cases i <;> decide
  apply triplingPositive_nextFromMixedOfPrice hp hW hi hv _ hbelow
  rw [← mul_assoc]
  exact clock45AffinePrice hv hcoef hprice

private theorem clock45ProxyNext {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v i : ℕ} (hi : i = 11 ∨ i = 12) (hv : Odd v) (hr : v % 9 = 1)
    (hprice : 2 ^ 29 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ i * v) ↔ P (3 ^ (i + 1) * v) := by
  let c := triplingPositiveMixedProxy i v
  have hm : c % 81 = (if i = 11 then 19 else 37) := by
    rcases hi with rfl | rfl <;> dsimp [c, triplingPositiveMixedProxy] <;> omega
  have hc9 : c % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), hm]
    rcases hi with rfl | rfl <;> decide
  have hcharge (r : ℕ) (h : c % 81 ≠ r % 81) : c % 243 ≠ r := by
    intro he
    apply h
    rw [← he, Nat.mod_mod_of_dvd c (by decide : 81 ∣ 243)]
  have h1 := hcharge 1 (by rw [hm]; rcases hi with rfl | rfl <;> decide)
  have h17 := hcharge 226 (by rw [hm]; rcases hi with rfl | rfl <;> decide)
  have hcost : c < b := by
    dsimp only [c, triplingPositiveMixedProxy]
    rw [← mul_assoc]
    exact clock45AffinePrice hv (by rcases hi with rfl | rfl <;> decide) hprice
  have hleft := triplingPositive_mixedEndpoint_ofProxyResidue hp hW (by omega : 9 ≤ i)
    hv hc9 h1 h17 hcost hbelow
  exact hleft.trans (clock45NextFromMixed hp hW (by omega : 8 ≤ i) (by omega) hv hprice hbelow)

private def clock45ProtectedPrice (entry j : ℕ) : ℕ :=
  max (triplingPositiveBeforePurePrice entry) (triplingPositiveMixedProxy (max 13 j) 1 + 1)

private theorem clock45ProtectedFinish {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j entry : ℕ} (hj : 13 ≤ j) (hv : Odd v) (hprice : clock45ProtectedPrice entry j * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 ^ 13 * v) ↔ P (3 ^ j * v) := by
  have hcoef : triplingPositiveMixedProxy (max 13 j) 1 < clock45ProtectedPrice entry j :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hc : triplingPositiveMixedProxy (max 13 j) v < b := by
    unfold triplingPositiveMixedProxy at hcoef ⊢
    rw [mul_one] at hcoef
    rw [← mul_assoc]
    exact clock45AffinePrice hv hcoef hprice
  exact triplingPositive_protectedPhaseWindow hp hW (by decide : 13 ≤ 13) hj
    (by decide : (0 : ℕ) ≤ 1) (by decide : (0 : ℕ) ≤ 1) hv hc hbelow

private theorem clock45FromEleven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : 13 ≤ j) (hv : Odd v) (hunit : v % 3 ≠ 0) (hr : v % 9 = 1)
    (hprice : clock45ProtectedPrice 11 j * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ j * v) := by
  have hentry : triplingPositiveBeforePurePrice 11 * v ≤ b :=
    (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hp29 : 2 ^ 29 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ triplingPositiveBeforePurePrice 11)).trans hentry
  exact (triplingAgreement_of_mixedEntryBeforePure hp hW (p := 11) (by decide) hv hunit hentry hbelow).trans
    ((clock45ProxyNext hp hW (i := 11) (Or.inl rfl) hv hr hp29 hbelow).trans
      ((clock45ProxyNext hp hW (i := 12) (Or.inr rfl) hv hr hp29 hbelow).trans
        (clock45ProtectedFinish hp hW hj hv hprice hbelow)))

private theorem clock45FromNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v j : ℕ} (hj : 12 ≤ j) (hv : Odd v) (hunit : v % 3 ≠ 0) (hr : v % 243 = 136)
    (hprice : clock45ProtectedPrice 9 j * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ j * v) := by
  have hentry : triplingPositiveBeforePurePrice 9 * v ≤ b :=
    (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hp30 : 2 ^ 30 * v ≤ b :=
    (Nat.mul_le_mul_right v (by decide : 2 ^ 30 ≤ triplingPositiveBeforePurePrice 9)).trans hentry
  have hp29 := (Nat.mul_le_mul_right v (by decide : 2 ^ 29 ≤ 2 ^ 30)).trans hp30
  have hstart := triplingAgreement_of_mixedEntryBeforePure hp hW (p := 9) (by decide) hv hunit hentry hbelow
  have h12 := hstart.trans ((clock45NextPure hp hW (Or.inl rfl) hv hr hp30 hbelow).trans
    ((clock45MixedNext hp hW (Or.inr rfl) hv hr hp30 hbelow).trans
      (clock45NextFromMixed hp hW (i := 11) (by decide) (by decide) hv hp29 hbelow)))
  by_cases he : j = 12
  · rwa [he]
  exact h12.trans ((clock45NextPure hp hW (Or.inr rfl) hv hr hp30 hbelow).trans
    (clock45ProtectedFinish hp hW (by omega) hv hprice hbelow))

private def clock45PositiveFamily (a A price : ℕ) : TriplingAffineCofactorFamily :=
  ⟨486, 379, price, 1, 0, a, A⟩

private theorem clock45NineChecked :
    (⟨0, 0, [⟨1164294, 11, 0, 4, true, 0, 10, true⟩, ⟨1164483, 11, 0, 3, true, 6, 6, true⟩,
      ⟨582258, 10, 0, 1, false, 6, 5, true⟩, ⟨4657608, 13, 0, 3, false, 9, 12, true⟩], (13, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock45PositiveFamily 9 0 (2 ^ 30)) = true := by decide

private theorem clock45MixedOneChecked :
    (⟨0, 0, [⟨1164294, 11, 0, 4, true, 1, 11, true⟩,
      ⟨9315972, 14, 0, 4, false, 11, 14, true⟩], (14, 1)⟩ :
      TriplingAffineCofactorChart).checked (clock45PositiveFamily 27 2 (2 ^ 29)) = true := by decide

private theorem clock45NineWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hr : v % 486 = 379) (hz : 4 < z)
    (hentry : 2 ^ 30 * v ≤ b) (hcap : (1048576 * triplingPositiveSmallPhaseBase 1 (z - 1) + 1) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hnine : P v ↔ P (9 * v) := by
    simpa only [clock45PositiveFamily, one_mul, add_zero] using
      triplingAgreement_of_affineCofactorChart hp hW clock45NineChecked hr (Nat.mod_one _).symm hentry hbelow
  have hbase : triplingPositiveSmallPhaseBase v (z - 1) ≤ triplingPositiveSmallPhaseBase 1 (z - 1) * v := by
    unfold triplingPositiveSmallPhaseBase
    rw [mul_one, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add hv.pos le_rfl
  have hcost : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < W b := calc
    _ ≤ 1048576 * (triplingPositiveSmallPhaseBase 1 (z - 1) * v) := Nat.mul_le_mul_left _ hbase
    _ < b := by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hv.pos).trans_le hcap
    _ ≤ W b := clock45WeightLower hW b
  exact hnine.trans (triplingPositive_smallPhaseCapWindow hp hW.2.1 hv (a := 4) (by decide) hz hcost hbelow)

private def clock45LateBudget : EarlySignedAffine := ⟨2 ^ 26 * 379, 2 ^ 26 * 13122⟩
private def clock45LateStart : EarlySignedAffine := ⟨379, 13122⟩
private def clock45LateFraction (R k : ℕ) : EarlySignedAffine := ⟨(R + 379) / 3 ^ k, 13122 / 3 ^ k⟩

private theorem clock45PlusSeventeenChecked :
    earlySignedCheck clock45LateBudget (clock45LateFraction 17 2) 0 (7, 1) clock45LateStart
      [⟨253, 2, 1, 0, true, 1, 2, true⟩, ⟨2700, 7, 0, 3, true, 2, 7, true⟩] = true := by decide

private theorem clock45PlusTwoChecked :
    earlySignedCheck clock45LateBudget (clock45LateFraction 2 1) 0 (13, 1) clock45LateStart
      [⟨253, 2, 1, 0, true, 1, 2, true⟩, ⟨172854, 13, 0, 4, true, 2, 13, true⟩] = true := by decide

private theorem clock45PlusSixteenChecked :
    earlySignedCheck clock45LateBudget (clock45LateFraction 16 0) 0 (11, 1) clock45LateStart
      [⟨43092, 11, 0, 4, true, 1, 11, true⟩, ⟨44550, 11, 0, 4, true, 11, 11, true⟩] = true := by decide

private theorem clock45LateCompare {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v R k : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep} (hk : k ≤ 2)
    (hchecked : earlySignedCheck clock45LateBudget (clock45LateFraction R k) 0 finish clock45LateStart path = true)
    (hr : v % 13122 = 379) (hprice : 2 ^ 26 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((R + v) / 3 ^ k) := by
  let j := v / 13122
  have hv : v = 379 + 13122 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hraw : clock45LateBudget.value j ≤ b := by
    change 2 ^ 26 * 379 + (2 ^ 26 * 13122) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hprice
  have hcmp := earlySignedCheck_sound hp hW hchecked j hraw hbelow
  change P (379 + 13122 * j) ↔ P ((R + 379) / 3 ^ k + (13122 / 3 ^ k) * j) at hcmp
  have he : (R + 379) / 3 ^ k + (13122 / 3 ^ k) * j = (R + v) / 3 ^ k := by
    rw [hv]
    interval_cases k <;> norm_num <;> omega
  rwa [← hv, he] at hcmp

def triplingClockFortyFiveShallowOffset (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 17 else
    if D = 23 ∨ D = 24 then 2 else
      if D = 25 then 16 else 1 + (45 - triplingUpperHalvingClock D) % 2

def triplingClockFortyFiveShallowExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 0 else
    triplingUpperHalvingExcess D + (45 - triplingUpperHalvingClock D + 1) / 2

private def clock45DenominatorExponent (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 then 2 else if D = 23 ∨ D = 24 then 1 else 0

def triplingClockFortyFiveShallowDivisor (D : ℕ) : ℕ := 3 ^ clock45DenominatorExponent D

private def clock45Index (D : ℕ) : ℕ :=
  triplingPositiveLandingPhaseIndex (triplingClockFortyFiveShallowOffset D)
    (triplingClockFortyFiveShallowExponent D)

private def clock45WindowPrice (D entry : ℕ) : ℕ :=
  max entry (1048576 * triplingPositiveSmallPhaseBase 1 (clock45Index D - 1) + 1)

def triplingClockFortyFiveShallowPrice (D : ℕ) : ℕ :=
  if D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25 then 2 ^ 26 else
    if D = 22 then 2 ^ 29 else
      if D = 14 then 2 ^ 33 else
        if D ≤ 7 then clock45ProtectedPrice 11 (clock45Index D / 2) else
          if D ≤ 10 then clock45ProtectedPrice 9 (clock45Index D / 2) else
            if D ≤ 15 then clock45WindowPrice D (2 ^ 33) else clock45WindowPrice D (2 ^ 30)

private theorem clock45Reference : ∀ D : Fin 26, 2 ≤ D.val →
    clock45DenominatorExponent D.val ≤ D.val ∧
      TriplingScaledClockReplay D.val 45 (clock45DenominatorExponent D.val)
        (triplingClockFortyFiveShallowExponent D.val) (triplingClockFortyFiveShallowOffset D.val) 1 := by decide

theorem triplingClockFortyFiveShallowLanding {D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hshape : 3 ^ D * u = 1 + 2 ^ 45 * v) :
    shortcutStep^[45] u = (triplingClockFortyFiveShallowOffset D +
      3 ^ triplingClockFortyFiveShallowExponent D * v) / triplingClockFortyFiveShallowDivisor D := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (45 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  obtain ⟨hk, hland, hodds⟩ := clock45Reference ⟨D, by omega⟩ hmin
  have h := triplingRationalReplay_scaled hk hx hland hodds
  rw [triplingClockFortyFiveShallowDivisor, ← h, Nat.mul_div_cancel_left _ (by positivity)]

private theorem clock45BudgetCheck : ∀ D : Fin 26, 2 ≤ D.val →
    3 ^ D.val * triplingClockFortyFiveShallowPrice D.val ≤ 2 ^ (D.val - 3 + 45) := by decide

private theorem clock45ShallowPrice {d D u v : ℕ} (hmin : 2 ≤ D) (hmax : D ≤ 25)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 45 * v) :
    triplingClockFortyFiveShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock45BudgetCheck ⟨D, by omega⟩ hmin
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by omega : D - 3 + 45 ≤ d + 45))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 45) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock45HighPhases : ∀ D : Fin 11, 2 ≤ D.val →
    triplingClockFortyFiveShallowOffset D.val = 1 ∧ 12 ≤ triplingClockFortyFiveShallowExponent D.val - 1 ∧
      (D.val ≤ 7 → 13 ≤ triplingClockFortyFiveShallowExponent D.val - 1) := by decide

private theorem clock45EarlyMiddle : ∀ D : Fin 16,
    11 ≤ D.val → D.val ≠ 14 →
    triplingClockFortyFiveShallowOffset D.val = 1 ∧ 4 ≤ clock45Index D.val := by decide

private theorem clock45LateMiddle {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 16 ≤ D) (hhi : D ≤ 19) (hv : Odd v) (hr : v % 486 = 379)
    (hprice : clock45WindowPrice D (2 ^ 30) * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (triplingClockFortyFiveShallowOffset D + 3 ^ triplingClockFortyFiveShallowExponent D * v) := by
  have hz : 4 < clock45Index D := by interval_cases D <;> decide
  have hp1 : 2 ^ 30 * v ≤ b := (Nat.mul_le_mul_right v (le_max_left _ _)).trans hprice
  have hp2 : (1048576 * triplingPositiveSmallPhaseBase 1 (clock45Index D - 1) + 1) * v ≤ b :=
    (Nat.mul_le_mul_right v (le_max_right _ _)).trans hprice
  have h := clock45NineWindow hp hW hv hr hz hp1 hp2 hbelow
  interval_cases D
  · exact h.trans (clock45PureFromLanding hp (E := 6) (by decide) hv).symm
  · exact h.trans (clock45PureFromLanding hp (E := 6) (by decide) hv).symm
  · exact h.trans (clock45PureFromLanding hp (E := 7) (by decide) hv).symm
  · exact h

private theorem clock45Comparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v D : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 25) (hv : Odd v) (hres : v % 9 = 1)
    (hprec : 8 ≤ D → v % 243 = 136) (hshort : 16 ≤ D → v % 486 = 379)
    (hwide : 20 ≤ D → v % 13122 = 379)
    (hbudget : triplingClockFortyFiveShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P ((triplingClockFortyFiveShallowOffset D + 3 ^ triplingClockFortyFiveShallowExponent D * v) /
      triplingClockFortyFiveShallowDivisor D) := by
  by_cases hlate : D = 20 ∨ D = 21 ∨ D = 23 ∨ D = 24 ∨ D = 25
  · have hprice : 2 ^ 26 * v ≤ b := by
      simpa only [triplingClockFortyFiveShallowPrice, ite_eq_left hlate] using hbudget
    have hres' := hwide (by omega)
    have h17 := clock45LateCompare hp hW (by decide) clock45PlusSeventeenChecked hres' hprice hbelow
    have h2 := clock45LateCompare hp hW (by decide) clock45PlusTwoChecked hres' hprice hbelow
    have h16 := clock45LateCompare hp hW (by decide) clock45PlusSixteenChecked hres' hprice hbelow
    rcases hlate with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [triplingClockFortyFiveShallowOffset, triplingClockFortyFiveShallowExponent,
        triplingClockFortyFiveShallowDivisor, clock45DenominatorExponent] at h17 h2 h16 ⊢ <;> assumption
  have hn1 : ¬ (D = 20 ∨ D = 21) := by tauto
  have hn2 : ¬ (D = 23 ∨ D = 24) := by tauto
  simp only [triplingClockFortyFiveShallowDivisor, clock45DenominatorExponent, ite_eq_right hn1,
    ite_eq_right hn2, pow_zero, Nat.div_one]
  by_cases h22 : D = 22
  · subst D
    norm_num [triplingClockFortyFiveShallowOffset, triplingClockFortyFiveShallowExponent,
      triplingUpperHalvingClock, triplingUpperHalvingExcess]
    simpa only [clock45PositiveFamily, one_mul, add_zero, Nat.add_comm] using
      triplingAgreement_of_affineCofactorChart hp hW clock45MixedOneChecked
        (hshort (by decide)) (Nat.mod_one _).symm hbudget hbelow
  have hunit : v % 3 ≠ 0 := by rw [← Nat.mod_mod_of_dvd v (by decide : 3 ∣ 9), hres]; decide
  by_cases h14 : D = 14
  · subst D
    have hstart := triplingAgreement_of_pricedPositiveLanding hp hW (R := 1) (E := 8) (price := 2 ^ 33)
      hv hunit (Or.inl rfl) (by decide) (by decide) (by decide) hbudget hbelow
    have h30 : 2 ^ 30 * v ≤ b :=
      (Nat.mul_le_mul_right v (by decide : 2 ^ 30 ≤ 2 ^ 33)).trans hbudget
    exact hstart.trans ((clock45PureFromLanding hp (E := 8) (by decide) hv).trans
      (clock45MixedNext hp hW (Or.inl rfl) hv (hprec (by decide)) h30 hbelow))
  by_cases hhigh : D ≤ 10
  · obtain ⟨hR, hE, hearly⟩ := clock45HighPhases ⟨D, by omega⟩ hlo
    change triplingClockFortyFiveShallowOffset D = 1 at hR
    change 12 ≤ triplingClockFortyFiveShallowExponent D - 1 at hE
    let E := triplingClockFortyFiveShallowExponent D
    have hi : clock45Index D / 2 = E - 1 := by
      simp only [clock45Index, triplingPositiveLandingPhaseIndex, hR, ite_true, E]
      omega
    have hlanding := clock45PureFromLanding hp (E := E) (by omega) hv
    rw [hR]
    by_cases h7 : D ≤ 7
    · have hj : 13 ≤ E - 1 := hearly h7
      have hprice : clock45ProtectedPrice 11 (E - 1) * v ≤ b := by
        rw [← hi]
        simpa only [triplingClockFortyFiveShallowPrice, ite_eq_right hlate, ite_eq_right h22,
          ite_eq_right h14, ite_eq_left h7] using hbudget
      exact (clock45FromEleven hp hW hj hv hunit hres hprice hbelow).trans hlanding.symm
    · have hprice : clock45ProtectedPrice 9 (E - 1) * v ≤ b := by
        rw [← hi]
        simpa only [triplingClockFortyFiveShallowPrice, ite_eq_right hlate, ite_eq_right h22,
          ite_eq_right h14, ite_eq_right h7, ite_eq_left hhigh] using hbudget
      exact (clock45FromNine hp hW hE hv hunit (hprec (by omega)) hprice hbelow).trans hlanding.symm
  have h7 : ¬ D ≤ 7 := by omega
  by_cases h15 : D ≤ 15
  · have h11 : 11 ≤ D := by omega
    obtain ⟨hR, hz⟩ := clock45EarlyMiddle ⟨D, by omega⟩ h11 h14
    have hprice : clock45WindowPrice D (2 ^ 33) * v ≤ b := by
      simpa only [triplingClockFortyFiveShallowPrice, ite_eq_right hlate, ite_eq_right h22,
        ite_eq_right h14, ite_eq_right h7, ite_eq_right hhigh, ite_eq_left h15] using hbudget
    exact triplingAgreement_of_pricedPositiveLanding hp hW hv hunit (Or.inl hR) hz
      (le_max_left _ _) ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) hprice hbelow
  have hprice : clock45WindowPrice D (2 ^ 30) * v ≤ b := by
    simpa only [triplingClockFortyFiveShallowPrice, ite_eq_right hlate, ite_eq_right h22,
      ite_eq_right h14, ite_eq_right h7, ite_eq_right hhigh, ite_eq_right h15] using hbudget
  exact clock45LateMiddle hp hW (by omega) (by omega) hv (hshort (by omega)) hprice hbelow

theorem triplingAgreement_of_clockFortyFiveShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hDlo : 2 ≤ D) (hDhi : D ≤ 25) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 45 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 45 * v by positivity)) hshape
  have hres18 : v % 18 = 1 :=
    triplingUpperCofactorResidue (m := 2) (r := 1) hDlo (by decide) hshape hv (by decide)
  have hres : v % 9 = 1 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), hres18]
  have hprec (h : 8 ≤ D) : v % 243 = 136 := by
    have hs : v % 486 = 379 :=
      triplingUpperCofactorResidue (m := 5) (r := 379) (by omega) (by decide) hshape hv (by decide)
    rw [← Nat.mod_mod_of_dvd v (by decide : 243 ∣ 486), hs]
  have hshort (h : 16 ≤ D) : v % 486 = 379 :=
    triplingUpperCofactorResidue (m := 5) (r := 379) (by omega) (by decide) hshape hv (by decide)
  have hwide (h : 20 ≤ D) : v % 13122 = 379 :=
    triplingUpperCofactorResidue (m := 8) (r := 379) (by omega) (by decide) hshape hv (by decide)
  have hl := (clock45Label hp (shortcutFork_halvings d u)).trans
    (clock45Label hp (triplingClockFortyFiveShallowLanding hDlo hDhi hshape))
  have hh := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 45) hphase hshape
  have hcmp := clock45Comparison hp hW hDlo hDhi hv hres hprec hshort hwide
    (clock45ShallowPrice hDlo hDhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans hh.symm)

#print axioms triplingEvenHelper_weight_of_residues
#print axioms triplingPositive_nextPure_fromTwo
#print axioms triplingPositive_mixedNext_from212
#print axioms triplingClockFortyFiveShallowLanding
#print axioms triplingAgreement_of_clockFortyFiveShallow

end CollatzConjecture
