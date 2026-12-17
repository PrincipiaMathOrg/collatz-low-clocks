import Collatz.Community.Ledger.BandCeiling

namespace CollatzConjecture.RetainedSourceClockReceipts

open Function TriplingMersenneSupport TriplingOneFamilySparseRequests
open TriplingForwardBandResidual BandCeiling

/-- An inverse receipt from an endpoint of the old finite tests. -/
def InverseReceipt (B y : ℕ) : Prop :=
  (∃ j ≤ B.log2 + 1, shortcutStep^[j] y = B ∨ shortcutStep^[j] y = 9 * B - 1) ∨
  ∃ d ≤ (B + 1).log2, ∃ h ≤ (B + 1).log2, ∃ u ≤ y + 1,
    y + 1 = 2^h * u ∧ (3^h * u = 2^d * B + 1 ∨ 3^h * u = 2^d * (6 * B - 1) + 1)

/-- A donor that could be affordable at a paper parent while its next unit
would be too large for the induction on the invoking source. -/
def NeedsRetention (y : ℕ) : Prop :=
  ∃ B < 196609 * shortcutStep y,
    196609 * y ≤ B ∧ B % 144 = 10 ∧ InverseReceipt B y

instance (B y : ℕ) : Decidable (InverseReceipt B y) := by
  unfold InverseReceipt
  infer_instance

instance (y : ℕ) : Decidable (NeedsRetention y) := by
  unfold NeedsRetention
  infer_instance

private theorem step_pos (y : ℕ) (py : 0 < y) : 0 < shortcutStep y := by
  unfold shortcutStep
  split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

private theorem odd_step_unit (y : ℕ) (ho : ¬Even y) : shortcutStep y % 3 ≠ 0 := by
  rw [shortcutStep, ite_eq_right ho]
  rw [Nat.even_iff] at ho
  omega

private theorem step_unit (y : ℕ) (hy : y % 3 ≠ 0) : shortcutStep y % 3 ≠ 0 := by
  unfold shortcutStep
  split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

private theorem iterate_unit (j y : ℕ) (hy : y % 3 ≠ 0) :
    (shortcutStep^[j] y) % 3 ≠ 0 := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    rw [iterate_succ_apply']
    exact step_unit _ ih

/-- Throughout the retained-source induction these hypotheses suffice
to replace an old receipt at its unchanged numerical fee. -/
theorem label_of_inverse {P keep : ℕ → Prop}
    (hp : ∀ y, P y ↔ P (shortcutStep y))
    (units : ∀ y, y % 3 ≠ 0 → keep y) (evens : ∀ y, Even y → keep y)
    (guard : ∀ y, NeedsRetention y → keep y) {x B y : ℕ}
    (earlier : ∀ z, 0 < z → z < x → keep z → (P z ↔ P 1))
    (row : B % 144 = 10) (price : B < 196609 * x)
    (py : 0 < y) (fee : 196609 * y ≤ B) (receipt : InverseReceipt B y) :
    P y ↔ P 1 := by
  by_cases kept : keep y
  · exact earlier y py (by omega) kept
  have up : shortcutStep y < x := by
    by_contra high
    exact kept (guard y ⟨B, by omega, fee, row, receipt⟩)
  exact (hp y).trans (earlier _ (step_pos y py) up
    (units _ (odd_step_unit y (fun h => kept (evens y h)))))

theorem comparison_of_clock_paid {P keep : ℕ → Prop}
    (hp : ∀ y, P y ↔ P (shortcutStep y))
    (units : ∀ y, y % 3 ≠ 0 → keep y) {x B : ℕ}
    (earlier : ∀ z, 0 < z → z < x → keep z → (P z ↔ P 1))
    (row : B % 144 = 10) (price : B < 196609 * x)
    (lo : Pays B B) (hi : Pays B (9 * B - 1)) :
    Q P B := by
  have pay (z : ℕ) (hz : z % 3 ≠ 0) (h : Pays B z) : P z ↔ P 1 := by
    obtain ⟨j, pos, fee⟩ := h
    exact (TriplingR3NativeAdapter.labels hp j z).trans
      (earlier _ pos (by omega) (units _ (iterate_unit j z hz)))
  exact (pay B (by omega) lo).trans (pay (9 * B - 1) (by omega) hi).symm

/-- The square height test's forward payments already fit the square clock. -/
theorem bandPair_clockPair {B : ℕ} (h : bandPair B = true) :
    ClockPair (fun B => B^2) B := by
  have one (z : ℕ) (hit : forwardBand B (B^2) z = true) : ClockPays (B^2) B z := by
    obtain ⟨j, le, _cap, pos, fee⟩ := (bandSearch_iff B (B^2) shortcutStep (B^2) z).mp hit
    exact ⟨j, le, pos, fee⟩
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨one B lo, one (9*B-1) hi⟩

theorem clockResidual_iff_residual4 (B : ℕ) :
    ClockResidual B ↔
      TriplingFullHorizonResidual.Residual4 B ∧ ¬ ClockPair (fun B => B^2) B := by
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨old, miss⟩
    refine ⟨⟨old, ?_⟩, miss⟩
    cases h : bandPair B
    · rfl
    · exact False.elim (miss (bandPair_clockPair h))

/-- Old pure odd banks cannot use a donor with v₂(y+1)=3. -/
theorem no_bank_of_seven {B y d h u : ℕ}
    (mod16 : y % 16 = 7) (_py : 0 < y) (fee : 196609*y ≤ B)
    (dy : y + 1 = 2^h * u) :
    ¬ (3^h * u = 2^d * B + 1 ∨ 3^h * u = 2^d * (6 * B - 1) + 1) := by
  have hsmall : h ≤ 3 := by
    by_contra big
    obtain ⟨w, hw⟩ : 16 ∣ (2:ℕ)^h := Nat.pow_dvd_pow 2 (by omega : 4 ≤ h)
    rw [hw, Nat.mul_assoc] at dy
    omega
  have mul3 : 3^h * u ≤ 27 * (y+1) := by
    have dp : 1 ≤ (2:ℕ)^h := Nat.succ_le_of_lt (by positivity)
    have uy : u ≤ y+1 := by
      rw [dy]
      conv_lhs => rw [← one_mul u]
      exact Nat.mul_le_mul_right u dp
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hsmall) uy
  have price : 27 * (y+1) < B+1 := by omega
  have dpos : 1 ≤ (2:ℕ)^d := Nat.succ_le_of_lt (by positivity)
  have lo : B ≤ 2^d * B := by
    conv_lhs => rw [← one_mul B]
    exact Nat.mul_le_mul_right B dpos
  have hi : B ≤ 2^d * (6*B-1) := by
    calc
      B ≤ 6*B-1 := by omega
      _ ≤ _ := by
        conv_lhs => rw [← one_mul (6*B-1)]
        exact Nat.mul_le_mul_right _ dpos
  intro eq
  rcases eq with eq | eq <;> omega

/-- Rejecting the clock residual supplies the comparison in the original
source context, with the inverse receipts handled separately. -/
theorem comparison_of_outside_clock {P keep : ℕ → Prop}
    (hp : ∀ y, P y ↔ P (shortcutStep y))
    (units : ∀ y, y % 3 ≠ 0 → keep y) (evens : ∀ y, Even y → keep y)
    (guard : ∀ y, NeedsRetention y → keep y) (H : ℕ → ℕ) {x B : ℕ}
    (earlier : ∀ z, 0 < z → z < x → keep z → (P z ↔ P 1))
    (row : B % 144 = 10) (price : B < 196609 * x)
    (outside : ¬ ClockResidualH H B) :
    Q P B := by
  have forward (z : ℕ) (unit : z % 3 ≠ 0) (paid : Pays B z) : P z ↔ P 1 := by
    obtain ⟨j, pos, fee⟩ := paid
    exact (TriplingR3NativeAdapter.labels hp j z).trans
      (earlier _ pos (by omega) (units _ (iterate_unit j z unit)))
  have fromCheck (z : ℕ) (unit : z % 3 ≠ 0)
      (paid : ResistantTwoBlockNative.forwardCheck B z = true) : P z ↔ P 1 := by
    obtain ⟨j, _, pos, fee⟩ := (ResistantTwoBlockNative.forwardCheck_true B z).mp paid
    exact forward z unit ⟨j, pos, fee⟩
  have fromSearch (z : ℕ) (shape : z = B ∨ z = 9 * B - 1) {t : ℕ}
      (within : t ≤ B.log2 + 1) (hit : TriplingShortAncestorResidual.search B t z = true) :
      P z ↔ P 1 := by
    obtain ⟨y, j, pos, fee, clock, eq⟩ := (TriplingShortAncestorResidual.search_iff ..).mp hit
    have receipt : InverseReceipt B y := by
      refine Or.inl ⟨j, clock.trans within, ?_⟩
      rwa [eq]
    have ly := label_of_inverse hp units evens guard earlier row price pos fee receipt
    have label := TriplingR3NativeAdapter.labels hp j y
    rw [eq] at label
    exact label.symm.trans ly
  have fromBank (z : ℕ) (shape : z = B ∨ z = 6 * B - 1)
      (hit : TriplingExactWordDecision.bank B z = true) : P z ↔ P 1 := by
    have size : B ≤ z := by rcases shape with lo | hi <;> omega
    have bought := (TriplingExactWordDecision.bank_iff size).mp hit
    obtain ⟨d, h, u, y, up, yp, dy, ter, fee⟩ := bought
    obtain ⟨dh, hbound⟩ := TriplingExactWordDecision.bounds size up yp dy ter fee
    have uy : u ≤ y + 1 := by
      rw [dy]
      conv_lhs => rw [← one_mul u]
      exact Nat.mul_le_mul_right u (Nat.succ_le_of_lt (by positivity))
    have receipt : InverseReceipt B y := by
      refine Or.inr ⟨d, by omega, h, hbound, u, uy, dy, ?_⟩
      rcases shape with rfl | rfl
      · exact Or.inl ter
      · exact Or.inr ter
    have ly := label_of_inverse hp units evens guard earlier row price yp fee receipt
    -- The exported orbit lemma hides the endpoint, so replay its two blocks at y.
    have run := (ResistantTwoBlockNative.Price.odd_run_exact h u up).2
    have yi : y = 2^h * u - 1 := by omega
    rw [← yi, ter, Nat.add_sub_cancel] at run
    have halves (k : ℕ) : shortcutStep^[k] (2^k*z) = z := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, iterate_succ_apply, show 2^k*2*z = 2*(2^k*z) by ring]
        simpa [shortcutStep] using ih
    have atZ : shortcutStep^[d+h] y = z := by
      rw [iterate_add_apply, run, halves]
    have label := TriplingR3NativeAdapter.labels hp (d+h) y
    rw [atZ] at label
    exact label.symm.trans ly
  have lu : B % 3 ≠ 0 := by omega
  have uu : (9*B-1) % 3 ≠ 0 := by omega
  have bankUpper (hit : TriplingExactWordDecision.bank B (6*B-1) = true) :
      P (9*B-1) ↔ P 1 := by
    have atUpper : shortcutStep (6*B-1) = 9*B-1 := by
      unfold shortcutStep
      split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
    have eq := hp (6*B-1)
    rw [atUpper] at eq
    exact eq.symm.trans (fromBank _ (Or.inr rfl) hit)
  by_cases band : ResidualBand B
  · have pair : ClockPair H B := by
      by_contra miss
      exact outside ⟨band, miss⟩
    exact comparison_of_clock_paid hp units earlier row price
      (clockPays_pays pair.1) (clockPays_pays pair.2)
  by_cases residual4 : TriplingFullHorizonResidual.Residual4 B
  · have pair : bandPair B = true := by
      cases flag : bandPair B
      · exact False.elim (band ⟨residual4, flag⟩)
      · rfl
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp pair
    exact comparison_of_clock_paid hp units earlier row price
      (forwardBand_pays lo) (forwardBand_pays hi)
  let k := B / 144
  have shape : B = 10 + 144*k := by dsimp [k]; omega
  have accept : TriplingFullHorizonResidual.test4 k = true := by
    cases flag : TriplingFullHorizonResidual.test4 k
    · exact False.elim (residual4 flag)
    · rfl
  obtain previous | full := Bool.or_eq_true_iff.mp accept
  · obtain extended | short := Bool.or_eq_true_iff.mp previous
    · obtain improved | mix := Bool.or_eq_true_iff.mp extended
      · unfold TriplingExactWordDecision.improved at improved
        rw [← shape] at improved
        obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp improved
        have low : P B ↔ P 1 := (Bool.or_eq_true_iff.mp lo).elim
          (fromCheck B lu) (fromBank B (Or.inl rfl))
        have high : P (9*B-1) ↔ P 1 := (Bool.or_eq_true_iff.mp hi).elim
          (fromCheck _ uu) bankUpper
        exact low.trans high.symm
      · change (ResistantTwoBlockNative.forwardCheck (10+144*k) (10+144*k) &&
          TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1)) = true at mix
        rw [← shape] at mix
        obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp mix
        rw [← TriplingShortAncestorResidual.reverse_search_eq] at hi
        exact (fromCheck _ lu lo).trans
          (fromSearch _ (Or.inr rfl) (le_refl _) hi).symm
    · unfold TriplingSymmetricResidual.pairSearch at short
      rw [← shape] at short
      obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp short
      have le : TriplingSymmetricResidual.clock B ≤ B.log2+1 := min_le_left _ _
      exact (fromSearch _ (Or.inl rfl) le lo).trans (fromSearch _ (Or.inr rfl) le hi).symm
  · unfold TriplingFullHorizonResidual.fullPair at full
    rw [← shape] at full
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp full
    exact (fromSearch _ (Or.inl rfl) (le_refl _) lo).trans
      (fromSearch _ (Or.inr rfl) (le_refl _) hi).symm

private theorem iterate_double_bound (i n : ℕ) : shortcutStep^[i] n ≤ 2^i * n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have one (x : ℕ) : shortcutStep x ≤ 2*x := by
      unfold shortcutStep
      split <;> omega
    rw [iterate_succ_apply']
    exact (one _).trans (by
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_left 2 ih)

set_option maxHeartbeats 0 in
/-- The lower quadratic-band receipt on the dyadic class of the deleted
forced-odd family. The clock and wallet are both the original ones. -/
theorem lower_band_receipt97 (t : ℕ) (phase : 2^84 ∣ 94530+14348907*t) :
    let B := 13114+1990656*t
    visitsWallet B (B^2) shortcutStep B 97 := by
  let r : ℕ := 11228561633857019313948602
  let A : ℕ := 22352203587807278639427668276026
  let q := t/2^84
  have phaseT : 94530+14348907*t ≡ 0 [MOD 2^84] := Nat.modEq_zero_iff_dvd.mpr phase
  have phaseR : 94530+14348907*r ≡ 0 [MOD 2^84] := by decide +kernel
  have product : 14348907*t ≡ 14348907*r [MOD 2^84] :=
    Nat.ModEq.add_left_cancel' 94530 (phaseT.trans phaseR.symm)
  have same : t ≡ r [MOD 2^84] := Nat.ModEq.cancel_left_of_coprime (by decide +kernel) product
  have tmod : t % 2^84 = r :=
    (show t % 2^84 = r % 2^84 from same).trans
      (Nat.mod_eq_of_lt (show r < 2^84 by decide +kernel))
  have tshape : t = r+2^84*q := by
    calc
      t = t % 2^84 + 2^84*q := (Nat.mod_add_div t (2^84)).symm
      _ = r + 2^84*q := congrArg (fun s => s+2^84*q) tmod
  let B := 13114+1990656*t
  have shape : B = A+2^97*(243*q) := by
    dsimp only [B, A]
    conv_lhs => rw [tshape]
    norm_num [r] <;> ring
  have valueA : shortcutStep^[97] A = 33756098561704416409982929 := by decide +kernel
  have slopeA : shortcutSlope 97 A = 58149737003040059690390169/243 := by decide +kernel
  have receipt : shortcutStep^[97] B = 33756098561704416409982929+58149737003040059690390169*q := by
    rw [shape, shortcutIterate_add_pow, valueA, slopeA]
    norm_num <;> ring
  have size : 2^97 ≤ B := (by decide +kernel : 2^97 ≤ A).trans
    (shape.symm ▸ Nat.le_add_right A _)
  refine ⟨?_, ?_⟩
  · intro i hi
    calc
      shortcutStep^[i] B ≤ 2^i*B := iterate_double_bound i B
      _ ≤ 2^97*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) hi)
      _ ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_right B size
  · change 0 < shortcutStep^[97] B ∧ 196609*shortcutStep^[97] B ≤ B
    rw [receipt, shape]
    constructor
    · exact (show 0 < 33756098561704416409982929 by decide).trans_le (Nat.le_add_right _ _)
    · have baseFee : 196609 * 33756098561704416409982929 ≤ A := by decide +kernel
      have strideFee : 196609 * 58149737003040059690390169 ≤ 2^97 * 243 := by decide +kernel
      calc
        _ = 196609 * 33756098561704416409982929 +
              (196609 * 58149737003040059690390169) * q := by ring
        _ ≤ A+(2^97*243)*q := Nat.add_le_add baseFee (Nat.mul_le_mul_right q strideFee)
        _ = _ := by ring

private theorem iterate_half_bound (i n : ℕ) : n ≤ 2^i * shortcutStep^[i] n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have one (x : ℕ) : x ≤ 2 * shortcutStep x := by
      unfold shortcutStep
      split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
    rw [iterate_succ_apply', pow_succ, Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (one _))

set_option maxHeartbeats 0 in
/-- The forced odd run excludes every old inverse receipt capable of
requiring its source to be retained. -/
theorem no_retention_of_forced_odd {M n : ℕ} (large : 86 ≤ M)
    (residue : n % 16 = 7) (size : n < 2^(M+24))
    (nonfall : n ≤ shortcutStep^[15] n) (three : 3 ∣ shortcutStep^[15] n + 1)
    (tail : AllOddShortcutPrefix M (shortcutStep^[15] n)) :
    ¬ NeedsRetention n := by
  intro danger
  obtain ⟨B, upper, fee, row, path⟩ := danger
  have pn : 0 < n := by omega
  have pB : 0 < B := by omega
  have one : shortcutStep n ≤ 2*n := by
    unfold shortcutStep
    split <;> omega
  have up : B < 2*196609*n := by omega
  rcases path with ⟨j, jbound, arrival⟩ | ⟨d, _, h, _, u, _, dy, eq⟩
  · have cap : B < 2^(M+43) := by
      calc
        B < 2^19 * n := by omega
        _ ≤ 2^19 * 2^(M+24) := Nat.mul_le_mul_left _ size.le
        _ = _ := by rw [← pow_add]; congr 1; omega
    have jmax : j ≤ M+43 := by
      have gl := (Nat.log2_lt pB.ne').mpr cap
      omega
    have target_big : 196609*n ≤ shortcutStep^[j] n := by
      rcases arrival with atLow | atHigh <;> omega
    by_cases early : j ≤ 16
    · have lt :
          2^j * n < 196609*n := by
        exact (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) early)).trans_lt
          (Nat.mul_lt_mul_of_pos_right (by decide) pn)
      exact (not_lt_of_ge target_big) ((iterate_double_bound j n).trans_lt lt)
    by_cases within : j ≤ 15+M
    · let h := j-15
      have odd : AllOddShortcutPrefix h (shortcutStep^[15] n) := by
        intro i hi
        exact tail i (by dsimp [h] at hi; omega)
      have power : 9 ∣ (3:ℕ)^h := Nat.pow_dvd_pow 3 (by dsimp [h]; omega : 2 ≤ h)
      have product : 27 ∣ 3^h * (shortcutStep^[15] n+1) := mul_dvd_mul power three
      rw [← shortcutIterate_add_one_of_allOdd odd] at product
      have cop : Nat.Coprime 27 (2^h) := (by decide : Nat.Coprime 27 2).pow_right h
      have hit := cop.dvd_of_dvd_mul_left product
      have time : j = h+15 := by dsimp [h]; omega
      rw [← iterate_add_apply, ← time] at hit
      obtain ⟨k, eq⟩ := hit
      rcases arrival with atLow | atHigh <;> omega
    have target_small : shortcutStep^[j] n < 18*196609*n := by
      rcases arrival with atLow | atHigh <;> omega
    let w := shortcutStep^[M] (shortcutStep^[15] n)
    have wfit : 3^M * n ≤ 2^M * w := by
      have eq : 2^M * (w+1) = 3^M * (shortcutStep^[15] n+1) :=
        shortcutIterate_add_one_of_allOdd tail
      simp only [Nat.mul_add, Nat.mul_one] at eq
      have nm := Nat.mul_le_mul_left (3^M) nonfall
      have clocks : 2^M ≤ 3^M := Nat.pow_le_pow_left (by decide) _
      omega
    let d := j-(M+15)
    have dmax : d ≤ 28 := by dsimp [d]; omega
    have endAt : shortcutStep^[d] w = shortcutStep^[j] n := by
      dsimp only [w]
      rw [← iterate_add_apply, ← iterate_add_apply]
      congr 1
      dsimp [d]
      omega
    have half : w ≤ 2^28 * shortcutStep^[j] n := by
      have wt := iterate_half_bound d w
      rw [endAt] at wt
      exact wt.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) dmax))
    have scale : 3^M*n ≤ 2^(M+28)*shortcutStep^[j] n := by
      rw [pow_add, Nat.mul_assoc]
      exact wfit.trans (Nat.mul_le_mul_left _ half)
    have big : 18*196609*2^(M+28) < (3:ℕ)^M := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le large
      calc
        _ = (18*196609*2^114)*2^a := by rw [show 86+a+28=114+a by omega, pow_add]; ring
        _ < 3^86*2^a := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    exact (not_lt_of_ge scale) (calc
      2^(M+28)*shortcutStep^[j] n ≤ 2^(M+28)*(18*196609*n) :=
        Nat.mul_le_mul_left _ target_small.le
      _ = (18*196609*2^(M+28))*n := by ring
      _ < 3^M*n := Nat.mul_lt_mul_of_pos_right big pn)
  · exact no_bank_of_seven residue pn fee dy eq

set_option maxHeartbeats 0 in
/-- Apply the inverse-receipt exclusion to the paper ray-zero source. The
source cofactor can be any odd-window lift below 2^(M+1). -/
theorem rayZero_source_needs_no_retention {M t : ℕ} (large : 86 ≤ M)
    (upper : t < 2^(M+1)) (phase : 2^M ∣ 94530+14348907*t) :
    ¬ NeedsRetention (52455+7962624*t) := by
  let n := 52455+7962624*t
  have shape : n = 52455+2^15*(243*t) := by dsimp [n]; ring
  have start : shortcutStep^[15] 52455 = 94529 := by decide +kernel
  have slope : shortcutSlope 15 52455 = 59049 := by decide +kernel
  have at15 : shortcutStep^[15] n = 94529+14348907*t := by
    rw [shape, shortcutIterate_add_pow, start, slope]
    ring
  have size : n < 2^(M+24) := by
    calc
      n < 7962624*(t+1) := by dsimp [n]; omega
      _ ≤ 7962624*2^(M+1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2^23*2^(M+1) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2^(23+(M+1)) := (pow_add 2 23 (M+1)).symm
      _ = 2^(M+24) := congrArg (fun e : ℕ => (2:ℕ)^e) (by omega)
  refine no_retention_of_forced_odd large (by omega) size ?_ ?_ ?_
  · rw [at15]
    omega
  · rw [at15]
    omega
  · apply allOddShortcutPrefix_of_dvd_add_one
    rw [at15, show 94529+14348907*t+1 = 94530+14348907*t by omega]
    exact phase

#print axioms rayZero_source_needs_no_retention
#print axioms no_retention_of_forced_odd
#print axioms lower_band_receipt97
#print axioms comparison_of_outside_clock
#print axioms label_of_inverse
#print axioms comparison_of_clock_paid
#print axioms clockResidual_iff_residual4
#print axioms no_bank_of_seven

end CollatzConjecture.RetainedSourceClockReceipts
