import Collatz.Ledger.TriplingClockThirtySixReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem clock35Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hp _)

private theorem clock35Word (a s z r clock k : ℕ) (hs : 2 ^ clock ∣ s)
    (hz : shortcutStep^[clock] a = z) (hr : shortcutSlope clock a * (s / 2 ^ clock) = r) :
    shortcutStep^[clock] (a + s * k) = z + r * k := by
  have he : 2 ^ clock * (s / 2 ^ clock) * k = s * k := by rw [Nat.mul_div_cancel' hs]
  rw [← he, mul_assoc, shortcutIterate_add_pow, hz, ← mul_assoc, hr]

private theorem clock35Avoid {n m r g : ℕ} (h : g ∣ m) (hne : n % g ≠ r % g) :
    n % m ≠ r := by
  intro he
  exact hne ((Nat.mod_mod_of_dvd n h).symm.trans (congrArg (· % g) he))

private theorem clock35Mod (a s m k : ℕ) (hm : m ∣ s) : (a + s * k) % m = a % m := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right s k)), add_zero, Nat.mod_mod]

private theorem clock35EvenUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W) {c : ℕ}
    (hc : c % 2 = 0) (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c ≤ c := by
  have avoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : c % m ≠ r := clock35Avoid hm (by omega)
  have hb1 : c % 1099511627776 ≠ 1099511627775 := avoid (by decide) (by decide)
  have hb17 : c % 1099511627776 ≠ 1099511627759 := avoid (by decide) (by decide)
  have h16 : c % 16 ≠ 1 := avoid (by decide) (by decide)
  have h13 : c % 8192 ≠ 2031 := avoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := avoid (by decide) (by decide)
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h0, h8, hb1, hb17, h16, h13, h1, h17, ite_false, one_mul]
  exact hW.2.2 c he (Or.inl (by omega)) h18

private theorem clock35TernaryOneChecked :
    earlySignedCheck ⟨214 * 4782970, 214 * 4782969⟩ ⟨43046729, 43046721⟩
      0 (22, 0) ⟨4782970, 4782969⟩ [⟨3057648132, 22, 0, 1, false, 0, 22, false⟩] = true := by decide

/-- The ternary-one chart spends an ordinary budget at the original target,
independently of the rank assigned to the chart's starting value. -/
theorem triplingTernaryOneReturn_of_parentBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b C : ℕ} (hC : 1 < C) (hres : C % 4782969 = 1) (hbudget : 214 * C ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P C ↔ P (9 * C - 1) := by
  let k := C / 4782969 - 1
  have hshape : C = 4782970 + 4782969 * k := by
    have hs := Nat.mod_add_div C 4782969
    unfold k
    omega
  have hbound : (⟨214 * 4782970, 214 * 4782969⟩ : EarlySignedAffine).value k ≤ b := by
    change 214 * 4782970 + (214 * 4782969) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hshape]
    exact hbudget
  have h := earlySignedCheck_sound hp hW clock35TernaryOneChecked k hbound hbelow
  change P (4782970 + 4782969 * k) ↔ P (43046729 + 43046721 * k) at h
  rw [← hshape, ← show 9 * C - 1 = 43046729 + 43046721 * k by rw [hshape]; omega] at h
  exact h

private theorem clock35TernaryMinusSeventeenPath {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b k : ℕ} (hk2 : k % 2 = 0) (hbudget : 512 * (4782952 + 4782969 * k) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (4782952 + 4782969 * k) ↔ P (9 * (4782952 + 4782969 * k) - 1) := by
  let C := 4782952 + 4782969 * k
  let f := 2239480 + 2239488 * k
  let e := 7077862 + 7077888 * k
  let q := 42467176 + 42467328 * k
  change 512 * C ≤ b at hbudget
  have hf2048 : f % 2048 = 1016 := by
    have hk : k = 2 * (k / 2) := by omega
    have hf : f = 2239480 + 4478976 * (k / 2) := calc
      _ = 2239480 + 2239488 * (2 * (k / 2)) := congrArg (fun z => 2239480 + 2239488 * z) hk
      _ = _ := by ring
    rw [hf]
    exact clock35Mod 2239480 4478976 2048 (k / 2) (by decide)
  have hf81 : f % 81 = 73 := clock35Mod 2239480 2239488 81 k (by decide)
  have he16 : e % 16 = 6 := clock35Mod 7077862 7077888 16 k (by decide)
  have he27 : e % 27 = 1 := clock35Mod 7077862 7077888 27 k (by decide)
  have hq32 : q % 32 = 8 := clock35Mod 42467176 42467328 32 k (by decide)
  have hq81 : q % 81 = 10 := clock35Mod 42467176 42467328 81 k (by decide)
  have hwf := clock35EvenUnit hW (c := f) (by omega)
    (clock35Avoid (by decide : 2048 ∣ 1099511627776) (by omega))
    (clock35Avoid (by decide : 2048 ∣ 1099511627776) (by omega))
    (clock35Avoid (by decide : 81 ∣ 4782969) (by omega))
    (clock35Avoid (by decide : 81 ∣ 4782969) (by omega))
  have hwq := clock35EvenUnit hW (c := q) (by omega)
    (clock35Avoid (by decide : 32 ∣ 1099511627776) (by omega))
    (clock35Avoid (by decide : 32 ∣ 1099511627776) (by omega))
    (clock35Avoid (by decide : 81 ∣ 4782969) (by omega))
    (clock35Avoid (by decide : 81 ∣ 4782969) (by omega))
  have hb : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hfraw : f < C := by dsimp only [f, C]; omega
  have heraw : e < 2 * C := by dsimp only [e, C]; omega
  have hqraw : q < 9 * C := by dsimp only [q, C]; omega
  have hF := hbelow f (by dsimp only [f]; omega) (by omega)
    (hwf.trans_lt ((show f < b by omega).trans_le hb))
  have hQ := hbelow q (by dsimp only [q]; omega) (by omega)
    (hwq.trans_lt ((show q < b by omega).trans_le hb))
  have hE : P e ↔ P (9 * e - 1) := by
    by_cases he1 : e % 4782969 = 1
    · exact triplingTernaryOneReturn_of_parentBudget hp hW (by dsimp only [e]; omega) he1 (by omega) hbelow
    · have hwe := clock35EvenUnit hW (c := e) (by omega)
        (clock35Avoid (by decide : 16 ∣ 1099511627776) (by omega))
        (clock35Avoid (by decide : 16 ∣ 1099511627776) (by omega)) he1
        (clock35Avoid (by decide : 27 ∣ 4782969) (by omega))
      exact hbelow e (by dsimp only [e]; omega) (by omega)
        (hwe.trans_lt ((show e < b by omega).trans_le hb))
  have hF10 : shortcutStep^[10] (9 * f - 1) = C := by
    rw [show 9 * f - 1 = 20155319 + 20155392 * k by dsimp only [f]; omega]
    exact clock35Word 20155319 20155392 4782952 4782969 10 k (by decide) (by decide) (by decide)
  have hE8 : shortcutStep^[8] (9 * e - 1) = f := by
    rw [show 9 * e - 1 = 63700757 + 63700992 * k by dsimp only [e]; omega]
    exact clock35Word 63700757 63700992 2239480 2239488 8 k (by decide) (by decide) (by decide)
  have hE2 : shortcutStep^[2] e = 5308397 + 5308416 * k :=
    clock35Word 7077862 7077888 5308397 5308416 2 k (by decide) (by decide) (by decide)
  have hQ3 : shortcutStep^[3] q = 5308397 + 5308416 * k :=
    clock35Word 42467176 42467328 5308397 5308416 3 k (by decide) (by decide) (by decide)
  have hQ19 : shortcutStep^[19] (9 * q - 1) = 9 * C - 1 := by
    rw [show 9 * q - 1 = 382204583 + 382205952 * k by dsimp only [q]; omega,
      show 9 * C - 1 = 43046567 + 43046721 * k by dsimp only [C]; omega]
    exact clock35Word 382204583 382205952 43046567 43046721 19 k (by decide) (by decide) (by decide)
  calc
    P C ↔ P (9 * f - 1) := (clock35Label hp hF10).symm
    _ ↔ P f := hF.symm
    _ ↔ P (9 * e - 1) := (clock35Label hp hE8).symm
    _ ↔ P e := hE.symm
    _ ↔ P q := (clock35Label hp hE2).trans (clock35Label hp hQ3).symm
    _ ↔ P (9 * q - 1) := hQ
    _ ↔ P (9 * C - 1) := clock35Label hp hQ19

/-- The helper near minus eight has exactly ten binary digits before its
dyadic charge for an even start. The ternary-one return supplies the
middle edge when required. -/
theorem triplingTernaryMinusSeventeenEvenReturn_of_parentBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b C : ℕ} (hC : C % 2 = 0) (hres : C % 4782969 = 4782952)
    (hbudget : 512 * C ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P C ↔ P (9 * C - 1) := by
  obtain ⟨k, hshape⟩ : ∃ k, C = 4782952 + 4782969 * k := by
    refine ⟨C / 4782969, ?_⟩
    rw [← hres]
    exact (Nat.mod_add_div C 4782969).symm
  have hk : k % 2 = 0 := by
    rw [hshape, Nat.add_mod, Nat.mul_mod] at hC
    simpa only [show (4782952 : ℕ) % 2 = 0 by decide, show (4782969 : ℕ) % 2 = 1 by decide,
      one_mul, zero_add, Nat.mod_mod] using hC
  rw [hshape] at hbudget ⊢
  exact clock35TernaryMinusSeventeenPath hp hW hk hbudget hbelow

private theorem clock35FundedEvenBase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : 1 < c) (h2 : c % 2 = 0) (hc9 : c % 9 = 1)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (hraw : 512 * c ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P c ↔ P (9 * c - 1) := by
  by_cases h1 : c % 4782969 = 1
  · exact triplingTernaryOneReturn_of_parentBudget hp hW hc h1 (by omega) hbelow
  by_cases h17 : c % 4782969 = 4782952
  · exact triplingTernaryMinusSeventeenEvenReturn_of_parentBudget hp hW h2 h17 hraw hbelow
  have hunit := clock35EvenUnit hW h2 h0 h8 h1 h17
  exact hbelow c (by omega) hc9 (hunit.trans_lt
    ((show c < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem clock35CofactorChecked :
    earlySignedCheck ⟨2 ^ 7 * 43369207, 2 ^ 7 * 86093442⟩ ⟨43369207, 86093442⟩
      0 (21, 1) ⟨1170968602, 2324522934⟩ [⟨770138524, 21, 0, 0, false, 0, 20, false⟩] = true := by decide

/-- The entire odd clock-35 cofactor progression has a single paid edge. -/
theorem triplingClock35_deepCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 43369207) (hraw : 2 ^ 7 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (13 + 27 * v) ↔ P v := by
  let k := v / 86093442
  have hv : v = 43369207 + 86093442 * k := by
    rw [← hres]
    exact (Nat.mod_add_div v 86093442).symm
  have hbound : (⟨2 ^ 7 * 43369207, 2 ^ 7 * 86093442⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 7 * 43369207 + (2 ^ 7 * 86093442) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have h := earlySignedCheck_sound hp hW clock35CofactorChecked k hbound hbelow
  change P (1170968602 + 2324522934 * k) ↔ P (43369207 + 86093442 * k) at h
  rw [← hv, ← show 13 + 27 * v = 1170968602 + 2324522934 * k by rw [hv]; ring] at h
  exact h

/-- Paying an eighteen-bit drop through the parent budget works even when
the dropped base receives either ternary charge. -/
theorem triplingAgreement_of_clockThirtyFiveDeepReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 22 ≤ d) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 35 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let e := d - 18
  let C := 2 ^ e * u
  let b := 2 ^ d * u
  have he : e + 18 = d := by dsimp only [e]; omega
  have he40 : e < 40 := by dsimp only [e]; omega
  have he4 : 4 ≤ e := by dsimp only [e]; omega
  have hB : 2 ^ 18 * C = b := by
    dsimp only [C, b]
    rw [← mul_assoc, ← pow_add, Nat.add_comm 18 e, he]
  have hodd : Odd u := by
    have ht : ((3 : ℕ) ^ D * u) % 2 = 1 := by rw [hshape]; omega
    have h3 : ((3 : ℕ) ^ D) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
    rw [Nat.mul_mod, h3, one_mul, Nat.mod_mod] at ht
    exact Nat.odd_iff.mpr ht
  have hCpos : 0 < C := Nat.mul_pos (by positivity) hodd.pos
  have hd16 : 16 ∣ C := (pow_dvd_pow 2 he4).trans (dvd_mul_right _ _)
  have hCbig : 1 < C := (by decide : 1 < 16).trans_le (Nat.le_of_dvd hCpos hd16)
  have h16 := Nat.mod_eq_zero_of_dvd hd16
  have hC2 : C % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ 16).trans hd16)
  have hC9 : C % 9 = 1 := by
    have hm := (show Nat.ModEq 9 (2 ^ 18) 1 by decide).mul_right C
    rw [hB, one_mul] at hm
    change b % 9 = C % 9 at hm
    change b % 9 = 1 at hadm
    exact hm.symm.trans hadm
  have hraw : 512 * C ≤ b := by rw [← hB]; exact Nat.mul_le_mul_right C (by decide)
  have h0 : C % 1099511627776 ≠ 0 := by
    intro hz
    exact adaptive_not_dvd_of_short he40 hodd (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have h8 : C % 1099511627776 ≠ 1099511627768 :=
    clock35Avoid (by decide : 16 ∣ 1099511627776) (by rw [h16]; decide)
  have hC := clock35FundedEvenBase hp hW hCbig hC2 hC9 h0 h8 hraw hbelow
  have hnorm := (triplingCofactor_normalized hp (d := e) rfl hodd.pos).mp hC
  have hland : shortcutStep^[35] (3 ^ (e + 2) * u - 1) = 13 + 27 * v := by
    rcases hphase with hdD | hdD
    · simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 3 = 27 by decide] using
        triplingDepthDrop_scaledLanding (m := 18) (e := e) (k := 0) (E := 3) (A := 13)
          (by decide) (by omega) hshape (by decide) (by decide)
    · simpa only [pow_zero, one_mul, show (3 : ℕ) ^ 3 = 27 by decide] using
        triplingDepthDrop_scaledLanding (m := 19) (e := e) (k := 0) (E := 3) (A := 13)
          (by decide) (by omega) hshape (by decide) (by decide)
  have hvres : v % 86093442 = 43369207 :=
    triplingUpperCofactorResidue (m := 16) (r := 43369207) (by omega) (by decide) hshape hv (by decide)
  have hconnect := triplingClock35_deepCofactor hp hW hvres
    (triplingUpperClockCofactorPrice (by decide : 7 + 28 ≤ 35) hmax hphase hshape) hbelow
  exact (clock35Label hp (shortcutFork_halvings d u)).trans (hnorm.trans ((clock35Label hp hland).trans
    (hconnect.trans (triplingUpperHalving_upperLabel hp hodd.pos (by decide) hphase hshape).symm)))

#print axioms triplingTernaryOneReturn_of_parentBudget
#print axioms triplingTernaryMinusSeventeenEvenReturn_of_parentBudget
#print axioms triplingClock35_deepCofactor
#print axioms triplingAgreement_of_clockThirtyFiveDeepReturn

end CollatzConjecture
