import Collatz.Ledger.TriplingClockThirtyFiveDeep

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

/-- A paid ancestor has lower formula `3^odds * c + offset = 2^binary * u`.
Its upper reference has a separate fixed zero clock. -/
structure TriplingShortUpperAncestor where
  binary : ℕ
  odds : ℕ
  offset : ℕ
  upperClock : ℕ

def TriplingShortUpperAncestor.Certified (row : TriplingShortUpperAncestor) (D G : ℕ) : Prop :=
  let m := D + row.odds - 2
  let r : ℤ := 2 ^ row.binary - 3 ^ D * (row.offset : ℤ) - 3 ^ m
  row.upperClock ≤ row.binary + G ∧
    (shortcutRationalNumeratorStep (3 ^ row.odds))^[row.binary] (-(row.offset : ℤ)) = 0 ∧
    shortcutRationalOddCount (3 ^ row.odds) row.binary (-(row.offset : ℤ)) = row.odds ∧
    (shortcutRationalNumeratorStep (3 ^ m))^[row.upperClock] r = 0 ∧
    shortcutRationalOddCount (3 ^ m) row.upperClock r = m

private theorem shortUpperAncestorLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shortUpperAncestorZeroReplay {m k H x v : ℕ} {r : ℤ}
    (hshape : (3 : ℤ) ^ m * (x : ℤ) = r + 2 ^ (k + H) * (v : ℤ))
    (hzero : (shortcutRationalNumeratorStep ((3 : ℤ) ^ m))^[k] r = 0)
    (hcount : shortcutRationalOddCount ((3 : ℤ) ^ m) k r = m) :
    shortcutStep^[k] x = 2 ^ H * v := by
  have hden : (3 : ℤ) ^ m % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have h := shortcutRational_lift_numerator hden hshape hzero hcount
  rw [zero_add, mul_left_comm (2 ^ H)] at h
  exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℤ) ^ m ≠ 0) h

/-- A certified ancestor works at every later upper clock, as long as its
affine helper is paid by the original induction budget. -/
theorem triplingAgreement_of_shortUpperAncestor {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {row : TriplingShortUpperAncestor} {G d D u v g c : ℕ}
    (hcert : row.Certified D G) (hg : G ≤ g) (hg2 : 2 ≤ g) (hu : 0 < u)
    (hD : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hc : 0 < c)
    (hancestor : 3 ^ row.odds * c + row.offset = 2 ^ row.binary * u)
    (hpaid : P c ↔ P (9 * c - 1)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let m := D + row.odds - 2
  let r : ℤ := 2 ^ row.binary - 3 ^ D * (row.offset : ℤ) - 3 ^ m
  obtain ⟨hclock, hl, hlo, hr, hro⟩ := hcert
  have hcast : (3 : ℤ) ^ row.odds * (c : ℤ) + (row.offset : ℤ) =
      2 ^ row.binary * (u : ℤ) := by exact_mod_cast hancestor
  have hlshape : (3 : ℤ) ^ row.odds * (c : ℤ) =
      -(row.offset : ℤ) + 2 ^ (row.binary + 0) * (u : ℤ) := by
    rw [Nat.add_zero]
    linear_combination hcast
  have hL : shortcutStep^[row.binary] c = u := by
    simpa using shortUpperAncestorZeroReplay hlshape hl hlo
  have hprec : row.upperClock ≤ row.binary + g := hclock.trans (Nat.add_le_add_left hg _)
  have hshift : row.upperClock + (row.binary + g - row.upperClock) = row.binary + g :=
    Nat.add_sub_of_le hprec
  have hden : m + 2 = D + row.odds := by
    dsimp only [m]
    omega
  have hsource : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ g * (v : ℤ) := by exact_mod_cast hshape
  have hqshape : (3 : ℤ) ^ m * ((9 * c - 1 : ℕ) : ℤ) =
      r + 2 ^ (row.upperClock + (row.binary + g - row.upperClock)) * (v : ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 9 * c), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hshift]
    calc
      _ = (3 : ℤ) ^ D * ((3 : ℤ) ^ row.odds * (c : ℤ)) - 3 ^ m := by
        rw [mul_sub, mul_one, ← mul_assoc, show (9 : ℤ) = 3 ^ 2 by decide, ← pow_add,
          hden, pow_add, mul_assoc]
      _ = (2 : ℤ) ^ row.binary * (3 ^ D * (u : ℤ)) - 3 ^ D * (row.offset : ℤ) - 3 ^ m := by
        linear_combination (3 : ℤ) ^ D * hcast
      _ = _ := by rw [hsource, pow_add]; dsimp only [r]; ring
  have hR := shortUpperAncestorZeroReplay hqshape hr hro
  exact (shortUpperAncestorLabel hp (shortcutFork_halvings d u)).trans
    ((shortUpperAncestorLabel hp hL).symm.trans (hpaid.trans
      ((shortUpperAncestorLabel hp hR).trans
        ((shortUpperAncestorLabel hp (shortcutFork_halvings (row.binary + g - row.upperClock) v)).trans
          (triplingUpperHalving_upperLabel hp hu hg2 hD hshape).symm))))

private theorem shortUpperAncestorEvenUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h2 : c % 2 = 0) (h0 : c % 32 ≠ 0) (h8 : c % 32 ≠ 24)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) : W c = c := by
  have avoid (m n r : ℕ) (hm : n ∣ m) (hr : c % n ≠ r % n) : c % m ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c hm]
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, avoid 8192 2 2031 (by decide) (by omega),
      avoid 16 2 1 (by decide) (by omega), h1, h17,
      avoid 1099511627776 2 1099511627775 (by decide) (by omega),
      avoid 1099511627776 2 1099511627759 (by decide) (by omega),
      avoid 1099511627776 32 1099511627768 (by decide) h8,
      avoid 1099511627776 32 0 (by decide) h0, ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hbase (Or.inl (avoid 4 2 1 (by decide) (by omega)))
    (avoid 262144 2 194543 (by decide) (by omega)))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem shortUpperAncestorLightPayment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) {b c : ℕ} (hc : 0 < c) (hc9 : c % 9 = 1)
    (h2 : c % 2 = 0) (h0 : c % 32 ≠ 0) (h8 : c % 32 ≠ 24)
    (h1 : c % 81 ≠ 1) (h17 : c % 81 ≠ 64) (hprice : c < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (9 * c - 1) := by
  have avoid (r : ℕ) (hr : c % 81 ≠ r % 81) : c % 4782969 ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)]
  apply hbelow c hc hc9
  rw [shortUpperAncestorEvenUnit hW h2 h0 h8 (avoid 1 h1) (avoid 4782952 h17)]
  exact hprice.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

private theorem shortUpperAncestorFundedPayment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : 1 < c) (hc9 : c % 9 = 1) (hc8 : c % 8 = 4)
    (hprice : 512 * c ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (9 * c - 1) := by
  have h2 : c % 2 = 0 := by omega
  by_cases h1 : c % 4782969 = 1
  · exact triplingTernaryOneReturn_of_parentBudget hp hW hc h1 (by omega) hbelow
  by_cases h17 : c % 4782969 = 4782952
  · exact triplingTernaryMinusSeventeenEvenReturn_of_parentBudget hp hW h2 h17 hprice hbelow
  apply hbelow c (by omega) hc9
  rw [shortUpperAncestorEvenUnit hW h2 (by omega) (by omega) h1 h17]
  exact (show c < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))

private def phase13Funded : TriplingShortUpperAncestor := ⟨3, 1, 4, 21⟩
private def phase13Light : TriplingShortUpperAncestor := ⟨9, 1, 4, 21⟩
private def phase13First : TriplingShortUpperAncestor := ⟨11, 1, 16, 23⟩
private def phase13Second : TriplingShortUpperAncestor := ⟨12, 1, 8, 24⟩
private def phase13MinusSeventeen : TriplingShortUpperAncestor := ⟨9, 2, 268, 27⟩
private def phase13PlusOneFirst : TriplingShortUpperAncestor := ⟨8, 3, 98, 28⟩
private def phase13PlusOneSecond : TriplingShortUpperAncestor := ⟨9, 3, 466, 29⟩

private theorem phase13FirstGuard (j : ℕ) :
    ((1360 + 18432 * j) % 81 ≠ 1 ∧ (1360 + 18432 * j) % 81 ≠ 64) ∨
    ((2728 + 36864 * j) % 81 ≠ 1 ∧ (2728 + 36864 * j) % 81 ≠ 64) := by omega

private theorem phase13PlusOneGuard (j : ℕ) :
    ((442 + 2304 * j) % 81 ≠ 1 ∧ (442 + 2304 * j) % 81 ≠ 64) ∨
    ((874 + 4608 * j) % 81 ≠ 1 ∧ (874 + 4608 * j) % 81 ≠ 64) := by omega

private theorem phase13LightGuard (j : ℕ) :
    ((3412 + 4608 * j) % 81 ≠ 1 ∧ (3412 + 4608 * j) % 81 ≠ 64) ∨
    (20 + 27 * j) % 243 = 47 ∨ (20 + 27 * j) % 243 = 101 := by omega

/-- Seven small predecessor formulas cover all cofactor residues at depth
eleven and phase thirteen, starting at clock twenty. -/
theorem triplingAgreement_of_shortUpperPhaseThirteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {u v g : ℕ} (hg : 20 ≤ g) (hshape : 3 ^ 13 * u = 1 + 2 ^ g * v)
    (hadm : (2 ^ 11 * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ 11 * u)) :
    P (2 ^ 11 * u) ↔ P (9 * (2 ^ 11 * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have h9 : u % 9 = 2 := by omega
  have hcases : u % 27 = 2 ∨ u % 27 = 11 ∨ u % 27 = 20 := by omega
  have returnFor (row : TriplingShortUpperAncestor) (hrow : row.Certified 13 20) {c : ℕ}
      (hc : 0 < c) (hA : 3 ^ row.odds * c + row.offset = 2 ^ row.binary * u)
      (hpay : P c ↔ P (9 * c - 1)) :
      P (2 ^ 11 * u) ↔ P (9 * (2 ^ 11 * u) - 1) :=
    triplingAgreement_of_shortUpperAncestor hp hrow hg (by omega) hu (Or.inl rfl) hshape hc hA hpay
  have pay {c : ℕ} (hc : 0 < c) (hc9 : c % 9 = 1) (h2 : c % 2 = 0)
      (h0 : c % 32 ≠ 0) (h8 : c % 32 ≠ 24) (h81 : c % 81 ≠ 1 ∧ c % 81 ≠ 64)
      (hprice : c < 2 ^ 11 * u) : P c ↔ P (9 * c - 1) :=
    shortUpperAncestorLightPayment hW hc hc9 h2 h0 h8 h81.1 h81.2 hprice hbelow
  rcases hcases with h | h | h
  · let j := u / 27
    have hU : u = 2 + 27 * j := by omega
    rcases phase13FirstGuard j with hA | hB
    · let c := 1360 + 18432 * j
      refine returnFor phase13First (by unfold TriplingShortUpperAncestor.Certified phase13First; decide) (show 0 < c by dsimp [c]; omega) ?_ (pay (c := c) ?_ ?_ ?_ ?_ ?_ hA ?_)
      all_goals clear * - hU; dsimp [c, phase13First]; omega
    · let c := 2728 + 36864 * j
      refine returnFor phase13Second (by unfold TriplingShortUpperAncestor.Certified phase13Second; decide) (show 0 < c by dsimp [c]; omega) ?_ (pay (c := c) ?_ ?_ ?_ ?_ ?_ hB ?_)
      all_goals clear * - hU; dsimp [c, phase13Second]; omega
  · let j := u / 27
    have hU : u = 11 + 27 * j := by omega
    let c := 28 + 72 * j
    have hpaid := shortUpperAncestorFundedPayment hp hW (c := c) (by dsimp [c]; omega)
      (by dsimp [c]; omega) (by dsimp [c]; omega) (by clear * - hU; dsimp [c]; omega) hbelow
    refine returnFor phase13Funded (by unfold TriplingShortUpperAncestor.Certified phase13Funded; decide) (by dsimp [c]; omega) ?_ hpaid
    clear * - hU
    dsimp [c, phase13Funded]
    omega
  · let j := u / 27
    have hU : u = 20 + 27 * j := by omega
    rcases phase13LightGuard j with hA | hPlus | hMinus
    · let c := 3412 + 4608 * j
      refine returnFor phase13Light (by unfold TriplingShortUpperAncestor.Certified phase13Light; decide) (show 0 < c by dsimp [c]; omega) ?_ (pay (c := c) ?_ ?_ ?_ ?_ ?_ hA ?_)
      all_goals clear * - hU; dsimp [c, phase13Light]; omega
    · have hmod : u % 243 = 47 := by rw [hU]; exact hPlus
      let k := u / 243
      have hK : u = 47 + 243 * k := by omega
      rcases phase13PlusOneGuard k with ha | hb
      · let c := 442 + 2304 * k
        refine returnFor phase13PlusOneFirst (by unfold TriplingShortUpperAncestor.Certified phase13PlusOneFirst; decide) (show 0 < c by dsimp [c]; omega) ?_ (pay (c := c) ?_ ?_ ?_ ?_ ?_ ha ?_)
        all_goals clear * - hK; dsimp [c, phase13PlusOneFirst]; omega
      · let c := 874 + 4608 * k
        refine returnFor phase13PlusOneSecond (by unfold TriplingShortUpperAncestor.Certified phase13PlusOneSecond; decide) (show 0 < c by dsimp [c]; omega) ?_ (pay (c := c) ?_ ?_ ?_ ?_ ?_ hb ?_)
        all_goals clear * - hK; dsimp [c, phase13PlusOneSecond]; omega
    · have hmod : u % 243 = 101 := by rw [hU]; exact hMinus
      let k := u / 243
      have hK : u = 101 + 243 * k := by omega
      let c := 5716 + 13824 * k
      refine returnFor phase13MinusSeventeen (by unfold TriplingShortUpperAncestor.Certified phase13MinusSeventeen; decide) (show 0 < c by dsimp [c]; omega) ?_ (pay (c := c) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      all_goals clear * - hK; dsimp [c, phase13MinusSeventeen]; omega

#print axioms triplingAgreement_of_shortUpperAncestor
#print axioms triplingAgreement_of_shortUpperPhaseThirteen

end CollatzConjecture
