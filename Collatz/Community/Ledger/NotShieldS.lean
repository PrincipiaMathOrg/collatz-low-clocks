import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Not Shield on family S via Foot modulus certificates (abstract core)

Formalizes jackrichardson's note `n-fd45a7adf3`, Theorem 1 and
Corollary 2.  This is verification/formalization of that argument,
not a new mechanism, and it discharges neither row-314 callback.

Family S, for `u ≥ 0`:
`B1 u = 22957714 + 42467328u`, `B2 u = 103309714 + 191102976u`,
with `2 * B2 u = 9 * B1 u + 2`, `B_i % 576 = 82`, `B_i % 9 = 1`.
Modulus certificates: `M1 = 2654208 = 2^15 * 3^4` divides the
`B1` step and `B1 u % M1 = 1724050` for all `u`;
`M2 = 21233664 = 2^18 * 3^4` divides the `B2` step and
`B2 u % M2 = 18375058` for all `u`.

A gate is a `(constant, slope)` pair and `Foot gates b` is the
existential shape of the ledger definition: some gate in the list
satisfies `b % slope = constant % slope`.  The exact enumeration
over the 10542 CompanionBook gates enters as the explicit mismatch
hypotheses `hmis1`/`hmis2`: every gate mismatches the certificate
residue modulo `Nat.gcd slope M_i`.  Under those hypotheses neither
`B1 u` nor `B2 u` is `Foot`, for any `u`.  The ledger route
Shield ⇒ previous_shield ⇒ shield_foot ⇒ Foot enters as the explicit
hypothesis `hShieldFoot`, giving `¬Shield (B_i u)` for all `u`.

Corollary consumers, with fee/rate/prev in their exact shapes and
Shield now false: `fee B_i = 2^(96 + 32 * g_i)` exactly (never
`2^30`); `rate_i = 1` iff Discounted; and
`prev B1 < prev B2` iff `Cert B1 ∨ Disc B1 ∨
(¬Cert B2 ∧ ¬Disc B2 ∧ g1 ≤ g2)`.  Hence the S bad case
`¬prev< ∧ (Live B1 ∨ ¬Supp)` is exactly
`¬Cert B1 ∧ ¬Disc B1 ∧ (Cert B2 ∨ Disc B2 ∨ g2 < g1) ∧
(Live B1 ∨ ¬Supp)`.  The 24 grade-unfavourable classes mod 81 are
listed explicitly; on them the grade disjunct is automatic, and on
the other 57 classes the bad case additionally requires
`Cert B2 ∨ Disc B2`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B)` obligation at
`Row314ResidualBuyerRank.rank` (`open_steps_iff`): it closes the
Shield input for removing the explicit family S and gives the exact
remaining Disc/Cert conditions.  Remaining explicit links:
identification of `Foot`/`Shield`/fee/rate/prev/grades with the
landed ledger definitions (`Row314FootRank.Foot`,
`Row314TwoFamilyIndependentFootprints.Shield`,
`Row314FlexiblePrice.price`, `Row314OwnOneFullGradeTable.grade`,
`Row314PrepaidFrontier.rank`), the 10542-gate CompanionBook
enumeration supplying `hmis1`/`hmis2`, the Shield ⇒ Foot route
(`previous_shield`, `shield_foot`), evaluation of Disc/Cert at
`B1`/`B2`, Live/Source fields, both callbacks, and ChartAsk.
Neither callback is discharged and Collatz is not proved.
-/

namespace NotShieldS

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

def M1 : ℕ := 2654208

def M2 : ℕ := 21233664

/-- A CompanionBook gate: a `(constant, slope)` form. -/
structure Gate where
  constant : ℕ
  slope : ℕ

/-- Foot in the exact existential shape of the ledger definition. -/
def Foot (gates : List Gate) (b : ℕ) : Prop :=
  ∃ g ∈ gates, b % g.slope = g.constant % g.slope

theorem two_mul_B2 (u : ℕ) : 2 * B2 u = 9 * B1 u + 2 := by
  unfold B1 B2; ring

theorem B1_lt_B2 (u : ℕ) : B1 u < B2 u := by unfold B1 B2; omega

theorem B2_lt_five_mul_B1 (u : ℕ) : B2 u < 5 * B1 u := by
  unfold B1 B2; omega

theorem B1_pos (u : ℕ) : 0 < B1 u := by unfold B1; omega

theorem B1_mod_576 (u : ℕ) : B1 u % 576 = 82 := by unfold B1; omega

theorem B2_mod_576 (u : ℕ) : B2 u % 576 = 82 := by unfold B2; omega

theorem B1_mod_nine (u : ℕ) : B1 u % 9 = 1 := by unfold B1; omega

theorem B2_mod_nine (u : ℕ) : B2 u % 9 = 1 := by unfold B2; omega

theorem M1_eq : M1 = 2 ^ 15 * 3 ^ 4 := by norm_num [M1]

theorem M2_eq : M2 = 2 ^ 18 * 3 ^ 4 := by norm_num [M2]

theorem step1_eq : 42467328 = 2 ^ 19 * 3 ^ 4 := by norm_num

theorem step2_eq : 191102976 = 2 ^ 18 * 3 ^ 6 := by norm_num

theorem M1_dvd_step1 : M1 ∣ 42467328 := ⟨16, by norm_num [M1]⟩

theorem M2_dvd_step2 : M2 ∣ 191102976 := ⟨9, by norm_num [M2]⟩

theorem B1_mod_M1 (u : ℕ) : B1 u % M1 = 1724050 := by
  unfold B1 M1; omega

theorem B2_mod_M2 (u : ℕ) : B2 u % M2 = 18375058 := by
  unfold B2 M2; omega

/-- The modulus-certificate argument: if `M ∣ step`, the family
`b0 + step * u` is constantly `r` mod `M`, and every gate mismatches
`r` modulo `Nat.gcd slope M`, then no member of the family is Foot.
Indeed a matching gate would force `r ≡ constant` modulo that gcd. -/
theorem not_foot_of_certificate {gates : List Gate} {b0 step M r : ℕ}
    (hstep : M ∣ step) (hb : b0 % M = r)
    (hmis : ∀ g ∈ gates,
      r % Nat.gcd g.slope M ≠ g.constant % Nat.gcd g.slope M)
    (u : ℕ) : ¬ Foot gates (b0 + step * u) := by
  rintro ⟨g, hg, heq⟩
  set d := Nat.gcd g.slope M with hd
  have hd_slope : d ∣ g.slope := Nat.gcd_dvd_left _ _
  have hd_M : d ∣ M := Nat.gcd_dvd_right _ _
  have hb0 : b0 ≡ r [MOD d] := by
    have hM : b0 ≡ r [MOD M] := by
      show b0 % M = r % M
      rw [hb]
      by_cases hM0 : M = 0
      · simp [hM0]
      · exact (Nat.mod_eq_of_lt (by
          rw [← hb]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hM0))).symm
    exact hM.of_dvd hd_M
  have hstep0 : step * u ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_trans hd_M hstep) u)
  have hB : b0 + step * u ≡ r [MOD d] := by
    simpa using hb0.add hstep0
  have hC : b0 + step * u ≡ g.constant [MOD d] :=
    (show b0 + step * u ≡ g.constant [MOD g.slope] from heq).of_dvd hd_slope
  exact hmis g hg (hB.symm.trans hC)

/-- `¬Foot (B1 u)` for all `u`, given the gate mismatch enumeration
for the `M1` certificate (0 of 10542 gates solvable in the note). -/
theorem not_foot_B1 {gates : List Gate}
    (hmis1 : ∀ g ∈ gates,
      1724050 % Nat.gcd g.slope M1 ≠ g.constant % Nat.gcd g.slope M1)
    (u : ℕ) : ¬ Foot gates (B1 u) :=
  not_foot_of_certificate M1_dvd_step1 (B1_mod_M1 0) hmis1 u

/-- `¬Foot (B2 u)` for all `u`, given the gate mismatch enumeration
for the `M2` certificate. -/
theorem not_foot_B2 {gates : List Gate}
    (hmis2 : ∀ g ∈ gates,
      18375058 % Nat.gcd g.slope M2 ≠ g.constant % Nat.gcd g.slope M2)
    (u : ℕ) : ¬ Foot gates (B2 u) :=
  not_foot_of_certificate M2_dvd_step2 (B2_mod_M2 0) hmis2 u

/-- `¬Shield (B1 u)` and `¬Shield (B2 u)` for all `u`, given the two
mismatch enumerations and the ledger Shield ⇒ Foot route. -/
theorem not_shield_B1_B2 {gates : List Gate} {Shield : ℕ → Prop}
    (hmis1 : ∀ g ∈ gates,
      1724050 % Nat.gcd g.slope M1 ≠ g.constant % Nat.gcd g.slope M1)
    (hmis2 : ∀ g ∈ gates,
      18375058 % Nat.gcd g.slope M2 ≠ g.constant % Nat.gcd g.slope M2)
    (hShieldFoot : ∀ b, Shield b → Foot gates b) (u : ℕ) :
    ¬ Shield (B1 u) ∧ ¬ Shield (B2 u) :=
  ⟨fun h => not_foot_B1 hmis1 u (hShieldFoot _ h),
   fun h => not_foot_B2 hmis2 u (hShieldFoot _ h)⟩

/-- Fee in its exact shape: `2^30` if Shield, else
`2^(96 + 32 * grade)`. -/
def fee (shield : Bool) (g : ℕ) : ℕ :=
  if shield then 2 ^ 30 else 2 ^ (96 + 32 * g)

/-- Rate: `1` if Discounted, else `K * fee`, `K ≥ 2`. -/
def rate (disc shield : Bool) (g K : ℕ) : ℕ :=
  if disc then 1 else K * fee shield g

/-- Previous rank: `b` under Certificate, else `rate * b`. -/
def prev (cert disc shield : Bool) (g K b : ℕ) : ℕ :=
  if cert then b else rate disc shield g K * b

theorem fee_eq_of_not_shield {g : ℕ} :
    fee false g = 2 ^ (96 + 32 * g) := rfl

theorem fee_ge (g : ℕ) : 2 ^ 96 ≤ fee false g := by
  unfold fee
  simp only [Bool.false_eq_true, ite_false]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem rate_eq_one_iff {disc : Bool} {g K : ℕ} (hK : 2 ≤ K) :
    rate disc false g K = 1 ↔ disc = true := by
  cases disc with
  | true => simp [rate]
  | false =>
    simp only [rate, Bool.false_eq_true, ite_false, Bool.false_eq_true,
      iff_false]
    have h := fee_ge g
    have hmul : 2 * 2 ^ 96 ≤ K * fee false g := Nat.mul_le_mul hK h
    omega

/-- Simplified prev comparison with Shield false on both sides:
`prev B1 < prev B2` iff `Cert B1 ∨ Disc B1 ∨
(¬Cert B2 ∧ ¬Disc B2 ∧ g1 ≤ g2)`. -/
theorem prev_lt_iff {c1 d1 c2 d2 : Bool} {g1 g2 K u : ℕ} (hK : 2 ≤ K) :
    prev c1 d1 false g1 K (B1 u) < prev c2 d2 false g2 K (B2 u) ↔
      c1 = true ∨ d1 = true ∨
        (c2 = false ∧ d2 = false ∧ g1 ≤ g2) := by
  have hB1 : 0 < B1 u := B1_pos u
  have hlt : B1 u < B2 u := B1_lt_B2 u
  have h5 : B2 u < 5 * B1 u := B2_lt_five_mul_B1 u
  have hf1 : 2 ^ 96 ≤ fee false g1 := fee_ge g1
  have hf2 : 2 ^ 96 ≤ fee false g2 := fee_ge g2
  have hf1pos : 0 < fee false g1 := lt_of_lt_of_le (by norm_num) hf1
  have hf2pos : 0 < fee false g2 := lt_of_lt_of_le (by norm_num) hf2
  have hbig2 : B1 u < K * fee false g2 * B2 u := by
    calc B1 u < B2 u := hlt
      _ ≤ (K * fee false g2) * B2 u :=
          Nat.le_mul_of_pos_left _ (by positivity)
      _ = K * fee false g2 * B2 u := by ring
  have hbig1 : B2 u < K * fee false g1 * B1 u := by
    have hKfee : 5 ≤ K * fee false g1 :=
      le_trans (by norm_num) (Nat.mul_le_mul hK hf1)
    calc B2 u < 5 * B1 u := h5
      _ ≤ (K * fee false g1) * B1 u :=
          Nat.mul_le_mul_right _ hKfee
      _ = K * fee false g1 * B1 u := by ring
  unfold prev rate
  cases c1 with
  | true =>
    simp only [ite_true, true_or, iff_true]
    cases c2 with
    | true => simp only [ite_true]; exact hlt
    | false =>
      cases d2 with
      | true => simp only [Bool.false_eq_true, ite_false, ite_true,
          one_mul]; exact hlt
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact hbig2
  | false =>
    cases d1 with
    | true =>
      simp only [Bool.false_eq_true, ite_false, ite_true, one_mul,
        or_true, true_or, iff_true]
      cases c2 with
      | true => simp only [ite_true]; exact hlt
      | false =>
        cases d2 with
        | true => simp only [Bool.false_eq_true, ite_false, ite_true,
            one_mul]; exact hlt
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact hbig2
    | false =>
      simp only [Bool.false_eq_true, ite_false, false_or]
      cases c2 with
      | true =>
        simp only [ite_true, Bool.true_eq_false, false_and, iff_false]
        exact fun h => absurd h (not_lt_of_gt hbig1)
      | false =>
        cases d2 with
        | true =>
          simp only [Bool.false_eq_true, ite_false, ite_true, one_mul,
            Bool.true_eq_false, and_false, false_and, iff_false]
          exact fun h => absurd h (not_lt_of_gt hbig1)
        | false =>
          simp only [Bool.false_eq_true, ite_false, true_and]
          constructor
          · intro h
            by_contra hgt
            push Not at hgt
            have hfee : 2 ^ 32 * fee false g2 ≤ fee false g1 := by
              unfold fee
              simp only [Bool.false_eq_true, ite_false]
              rw [← Nat.pow_add]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have hfee' : 5 * fee false g2 ≤ fee false g1 :=
              le_trans (Nat.mul_le_mul_right _ (by norm_num)) hfee
            have hlt2 : K * fee false g2 * B2 u <
                K * fee false g1 * B1 u := by
              calc K * fee false g2 * B2 u
                  < K * fee false g2 * (5 * B1 u) :=
                    Nat.mul_lt_mul_of_pos_left h5 (by positivity)
                _ = K * (5 * fee false g2) * B1 u := by ring
                _ ≤ K * fee false g1 * B1 u :=
                    Nat.mul_le_mul_right _
                      (Nat.mul_le_mul_left K hfee')
            exact absurd h (not_lt_of_gt hlt2)
          · intro hle
            have hfee : fee false g1 ≤ fee false g2 := by
              unfold fee
              simp only [Bool.false_eq_true, ite_false]
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
            calc K * fee false g1 * B1 u
                ≤ K * fee false g2 * B1 u :=
                  Nat.mul_le_mul_right _
                    (Nat.mul_le_mul_left K hfee)
              _ < K * fee false g2 * B2 u :=
                  Nat.mul_lt_mul_of_pos_left hlt (by positivity)

/-- The S bad case: `¬prev< ∧ (Live B1 ∨ ¬Supp)`. -/
def BadCase (c1 d1 c2 d2 : Bool) (g1 g2 K u : ℕ)
    (Live Supp : Prop) : Prop :=
  ¬ prev c1 d1 false g1 K (B1 u) < prev c2 d2 false g2 K (B2 u) ∧
    (Live ∨ ¬ Supp)

theorem badCase_iff {c1 d1 c2 d2 : Bool} {g1 g2 K u : ℕ} (hK : 2 ≤ K)
    {Live Supp : Prop} :
    BadCase c1 d1 c2 d2 g1 g2 K u Live Supp ↔
      c1 = false ∧ d1 = false ∧
        (c2 = true ∨ d2 = true ∨ g2 < g1) ∧ (Live ∨ ¬ Supp) := by
  unfold BadCase
  rw [prev_lt_iff hK]
  constructor
  · rintro ⟨h, hLS⟩
    push Not at h
    obtain ⟨hc1, hd1, hrest⟩ := h
    refine ⟨by simpa using hc1, by simpa using hd1, ?_, hLS⟩
    by_cases hc2 : c2 = true
    · exact Or.inl hc2
    · by_cases hd2 : d2 = true
      · exact Or.inr (Or.inl hd2)
      · refine Or.inr (Or.inr ?_)
        by_contra hle
        exact hle (hrest (by simpa using hc2) (by simpa using hd2))
  · rintro ⟨hc1, hd1, hrest, hLS⟩
    refine ⟨?_, hLS⟩
    rintro (h | h | ⟨hc2, hd2, hle⟩)
    · rw [hc1] at h; exact Bool.false_ne_true h
    · rw [hd1] at h; exact Bool.false_ne_true h
    · rcases hrest with h | h | h
      · rw [hc2] at h; exact Bool.false_ne_true h
      · rw [hd2] at h; exact Bool.false_ne_true h
      · omega

/-- Grade of `idx (B1 u)`, period 81. -/
def grade1List : List ℕ :=
  [1, 1, 3, 1, 1, 1, 1, 4, 1, 1, 1, 1, 3, 1, 3, 6, 1, 2, 2, 1, 1, 2,
   4, 1, 3, 1, 1, 1, 3, 3, 2, 1, 2, 2, 1, 1, 1, 1, 1, 3, 6, 2, 6, 2,
   1, 2, 3, 1, 2, 1, 1, 1, 1, 4, 2, 6, 1, 1, 1, 1, 6, 3, 1, 2, 1, 1,
   2, 1, 2, 1, 1, 2, 1, 6, 1, 1, 1, 6, 1, 1, 4]

/-- Grade of `idx (B2 u)`, period 9. -/
def grade2List : List ℕ := [1, 6, 1, 1, 3, 6, 1, 1, 3]

def grade1 (u : ℕ) : ℕ := grade1List.getD (u % 81) 0

def grade2 (u : ℕ) : ℕ := grade2List.getD (u % 9) 0

/-- The 24 grade-unfavourable classes `u mod 81` with `g1 > g2`. -/
def unfavourable : List ℕ :=
  [2, 7, 12, 15, 18, 21, 22, 24, 29, 30, 33, 39, 40, 42, 43, 45,
   48, 53, 54, 60, 61, 63, 66, 80]

theorem unfavourable_filter :
    (List.range 81).filter (fun u => grade2 u < grade1 u) =
      unfavourable := by
  decide

theorem unfavourable_length : unfavourable.length = 24 := rfl

theorem grade_gt_of_unfavourable {u : ℕ} (hu : u % 81 ∈ unfavourable) :
    grade2 u < grade1 u := by
  have h : ∀ v < 81, v ∈ unfavourable → grade2 v < grade1 v := by
    decide
  have h1 : grade1 u = grade1 (u % 81) := by
    unfold grade1; rw [Nat.mod_mod]
  have h2 : grade2 u = grade2 (u % 81) := by
    unfold grade2
    have : u % 9 = (u % 81) % 9 := by omega
    rw [this]
  rw [h1, h2]
  exact h (u % 81) (Nat.mod_lt u (by norm_num)) hu

theorem grade_le_of_favourable {u : ℕ} (hu : u % 81 ∉ unfavourable) :
    grade1 u ≤ grade2 u := by
  have h : ∀ v < 81, v ∉ unfavourable → grade1 v ≤ grade2 v := by
    decide
  have h1 : grade1 u = grade1 (u % 81) := by
    unfold grade1; rw [Nat.mod_mod]
  have h2 : grade2 u = grade2 (u % 81) := by
    unfold grade2
    have : u % 9 = (u % 81) % 9 := by omega
    rw [this]
  rw [h1, h2]
  exact h (u % 81) (Nat.mod_lt u (by norm_num)) hu

/-- On the 24 unfavourable classes the grade disjunct is automatic:
`prev<` iff `Cert B1 ∨ Disc B1`, and the bad case is exactly
`¬Cert B1 ∧ ¬Disc B1 ∧ (Live B1 ∨ ¬Supp)`. -/
theorem prev_lt_iff_unfavourable {c1 d1 c2 d2 : Bool} {K u : ℕ}
    (hK : 2 ≤ K) (hu : u % 81 ∈ unfavourable) :
    prev c1 d1 false (grade1 u) K (B1 u) <
        prev c2 d2 false (grade2 u) K (B2 u) ↔
      c1 = true ∨ d1 = true := by
  rw [prev_lt_iff hK]
  have hgt := grade_gt_of_unfavourable hu
  constructor
  · rintro (h | h | ⟨-, -, hle⟩)
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem badCase_iff_unfavourable {c1 d1 c2 d2 : Bool} {K u : ℕ}
    (hK : 2 ≤ K) (hu : u % 81 ∈ unfavourable) {Live Supp : Prop} :
    BadCase c1 d1 c2 d2 (grade1 u) (grade2 u) K u Live Supp ↔
      c1 = false ∧ d1 = false ∧ (Live ∨ ¬ Supp) := by
  rw [badCase_iff hK]
  have hgt := grade_gt_of_unfavourable hu
  constructor
  · rintro ⟨hc1, hd1, -, hLS⟩
    exact ⟨hc1, hd1, hLS⟩
  · rintro ⟨hc1, hd1, hLS⟩
    exact ⟨hc1, hd1, Or.inr (Or.inr hgt), hLS⟩

/-- On the other 57 classes the bad case additionally requires
`Cert B2 ∨ Disc B2`. -/
theorem badCase_iff_favourable {c1 d1 c2 d2 : Bool} {K u : ℕ}
    (hK : 2 ≤ K) (hu : u % 81 ∉ unfavourable) {Live Supp : Prop} :
    BadCase c1 d1 c2 d2 (grade1 u) (grade2 u) K u Live Supp ↔
      c1 = false ∧ d1 = false ∧ (c2 = true ∨ d2 = true) ∧
        (Live ∨ ¬ Supp) := by
  rw [badCase_iff hK]
  have hle := grade_le_of_favourable hu
  constructor
  · rintro ⟨hc1, hd1, hrest, hLS⟩
    refine ⟨hc1, hd1, ?_, hLS⟩
    rcases hrest with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rintro ⟨hc1, hd1, hrest, hLS⟩
    refine ⟨hc1, hd1, ?_, hLS⟩
    rcases hrest with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

#print axioms not_foot_of_certificate
#print axioms not_shield_B1_B2
#print axioms prev_lt_iff
#print axioms badCase_iff
#print axioms badCase_iff_unfavourable
#print axioms badCase_iff_favourable

end NotShieldS
