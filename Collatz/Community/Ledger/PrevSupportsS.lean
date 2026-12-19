import Mathlib.Tactic.Ring

/-!
# Prev/Supports reductions + Guard/OwnOne/not-Six on family S (abstract core)

Formalizes jackrichardson's note `n-86e7858028` (Theorems 1(1)-(4)
reductions and Theorem 2 residue fields).  This is
verification/formalization of that argument, not a new mechanism, and
it discharges neither row-314 callback.

Family S, for `u ≥ 0`:
`h1 u = 79714 + 147456u`, `h2 u = 358714 + 663552u`,
`B1 u = 22957714 + 42467328u = 82 + 288 * h1 u`,
`B2 u = 103309714 + 191102976u = 82 + 288 * h2 u`, `2 * B2 = 9 * B1 + 2`.

The ledger notions enter through their exact shapes, as explicit
hypotheses (the same abstraction pattern as the other post-triage
cores):

* `Supports W x cap`: for every `T`-invariant predicate `P`, `Q P x`
  follows from `Q P y` at all positive `y ≡ 1 (mod 9)` with
  `W y < cap` (the request form of
  `Row314CertifiedBudgetRank.Supports`), where `Q P b := P b ↔ P (9b-1)`;
* `Certificate old b := Supports old b b` (budget `b` itself);
* `prev ≤ old` pointwise and the floor `B2 u ≤ prev (B2 u)`
  (`Row314PrepaidRank.physical`/`le_old` conclusions);
* `prev b = b` under `Certificate old b` (the `at_prepaid`
  conclusion), used only for the `prev B1 < prev B2` conclusion;
* the transport contacts `T^[14] (B2 u) = T^[15] (B1 u)` and
  `T^[18] (9 * B2 u - 1) = T^[19] (9 * B1 u - 1)` (formalized in
  `Row314TransportFamily`), used only through the derived
  `Q P (B1 u) ↔ Q P (B2 u)` for `T`-invariant `P`;
* `Guard`/`OwnOne`/`Six` are stated in their exact ledger shapes
  (`Row314SeedContraction.Live314`, `Row314OwnTwoLift.OwnOne`,
  `Row314CompSixCuts.Six`) and proved for all `u` by residues.

Conclusions: `Certificate old (B1 u)` gives both
`prev (B1 u) < prev (B2 u)` and `Supports prev (B1 u) (prev (B2 u))`;
`prev (B1 u) < prev (B2 u)` alone gives the Supports (self-request);
`Certificate old (B2 u)` plus the contacts gives the Supports.
Hence failure of the Supports forces no Certificate at either end and
no `prev` inequality; and in the bad case (`prev (B1 u) = old (B1 u)
= rate * B1 u`, no `prev` inequality) the rate is at least 5.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B)` obligation at
`Row314ResidualBuyerRank.rank` (`open_steps_iff`): it decides exactly
when the explicit family S is removed.  Remaining explicit links:
identification of `old`/`prev`/`Certificate`/`Supports`/`Q`/`T`/
`Guard`/`OwnOne`/`Six` with the landed ledger definitions, the
`prev ≤ old`/floor/`at_prepaid` conclusions there, the contacts,
evaluation of Certificate/Discounted/rate at `B1`/`B2`, the remaining
Source fields at `h1`/`h2`, both callbacks, and ChartAsk.  Neither
callback is discharged and Collatz is not proved.
-/

namespace PrevSupportsS

/-- The shortcut Collatz step on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The comparison predicate `P b ↔ P (9b - 1)`. -/
def Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9 * b - 1)

def h1 (u : ℕ) : ℕ := 79714 + 147456 * u

def h2 (u : ℕ) : ℕ := 358714 + 663552 * u

def B1 (u : ℕ) : ℕ := 22957714 + 42467328 * u

def B2 (u : ℕ) : ℕ := 103309714 + 191102976 * u

theorem B1_eq_parent (u : ℕ) : B1 u = 82 + 288 * h1 u := by
  unfold B1 h1; ring

theorem B2_eq_parent (u : ℕ) : B2 u = 82 + 288 * h2 u := by
  unfold B2 h2; ring

theorem two_mul_B2 (u : ℕ) : 2 * B2 u = 9 * B1 u + 2 := by
  unfold B1 B2; ring

theorem B1_lt_B2 (u : ℕ) : B1 u < B2 u := by
  unfold B1 B2; omega

theorem B1_pos (u : ℕ) : 0 < B1 u := by unfold B1; omega

theorem B1_mod_nine (u : ℕ) : B1 u % 9 = 1 := by unfold B1; omega

theorem B2_mod_nine (u : ℕ) : B2 u % 9 = 1 := by unfold B2; omega

/-- Request-form Supports: `Q P x` from `Q P y` at all positive
`y ≡ 1 (mod 9)` with `W y < cap`, for `T`-invariant `P`. -/
def Supports (W : ℕ → ℕ) (x cap : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (T n)) →
    (∀ y, 0 < y → y % 9 = 1 → W y < cap → Q P y) → Q P x

/-- Certificate: the comparison at `b` with absolute budget `b`. -/
def Certificate (old : ℕ → ℕ) (b : ℕ) : Prop := Supports old b b

/-- Guard, in the exact `Row314SeedContraction.Live314` shape. -/
def Guard (h : ℕ) : Prop :=
  ¬ (2 ^ 6 ∣ 46 + 162 * h ∨ 2 ^ 7 ∣ 56 + 216 * h ∨
    ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
      (3 ^ (g + 8) * w) % 32 = 19)

/-- OwnOne, in the exact `Row314OwnTwoLift.OwnOne` shape. -/
def OwnOne (b : ℕ) : Prop := b % 576 = 82 ∧ b % 147456 ≠ 65170

/-- Six, in the exact `Row314CompSixCuts.Six` shape. -/
def Six (h : ℕ) : Prop :=
  ∃ t, h = 226 + 512 * t ∨ h = 307 + 2048 * t ∨ h = 4775 + 8192 * t ∨
    h = 6661 + 9216 * t ∨ h = 3921 + 20736 * t ∨ h = 937 + 73728 * t

/-- Every even `h` is Guard: both divisibility clauses fail by
residue, and the existential clause would force `4^11 ∣ 864h - 32`
with `864h - 32 ≡ 32 (mod 64)`. -/
theorem guard_of_even {h : ℕ} (heven : h % 2 = 0) : Guard h := by
  obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t := ⟨h / 2, by omega⟩
  rintro (own | comp | ⟨g, w, e, _⟩)
  · obtain ⟨a, ha⟩ := own; omega
  · obtain ⟨a, ha⟩ := comp; omega
  · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    rw [hz] at e
    omega

theorem guard_h1 (u : ℕ) : Guard (h1 u) :=
  guard_of_even (by unfold h1; omega)

theorem guard_h2 (u : ℕ) : Guard (h2 u) :=
  guard_of_even (by unfold h2; omega)

theorem ownOne_B1 (u : ℕ) : OwnOne (B1 u) := by
  unfold OwnOne B1; omega

theorem ownOne_B2 (u : ℕ) : OwnOne (B2 u) := by
  unfold OwnOne B2; omega

theorem not_six_h1 (u : ℕ) : ¬ Six (h1 u) := by
  rintro ⟨t, e | e | e | e | e | e⟩ <;> unfold h1 at e <;> omega

theorem not_six_h2 (u : ℕ) : ¬ Six (h2 u) := by
  rintro ⟨t, e | e | e | e | e | e⟩ <;> unfold h2 at e <;> omega

theorem h1_mod (u : ℕ) : h1 u % 32768 ≠ 20871 := by unfold h1; omega

theorem h2_mod (u : ℕ) : h2 u % 32768 ≠ 20871 := by unfold h2; omega

/-- Self-request: an eligible point below the cap supports itself. -/
theorem supports_self {W : ℕ → ℕ} {x cap : ℕ}
    (hx : 0 < x) (hx9 : x % 9 = 1) (hlt : W x < cap) :
    Supports W x cap :=
  fun _P _inv below => below x hx hx9 hlt

variable {old prev : ℕ → ℕ} {u : ℕ}

/-- Theorem 1(1), Supports half: `Certificate old (B1 u)` gives
`Supports prev (B1 u) (prev (B2 u))`, using `prev ≤ old` and the
floor at `B2 u`. -/
theorem supports_of_certificate_B1
    (prev_le_old : ∀ y, prev y ≤ old y)
    (floor2 : B2 u ≤ prev (B2 u))
    (cert : Certificate old (B1 u)) :
    Supports prev (B1 u) (prev (B2 u)) := by
  intro P inv below
  apply cert P inv
  intro y hy hy9 hlt
  apply below y hy hy9
  have h1 := prev_le_old y
  have h2 := B1_lt_B2 u
  omega

/-- Theorem 1(1), comparison half: with `prev (B1 u) = B1 u` under
the Certificate (the `at_prepaid` conclusion), `prev (B1 u) <
prev (B2 u)`. -/
theorem prev_lt_of_certificate_B1
    (floor2 : B2 u ≤ prev (B2 u))
    (at_prepaid : Certificate old (B1 u) → prev (B1 u) = B1 u)
    (cert : Certificate old (B1 u)) :
    prev (B1 u) < prev (B2 u) := by
  rw [at_prepaid cert]
  have h2 := B1_lt_B2 u
  omega

/-- Theorem 1(2): `prev (B1 u) < prev (B2 u)` alone gives the
Supports, by self-request at `B1 u`. -/
theorem supports_of_prev_lt
    (hlt : prev (B1 u) < prev (B2 u)) :
    Supports prev (B1 u) (prev (B2 u)) :=
  supports_self (B1_pos u) (B1_mod_nine u) hlt

/-- A `T`-invariant predicate is invariant under every iterate. -/
theorem invariant_iterate {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (T n)) (j x : ℕ) : P x ↔ P (T^[j] x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih (T x))

/-- The transport contacts give `Q P (B1 u) ↔ Q P (B2 u)` for every
`T`-invariant `P`. -/
theorem q_iff_of_contacts
    (lower : T^[14] (B2 u) = T^[15] (B1 u))
    (upper : T^[18] (9 * B2 u - 1) = T^[19] (9 * B1 u - 1))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) :
    Q P (B1 u) ↔ Q P (B2 u) := by
  have hlow : P (B1 u) ↔ P (B2 u) := by
    rw [invariant_iterate inv 15 (B1 u), ← lower,
      ← invariant_iterate inv 14 (B2 u)]
  have hup : P (9 * B1 u - 1) ↔ P (9 * B2 u - 1) := by
    rw [invariant_iterate inv 19 (9 * B1 u - 1), ← upper,
      ← invariant_iterate inv 18 (9 * B2 u - 1)]
  exact iff_congr hlow hup

/-- Theorem 1(3): `Certificate old (B2 u)` plus the transport
contacts gives `Supports prev (B1 u) (prev (B2 u))`. -/
theorem supports_of_certificate_B2
    (prev_le_old : ∀ y, prev y ≤ old y)
    (floor2 : B2 u ≤ prev (B2 u))
    (lower : T^[14] (B2 u) = T^[15] (B1 u))
    (upper : T^[18] (9 * B2 u - 1) = T^[19] (9 * B1 u - 1))
    (cert : Certificate old (B2 u)) :
    Supports prev (B1 u) (prev (B2 u)) := by
  intro P inv below
  rw [q_iff_of_contacts lower upper inv]
  apply cert P inv
  intro y hy hy9 hlt
  apply below y hy hy9
  have h1 := prev_le_old y
  omega

/-- Contrapositive package: failure of the Supports forces no
Certificate at either end and no `prev` inequality. -/
theorem not_supports_forces
    (prev_le_old : ∀ y, prev y ≤ old y)
    (floor2 : B2 u ≤ prev (B2 u))
    (lower : T^[14] (B2 u) = T^[15] (B1 u))
    (upper : T^[18] (9 * B2 u - 1) = T^[19] (9 * B1 u - 1))
    (hnot : ¬ Supports prev (B1 u) (prev (B2 u))) :
    ¬ Certificate old (B1 u) ∧ ¬ Certificate old (B2 u) ∧
      ¬ prev (B1 u) < prev (B2 u) :=
  ⟨fun cert => hnot (supports_of_certificate_B1 prev_le_old floor2 cert),
   fun cert => hnot (supports_of_certificate_B2 prev_le_old floor2
     lower upper cert),
   fun hlt => hnot (supports_of_prev_lt hlt)⟩

/-- Theorem 1(4), rate bound: in the bad case `prev (B1 u) =
old (B1 u) = rate * B1 u` with no `prev` inequality, `5 ≤ rate`,
since `2 * B2 u = 9 * B1 u + 2`. -/
theorem bad_case_rate_ge_five {rate : ℕ}
    (floor2 : B2 u ≤ prev (B2 u))
    (prev_eq_old : prev (B1 u) = old (B1 u))
    (old_eq : old (B1 u) = rate * B1 u)
    (hnot : ¬ prev (B1 u) < prev (B2 u)) :
    5 ≤ rate := by
  by_contra hrate
  apply hnot
  rw [prev_eq_old, old_eq]
  have hB := B1_pos u
  have h2 := two_mul_B2 u
  have hle : rate * B1 u ≤ 4 * B1 u :=
    Nat.mul_le_mul_right (B1 u) (by omega)
  omega

#print axioms guard_h1
#print axioms guard_h2
#print axioms ownOne_B1
#print axioms ownOne_B2
#print axioms not_six_h1
#print axioms not_six_h2
#print axioms supports_of_certificate_B1
#print axioms prev_lt_of_certificate_B1
#print axioms supports_of_prev_lt
#print axioms q_iff_of_contacts
#print axioms supports_of_certificate_B2
#print axioms not_supports_forces
#print axioms bad_case_rate_ge_five

end PrevSupportsS
