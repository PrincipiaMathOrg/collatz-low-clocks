import Mathlib.Tactic.Ring

/-!
# Off-Foot Supports is exactly the Remaining instance (abstract core)

Formalizes jackrichardson's note `n-ff40671637`.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

The depth-12 family is
`C z = 951038002 + 1266637395197952 * z` and
`B z = 964013266 + 1283918464548864 * z = 82 + 288 * h z` with
`h z = 3347268 + 4458050224128 * z` even.

The ledger notions enter through their exact shapes, as explicit
hypotheses (the same abstraction pattern as the other post-triage
cores):

* `Supports W x cap`: for every `T`-invariant predicate `P`, `Q P x`
  follows from `Q P y` at all positive `y ≡ 1 (mod 9)` with
  `W y < cap` (the request form of
  `Row314CertifiedBudgetRank.Supports`);
* contacts `Q P (C z) ↔ Q P (B z)` for `T`-invariant `P`;
* `rank (B z) = 2 * previous (B z) + 1` (the `at_protected` conclusion
  under `Live (B z)`);
* the ceiling `rank y ≤ 2 * previous y + 1` for all `y`;
* the weight dichotomy at every `y`: either
  `rank y = 2 * previous y + 1` (not Discounted), or
  `rank y = 2 * b` for some budget `b` with
  `Supports previous y b` (Discounted).

From these we prove the three-way equivalence of `n-ff40671637`:
(i) `Supports previous (C z) (previous (B z))`,
(ii) the Remaining instance at `B z`:
`∀ P` `T`-invariant, `Below rank P (B z) → Q P (B z)`,
(iii) the previous-below request form at `B z`.
In particular off-Foot admission of the depth-12 edge for a Source
buyer is exactly that buyer's Remaining/callback instance, not a
weaker obligation; the Discounted budget in the proof satisfies
`budget ≤ previous (B z)` whenever `rank y < rank (B z)`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B z)` obligation at
`Row314ResidualBuyerRank.rank` (`open_steps_iff`).  Remaining explicit
links: identification of `previous`/`rank`/`budget`/`Supports`/`Q`/
`Tinv`/`Live`/`Source` with the landed
`Row314CertifiedBudgetRank` / `Row314ResidualBuyerRank` definitions,
the contacts, `at_protected` under `Live (B z)`, the ceiling and
weight dichotomy there, `Source h z` placing `B z` in Remaining's
scope, Certificate old `C`/`B`, a wider donor, both callbacks, and
ChartAsk.  Neither callback is discharged and Collatz is not proved.
-/

namespace OffFootSupportsRemaining

/-- The depth-12 donor progression. -/
def C (z : ℕ) : ℕ := 951038002 + 1266637395197952 * z

/-- The depth-12 buyer progression. -/
def B (z : ℕ) : ℕ := 964013266 + 1283918464548864 * z

/-- The buyer parent coordinate: `B z = 82 + 288 * h z`. -/
def h (z : ℕ) : ℕ := 3347268 + 4458050224128 * z

theorem C_lt_B (z : ℕ) : C z < B z := by
  unfold C B
  omega

theorem C_mod_nine (z : ℕ) : C z % 9 = 1 := by
  unfold C
  omega

theorem B_mod_nine (z : ℕ) : B z % 9 = 1 := by
  unfold B
  omega

theorem B_eq_parent (z : ℕ) : B z = 82 + 288 * h z := by
  unfold B h
  ring

theorem h_even (z : ℕ) : h z % 2 = 0 := by
  unfold h
  omega

theorem B_mod_576 (z : ℕ) : B z % 576 = 82 := by
  unfold B
  omega

/-- Request-form Supports: `Q P x` from `Q P y` at all positive
`y ≡ 1 (mod 9)` with `W y < cap`, for `T`-invariant `P`. -/
def Supports (Tinv : (ℕ → Prop) → Prop) (Q : (ℕ → Prop) → ℕ → Prop)
    (W : ℕ → ℕ) (x cap : ℕ) : Prop :=
  ∀ P, Tinv P → (∀ y, 0 < y → y % 9 = 1 → W y < cap → Q P y) → Q P x

/-- The Below-rank request hypothesis at `b`. -/
def Below (Q : (ℕ → Prop) → ℕ → Prop) (rank : ℕ → ℕ)
    (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ y, 0 < y → y % 9 = 1 → rank y < rank b → Q P y

/-- The Remaining instance at `b` (the `¬Purchased` hypothesis of
Remaining is not needed for the equivalence). -/
def RemainingInstance (Tinv : (ℕ → Prop) → Prop)
    (Q : (ℕ → Prop) → ℕ → Prop) (rank : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ P, Tinv P → Below Q rank P b → Q P b

/-- The previous-below request form at `b`. -/
def RequestForm (Tinv : (ℕ → Prop) → Prop)
    (Q : (ℕ → Prop) → ℕ → Prop) (previous : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ P, Tinv P →
    (∀ y, 0 < y → y % 9 = 1 → previous y < previous b → Q P y) → Q P b

variable {Tinv : (ℕ → Prop) → Prop} {Q : (ℕ → Prop) → ℕ → Prop}
  {previous rank : ℕ → ℕ} {z : ℕ}

/-- (i) ↔ (iii): Supports at the donor is the request form at the
buyer, via the contacts. -/
theorem supports_iff_requestForm
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z))) :
    Supports Tinv Q previous (C z) (previous (B z)) ↔
      RequestForm Tinv Q previous (B z) := by
  constructor
  · intro hsup P hP hreq
    exact (contacts P hP).mp (hsup P hP hreq)
  · intro hreq P hP hbelow
    exact (contacts P hP).mpr (hreq P hP hbelow)

/-- (iii) → (ii): previous-below requests are supplied by Below-rank
requests, using the ceiling `rank y ≤ 2 * previous y + 1` and
`rank (B z) = 2 * previous (B z) + 1`. -/
theorem remaining_of_requestForm
    (rankB : rank (B z) = 2 * previous (B z) + 1)
    (ceiling : ∀ y, rank y ≤ 2 * previous y + 1)
    (hreq : RequestForm Tinv Q previous (B z)) :
    RemainingInstance Tinv Q rank (B z) := by
  intro P hP hbelow
  apply hreq P hP
  intro y hy0 hy9 hyprev
  apply hbelow y hy0 hy9
  have h1 := ceiling y
  omega

/-- The Discounted budget bound: if `rank y = 2 * b` and
`rank y < rank (B z) = 2 * previous (B z) + 1`, then
`b ≤ previous (B z)`. -/
theorem budget_le_of_rank_lt
    (rankB : rank (B z) = 2 * previous (B z) + 1)
    {y b : ℕ} (hrank : rank y = 2 * b) (hlt : rank y < rank (B z)) :
    b ≤ previous (B z) := by
  omega

/-- (ii) → (iii): Below-rank requests follow from previous-below
requests, by the weight dichotomy.  In the Discounted case
`Supports previous y b` has its requests `previous c < b` supplied
since `b ≤ previous (B z)`. -/
theorem requestForm_of_remaining
    (rankB : rank (B z) = 2 * previous (B z) + 1)
    (dichotomy : ∀ y, rank y = 2 * previous y + 1 ∨
      ∃ b, rank y = 2 * b ∧ Supports Tinv Q previous y b)
    (hrem : RemainingInstance Tinv Q rank (B z)) :
    RequestForm Tinv Q previous (B z) := by
  intro P hP hreq
  apply hrem P hP
  intro y hy0 hy9 hyrank
  rcases dichotomy y with hnd | ⟨b, hrank, hsup⟩
  · -- Not Discounted: `previous y < previous (B z)`.
    apply hreq y hy0 hy9
    omega
  · -- Discounted: supply the Supports requests from `hreq`.
    have hb : b ≤ previous (B z) :=
      budget_le_of_rank_lt rankB hrank hyrank
    exact hsup P hP (fun c hc0 hc9 hcb =>
      hreq c hc0 hc9 (by omega))

/-- Main equivalence of `n-ff40671637`: (i) Supports at the donor,
(ii) the Remaining instance at the buyer, and (iii) the
previous-below request form are all equivalent. -/
theorem supports_iff_remaining_iff_requestForm
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z)))
    (rankB : rank (B z) = 2 * previous (B z) + 1)
    (ceiling : ∀ y, rank y ≤ 2 * previous y + 1)
    (dichotomy : ∀ y, rank y = 2 * previous y + 1 ∨
      ∃ b, rank y = 2 * b ∧ Supports Tinv Q previous y b) :
    (Supports Tinv Q previous (C z) (previous (B z)) ↔
      RemainingInstance Tinv Q rank (B z)) ∧
    (RemainingInstance Tinv Q rank (B z) ↔
      RequestForm Tinv Q previous (B z)) := by
  have h13 := supports_iff_requestForm (previous := previous) (z := z) contacts
  have h32 : RequestForm Tinv Q previous (B z) →
      RemainingInstance Tinv Q rank (B z) :=
    remaining_of_requestForm rankB ceiling
  have h23 : RemainingInstance Tinv Q rank (B z) →
      RequestForm Tinv Q previous (B z) :=
    requestForm_of_remaining rankB dichotomy
  exact ⟨⟨fun hs => h32 (h13.mp hs), fun hr => h13.mpr (h23 hr)⟩,
    ⟨h23, h32⟩⟩

/-- Consumer with `Live (B z)` explicit: if `Live` gives the protected
rank formula (the `at_protected` conclusion), then Supports at the
donor is exactly the Remaining instance at the buyer.  For a Source
buyer this is that buyer's callback instance, so off-Foot admission
is not a weaker obligation. -/
theorem supports_iff_remaining_of_live
    {Live : ℕ → Prop}
    (contacts : ∀ P, Tinv P → (Q P (C z) ↔ Q P (B z)))
    (at_protected : Live (B z) → rank (B z) = 2 * previous (B z) + 1)
    (ceiling : ∀ y, rank y ≤ 2 * previous y + 1)
    (dichotomy : ∀ y, rank y = 2 * previous y + 1 ∨
      ∃ b, rank y = 2 * b ∧ Supports Tinv Q previous y b)
    (hlive : Live (B z)) :
    Supports Tinv Q previous (C z) (previous (B z)) ↔
      RemainingInstance Tinv Q rank (B z) :=
  (supports_iff_remaining_iff_requestForm contacts
    (at_protected hlive) ceiling dichotomy).1

#print axioms C_lt_B
#print axioms B_eq_parent
#print axioms supports_iff_requestForm
#print axioms remaining_of_requestForm
#print axioms budget_le_of_rank_lt
#print axioms requestForm_of_remaining
#print axioms supports_iff_remaining_iff_requestForm
#print axioms supports_iff_remaining_of_live

end OffFootSupportsRemaining
