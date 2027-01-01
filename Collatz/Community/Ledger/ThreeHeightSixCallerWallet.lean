import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-! # Row 303 height six as a composite gate inside a larger caller wallet

`ThreeHeightSixGateCertificates.Leaf.sound` pays `P B ↔ P (9*B-1)` on the source progression of a
valid leaf, provided every helper `n` (positive, `Cheap7`, not `Height6`, `n ≡ 1 mod 9`,
`n ≤ 2^34 * B`) is already paid.  Here the helpers are bought from an *arbitrary* caller `C`:
if the rank `W` charges at most `M * n` on such helpers and `M * 2^34 * B < W C`, then
`TriplingAgreementBelowWith W P C` pays every helper, hence `P B ↔ P (9*B-1)`.  No callback
at `B` is used, so `W B` may be at or above `W C`.

* `of_leaf` : one valid leaf, one cofactor.
* `of_cover` : any coverage of the row (`∀ k, ∃ valid leaf containing 235+1152k`).
* `of_cover_affine` : the pointwise corollary for an affine family `B0 + B1*k` nested in a
  caller family, with the cash inequality checked at intercept and slope.
* `tariff_of_le_companion` : the tariff hypothesis holds with
  `M = 2102928824402888884224` for any `W ≤ ThreeCompanionSevenRank.W` on `Cheap7` helpers
  (in particular for `ThreeCompanionSevenRank.W` itself, `of_cover_companion`).
-/

namespace CollatzConjecture.ThreeHeightSixCallerWallet

open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates
open private w_cheap7_le from Collatz.Community.Ledger.ThreeCompanionSevenRank

/-- The tariff charged on the height-six helpers. -/
def Tariff (W : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ c, Cheap7 c → ¬ Height6 c → 0 < c → c % 9 = 1 → W c ≤ M * c

/-- Complete coverage of row 303 height six (`B = 235+1152k`) by valid leaves. -/
def Covers : Prop :=
  ∀ k : ℕ, ∃ l : Leaf, l.Valid ∧ ∃ k' : ℕ, 235 + 1152 * k = value l.source k'

/-- Coverage by an explicit list of leaves whose periods split `k`. -/
theorem covers_of_list (ls : List Leaf) (valid : ∀ l ∈ ls, l.Valid)
    (split : ∀ k : ℕ, ∃ l ∈ ls, k % l.period = l.seed % l.period ∧ l.seed ≤ k) : Covers := by
  intro k
  obtain ⟨l, mem, hmod, hle⟩ := split k
  refine ⟨l, valid l mem, (k - l.seed) / l.period, ?_⟩
  have hdvd : l.period ∣ k - l.seed := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have h2 : l.period * ((k - l.seed) / l.period) = k - l.seed := Nat.mul_div_cancel' hdvd
  unfold value Leaf.source
  dsimp only
  calc 235 + 1152 * k = 235 + 1152 * l.seed + 1152 * (k - l.seed) := by omega
    _ = 235 + 1152 * l.seed + 1152 * (l.period * ((k - l.seed) / l.period)) := by rw [h2]
    _ = _ := by ring

/-- Helpers of one leaf are paid by any caller whose rank exceeds `M * 2^34 * B`. -/
theorem of_leaf {W : ℕ → ℕ} {M : ℕ} (tariff : Tariff W M)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C : ℕ} (below : TriplingAgreementBelowWith W P C)
    {l : Leaf} (valid : l.Valid) (k : ℕ)
    (cash : M * 2^34 * value l.source k < W C) :
    P (value l.source k) ↔ P (9 * value l.source k - 1) := by
  apply Leaf.sound inv valid k
  intro n cheap away pos unit bound
  apply below n pos unit
  calc W n ≤ M * n := tariff n cheap away pos unit
    _ ≤ M * (2^34 * value l.source k) := Nat.mul_le_mul_left _ bound
    _ = M * 2^34 * value l.source k := by ring
    _ < W C := cash

/-- The whole of row 303 height six, from any caller with enough cash. -/
theorem of_cover {W : ℕ → ℕ} {M : ℕ} (tariff : Tariff W M) (cover : Covers)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C : ℕ} (below : TriplingAgreementBelowWith W P C) (k : ℕ)
    (cash : M * 2^34 * (235 + 1152 * k) < W C) :
    P (235 + 1152 * k) ↔ P (9 * (235 + 1152 * k) - 1) := by
  obtain ⟨l, valid, k', hk⟩ := cover k
  rw [hk] at cash ⊢
  exact of_leaf tariff inv below valid k' cash

/-- The same statement with `B` named and the row condition as `B % 1152 = 235`. -/
theorem of_cover' {W : ℕ → ℕ} {M : ℕ} (tariff : Tariff W M) (cover : Covers)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C B : ℕ} (row : B % 1152 = 235) (below : TriplingAgreementBelowWith W P C)
    (cash : M * 2^34 * B < W C) :
    P B ↔ P (9 * B - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, B = 235 + 1152 * k := ⟨B / 1152, by omega⟩
  exact of_cover tariff cover inv below k cash

/-- Affine families: a family `B0 + B1*k` inside row 303 height six, nested in callers `C k`
whose rank is at least `W0 + W1*k`; the cash inequality is checked at intercept and slope. -/
theorem of_cover_affine {W : ℕ → ℕ} {M : ℕ} (tariff : Tariff W M) (cover : Covers)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C : ℕ → ℕ} {B0 B1 W0 W1 : ℕ}
    (row0 : B0 % 1152 = 235) (row1 : B1 % 1152 = 0)
    (cash0 : M * 2^34 * B0 < W0) (cash1 : M * 2^34 * B1 ≤ W1)
    (k : ℕ) (rank : W0 + W1 * k ≤ W (C k))
    (below : TriplingAgreementBelowWith W P (C k)) :
    P (B0 + B1 * k) ↔ P (9 * (B0 + B1 * k) - 1) := by
  have row : (B0 + B1 * k) % 1152 = 235 := by
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero row1
    rw [hu, Nat.mul_assoc, Nat.add_mul_mod_self_left, row0]
  apply of_cover' tariff cover inv row below
  calc M * 2^34 * (B0 + B1 * k) = M * 2^34 * B0 + (M * 2^34 * B1) * k := by ring
    _ < W0 + W1 * k := Nat.add_lt_add_of_lt_of_le cash0 (Nat.mul_le_mul_right k cash1)
    _ ≤ W (C k) := rank

/-- The companion-seven tariff: any rank charging at most `ThreeCompanionSevenRank.W` on
`Cheap7` non-height-six helpers has tariff `M = 2102928824402888884224`. -/
theorem tariff_of_le_companion {W : ℕ → ℕ}
    (le : ∀ c, Cheap7 c → ¬ Height6 c → W c ≤ ThreeCompanionSevenRank.W c) :
    Tariff W 2102928824402888884224 :=
  fun c cheap away _ _ => (le c cheap away).trans (w_cheap7_le c cheap)

theorem tariff_companion : Tariff ThreeCompanionSevenRank.W 2102928824402888884224 :=
  tariff_of_le_companion (fun _ _ _ => le_rfl)

/-- Row 303 height six at the companion-seven rank, from any caller `C` with
`2102928824402888884224 * 2^34 * B < ThreeCompanionSevenRank.W C`. -/
theorem of_cover_companion (cover : Covers)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C B : ℕ} (row : B % 1152 = 235)
    (below : TriplingAgreementBelowWith ThreeCompanionSevenRank.W P C)
    (cash : 2102928824402888884224 * 2^34 * B < ThreeCompanionSevenRank.W C) :
    P B ↔ P (9 * B - 1) :=
  of_cover' tariff_companion cover inv row below cash

#print axioms covers_of_list
#print axioms of_leaf
#print axioms of_cover
#print axioms of_cover'
#print axioms of_cover_affine
#print axioms tariff_of_le_companion
#print axioms of_cover_companion

end CollatzConjecture.ThreeHeightSixCallerWallet
