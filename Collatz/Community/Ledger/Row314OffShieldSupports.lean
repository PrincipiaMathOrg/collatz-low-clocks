import Collatz.Community.Ledger.Row314Axis81Shield
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314OriginalWallet

/-!
# Old paths off Shield, and the 81-fold / 27-fold / common-axis equivalence

Part lean-cdf665c473da, from n-235cfa8c6e. `H b` says that the comparison at `b` is supported by
strictly cheaper comparisons at the original price of `b`.

* `supports_off`: `H b` for every `b = 82 mod 576` that is neither discounted nor Shield.
* `shield_axis` (previous file) puts Shield on the 81-fold line inside `v = 22 mod 27`.
* Hence, if the 81-fold line is unmarked, `H` holds off that phase, and `H` on the 81-fold line,
  on the 27-fold line, on the common axis, and at the Shield points of the axis are equivalent.

`Unmarked81` is a hypothesis: the finite catalogue check of n-8e9416f3fa for it is not
formalized here.
-/

namespace CollatzConjecture.Row314OffShieldSupports

open Row314CertifiedBudgetRank (Supports)
open Row314FundedBasin (Path)
open Row314PrepaidFrontier (old)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314Axis81Shield (B81 shield_axis)
open private Extra Callback Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 4096
set_option maxRecDepth 20000

/-- The comparison at `b` is supported at the original price of `b`. -/
def H (b : ℕ) : Prop := Supports old b (old b)

theorem H_iff_path (b : ℕ) : H b ↔ Path old (old b) b (9 * b - 1) :=
  Row314FundedBasin.supports_iff_path old b (old b)

/-- Discounted terminals, with the auxiliary predicate as a parameter. -/
abbrev Marked (extra : ℕ → Prop) (b : ℕ) : Prop :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra b

/-- Dropping the auxiliary predicate only adds marks. -/
theorem marked_mono {extra : ℕ → Prop} {b : ℕ} (m : Marked extra b) :
    Marked (fun _ => False) b := by
  obtain ⟨own, h, guard, ⟨tight, special, six, unpaid, _⟩, rest⟩ := m
  exact ⟨own, h, guard, ⟨tight, special, six, unpaid, fun f => f⟩, rest⟩

/-- An unsupported `b = 82 mod 576` is discounted or Shield at the original criterion. -/
theorem supports_off_actual {b : ℕ} (one : b % 576 = 82) (nd : ¬Discounted b)
    (ns : ¬Shield b) : H b := by
  intro P inv below
  by_contra bad
  have act : Row314CriticalTransfer.Active Row314CriticalOriginal.old b :=
    ⟨⟨by omega, by omega⟩, P, inv, below, bad⟩
  obtain ⟨h, eq, _, cb, _⟩ := Row314CriticalOriginal.critical act
  have eq' : b = 82 + 288 * h := eq
  have cb' : Callback h := cb
  rcases cb' with ⟨res, _⟩ | d
  · rcases res.1 with ⟨_, sh⟩ | ⟨seven, _⟩
    · apply ns
      rw [eq]
      exact sh
    · omega
  · apply nd
    rw [eq]
    exact d

/-- The same with the public predicate `Marked`. -/
theorem supports_off {b : ℕ} (one : b % 576 = 82) (nm : ¬Marked (fun _ => False) b)
    (ns : ¬Shield b) : H b :=
  supports_off_actual one (fun d => nm (marked_mono (extra := Extra) d)) ns

/-! ### The three lines -/

abbrev B27 (u : ℕ) : ℕ := 410005040914 + 782757789696 * u
abbrev B3 (w : ℕ) : ℕ := 5889309568786 + 7044820107264 * w

theorem B27_eq (u : ℕ) : B27 u = B81 (1 + 3 * u) := by
  show 410005040914 + 782757789696 * u = 149085777682 + 260919263232 * (1 + 3 * u)
  ring

theorem B3_eq (w : ℕ) : B3 w = B27 (7 + 9 * w) := by
  show 5889309568786 + 7044820107264 * w = 410005040914 + 782757789696 * (7 + 9 * w)
  ring

theorem B3_eq81 (w : ℕ) : B3 w = B81 (22 + 27 * w) := by
  show 5889309568786 + 7044820107264 * w = 149085777682 + 260919263232 * (22 + 27 * w)
  ring

theorem B81_row (v : ℕ) : B81 v % 576 = 82 := by
  have e : B81 v = 82 + 576 * (258829475 + 452984832 * v) := by
    show 149085777682 + 260919263232 * v = 82 + 576 * (258829475 + 452984832 * v)
    ring
  rw [e, Nat.add_mul_mod_self_left]

/-- The catalogue input of n-8e9416f3fa that stays a hypothesis: no discounted terminal on the
81-fold line, even with no auxiliary exclusion. -/
def Unmarked81 : Prop := ∀ v, ¬Marked (fun _ => False) (B81 v)

/-- Off the phase `22 mod 27` the 81-fold line is not Shield. This needs no hypothesis. -/
theorem not_shield {v : ℕ} (hv : v % 27 ≠ 22) : ¬Shield (B81 v) := fun s => hv (shield_axis s)

theorem off81 (hU : Unmarked81) {v : ℕ} (hv : v % 27 ≠ 22) : H (B81 v) :=
  supports_off (B81_row v) (hU v) (not_shield hv)

theorem off27 (hU : Unmarked81) {u : ℕ} (hu : u % 9 ≠ 7) : H (B27 u) := by
  rw [B27_eq]
  exact off81 hU (by omega)

/-- **The equivalence of n-235cfa8c6e**, given `Unmarked81`. -/
theorem equivalence (hU : Unmarked81) :
    ((∀ v, H (B81 v)) ↔ ∀ u, H (B27 u)) ∧ ((∀ u, H (B27 u)) ↔ ∀ w, H (B3 w)) ∧
      ((∀ w, H (B3 w)) ↔ ∀ w, Shield (B3 w) → H (B3 w)) := by
  have h12 : (∀ v, H (B81 v)) → ∀ u, H (B27 u) := by
    intro h u
    rw [B27_eq]
    exact h _
  have h23 : (∀ u, H (B27 u)) → ∀ w, H (B3 w) := by
    intro h w
    rw [B3_eq]
    exact h _
  have h34 : (∀ w, H (B3 w)) → ∀ w, Shield (B3 w) → H (B3 w) := fun h w _ => h w
  have h41 : (∀ w, Shield (B3 w) → H (B3 w)) → ∀ v, H (B81 v) := by
    intro h v
    by_cases hv : v % 27 = 22
    · have ev : v = 22 + 27 * (v / 27) := by omega
      have e : B81 v = B3 (v / 27) := by
        rw [B3_eq81, ← ev]
      by_cases s : Shield (B81 v)
      · rw [e] at s ⊢
        exact h _ s
      · exact supports_off (B81_row v) (hU v) s
    · exact off81 hU hv
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩, ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-- The first equivalence in terms of original paths. -/
theorem path_equivalence (hU : Unmarked81) :
    (∀ v, Path old (old (B81 v)) (B81 v) (9 * B81 v - 1)) ↔
      ∀ w, Shield (B3 w) → Path old (old (B3 w)) (B3 w) (9 * B3 w - 1) := by
  have e := equivalence hU
  constructor
  · intro h w _
    exact (H_iff_path _).mp (e.2.1.mp (e.1.mp fun v => (H_iff_path _).mpr (h v)) w)
  · intro h v
    exact (H_iff_path _).mp
      (e.1.mpr (e.2.1.mpr (e.2.2.mpr fun w s => (H_iff_path _).mpr (h w s))) v)

end CollatzConjecture.Row314OffShieldSupports

#print axioms CollatzConjecture.Row314OffShieldSupports.supports_off_actual
#print axioms CollatzConjecture.Row314OffShieldSupports.off81
#print axioms CollatzConjecture.Row314OffShieldSupports.off27
#print axioms CollatzConjecture.Row314OffShieldSupports.equivalence
#print axioms CollatzConjecture.Row314OffShieldSupports.path_equivalence
