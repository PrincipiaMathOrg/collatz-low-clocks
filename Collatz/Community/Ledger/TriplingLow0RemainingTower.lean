import Collatz.Community.Ledger.TriplingLow0PowerBalance

/-! Consolidation of the exact outstanding unit-tower family. Closed records
precisely the proved returns in the current consumer. The finite-budget and
full-strength equivalences do not prove any outstanding comparison. -/
namespace CollatzConjecture.TriplingLow0RemainingTower

def Closed (u : ℕ) : Prop :=
  (∃ j : ℕ, u = 869 + 2304 * j) ∨
  (∃ h : ℕ, u = 4325 + 4608 * h) ∨
  (∃ h : ℕ, u = 20453 + 36864 * h) ∨
  (∃ j r s v z : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
    ((1 ≤ r ∧ 3 ^ s * (4 * 9 ^ (r + 1)) ≤ 4 ^ s * (7 * 8 ^ r) ∧
      1280 + 1458 * j = 8 ^ r * v ∧
      9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
     (3 ^ s * (1 * 9 ^ (r + 1)) ≤ 4 ^ s * (7 * 8 ^ r) ∧
      1280 + 1458 * j = 2 * 8 ^ r * v ∧
      9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
     (3 ^ s * (3 * 9 ^ (r + 1)) ≤ 4 ^ s * (14 * 8 ^ r) ∧
      1280 + 1458 * j = 4 * 8 ^ r * v ∧
      3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z)))

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w % 3 ≠ 0 → (3 ^ s * w) % 4 = 1 →
    ¬ Closed (2 ^ s * w) →
    (P (3 ^ (s + 2) * w - 1) ↔ P (3 ^ (s + 3) * w - 1))

private theorem invariant {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) :
    ∀ n : ℕ, P n ↔ P (shortcutStep n) := by
  intro n
  by_cases h : n = 0
  · subst n
    simp [shortcutStep]
  · exact hp n (Nat.pos_of_ne_zero h)

/-- Exact finite-budget equivalence. The existing caller and recovery premise
are unchanged; this is not a conversion between rank functions. -/
private theorem window_iff_remaining {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u) :
    PhysicalBinaryWindow.Window P d cap ↔
      PhysicalBinaryRank.UnitWindow P d cap (fun u => covered u ∨ Closed u) := by
  constructor
  · intro window s w odd _ _ fee _
    have wp : 0 < w := by obtain ⟨a, ha⟩ := odd; omega
    have up : 0 < 2 ^ s * w := Nat.mul_pos (Nat.pow_pos (by decide)) wp
    exact (PhysicalBinaryRank.edge_iff_tower (invariant hp) wp rfl).mp
      (window _ up fee)
  · intro test
    exact TriplingLow0PowerBalance.window_of_power_balanced_returns
      hp d cap covered recover test

/-- Requiring every outstanding comparison has precisely the strength of
positive label constancy. It is not a proof of that requirement. -/
private theorem remaining_iff_constancy {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) :
    Remaining P ↔ (∀ n : ℕ, 0 < n → (P n ↔ P 1)) := by
  constructor
  · intro remaining
    have test : PhysicalBinaryRank.UnitWindow P 0 0
        (fun u => False ∨ Closed u) := by
      intro s w odd unit crest _ uncovered
      exact remaining s w odd unit crest (fun h => uncovered (Or.inr h))
    have bank := (window_iff_remaining hp 0 0 (fun _ => False)
      (fun _ _ _ h _ => False.elim h)).mpr test
    intro n positive
    exact PhysicalBinaryWindow.labels_through (invariant hp) n
      (fun u up _ => bank u up (by simp)) n positive le_rfl
  · intro constant s w odd _ _ _
    have wp : 0 < w := by obtain ⟨a, ha⟩ := odd; omega
    have lo : 0 < 3 ^ (s + 2) * w - 1 := by
      have pw : 0 < 3 ^ s := Nat.pow_pos (by decide)
      rw [pow_add]
      norm_num
      nlinarith [Nat.mul_pos pw wp]
    have hi : 0 < 3 ^ (s + 3) * w - 1 := by
      have pw : 0 < 3 ^ s := Nat.pow_pos (by decide)
      rw [pow_add]
      norm_num
      nlinarith [Nat.mul_pos pw wp]
    exact (constant _ lo).trans (constant _ hi).symm

/-- Ordinary shortcut reachability, stated here without an additional library
interface. The target is exactly the positive Collatz assertion. -/
private abbrev HitsOne (n : ℕ) : Prop := ∃ k : ℕ, shortcutStep^[k] n = 1

private theorem hitsOne_invariant (n : ℕ) : HitsOne n ↔ HitsOne (shortcutStep n) := by
  constructor
  · rintro ⟨k, path⟩
    cases k with
    | zero =>
      have hn : n = 1 := by simpa only [Function.iterate_zero, id_eq] using path
      subst n
      exact ⟨1, by decide +kernel⟩
    | succ k =>
      exact ⟨k, by simpa only [Function.iterate_succ_apply] using path⟩
  · rintro ⟨k, path⟩
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using path⟩

private theorem remaining_iff_reaches_one :
    Remaining (fun n : ℕ => ∃ k : ℕ, shortcutStep^[k] n = 1) ↔
      (∀ n : ℕ, 0 < n → ∃ k : ℕ, shortcutStep^[k] n = 1) := by
  have base : HitsOne 1 := ⟨0, rfl⟩
  rw [remaining_iff_constancy (fun n _ => hitsOne_invariant n)]
  constructor
  · intro constant n pos
    exact (constant n pos).mpr base
  · intro reaches n pos
    exact iff_of_true (reaches n pos) base

/-- One consolidated export: the exact original finite-budget reduction,
its full positive-label strength, and the literal Collatz instance. -/
theorem remaining_tower_criterion :
    (∀ (P : ℕ → Prop),
      (∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) →
      ∀ (d cap : ℕ) (covered : ℕ → Prop),
      (∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
        SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u) →
      (PhysicalBinaryWindow.Window P d cap ↔
        PhysicalBinaryRank.UnitWindow P d cap (fun u => covered u ∨ Closed u))) ∧
    (∀ (P : ℕ → Prop),
      (∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) →
      (Remaining P ↔ (∀ n : ℕ, 0 < n → (P n ↔ P 1)))) ∧
    (Remaining (fun n : ℕ => ∃ k : ℕ, shortcutStep^[k] n = 1) ↔
      (∀ n : ℕ, 0 < n → ∃ k : ℕ, shortcutStep^[k] n = 1)) := by
  refine ⟨?_, ?_, remaining_iff_reaches_one⟩
  · intro P hp d cap covered recover
    exact window_iff_remaining hp d cap covered recover
  · intro P hp
    exact remaining_iff_constancy hp

#print axioms remaining_tower_criterion
end CollatzConjecture.TriplingLow0RemainingTower
