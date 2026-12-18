import Mathlib
import Collatz.Community.Ledger.DeepSliceSignedShort

/-! Short cases of the dyadic mixed-point obstruction at `E = 10`
(Principia findings n-4233f301f7), for the cut at the `i`-th inverse letter:
a signed prefix with `h` doublings and signed endpoint `-v` has checkpoint
`N = 2 ^ h * (504259 / 32 + 1) - v`.  All statements are about the signed
inverse tree `DeepSliceSignedShort.Reach` (first letter `D`), whose `37967`
nodes with at most `25` doublings are traversed once by `walk`. -/

namespace CollatzConjecture.DyadicMixedShort

open CollatzConjecture.DeepSliceSignedShort (State Reach reach_bounds first double inverse)

/-- If `n < 10` letters `I` remain after the signed prefix, the tower entry residue fails. -/
abbrev ShortOK (v h g : ℕ) : Prop :=
  ∀ n < 10, 10 ≤ n + g → 4 * 2 ^ h * 2 ^ n ≤ 5308443 * 3 ^ n →
    (2 ^ n * (2 ^ h * 504291 + 32 - 32 * v)) % 3 ^ (n + 5) ≠ (2176 * 3 ^ n) % 3 ^ (n + 5)

/-- If the word ends `e ≥ 1` inverse letters early, the terminal residue fails. -/
abbrev RemainOK (v h g : ℕ) : Prop :=
  10 ≤ g → ∀ e < 35, 1 ≤ e → 4 * 2 ^ h * 3 ^ e ≤ 5308443 * 2 ^ e →
    (2 ^ h * 3 ^ e * 504291) % 243 ≠ (32 * (67 + v) * 2 ^ e) % 243

/-- The only prefixes ending in `I` with fewer than five doublings. -/
abbrev SmallOK (v h g : ℕ) : Prop :=
  h < 5 → 1 ≤ g → (h = 2 ∧ v = 3) ∨ (h = 4 ∧ v = 11)

abbrev NodeOK (v h g : ℕ) : Prop := ShortOK v h g ∧ RemainOK v h g ∧ SmallOK v h g

/-- Boolean node test; the tower test is skipped right after a doubling, where it is void. -/
def nodeTest (v h g : ℕ) : Bool :=
  (decide (g = 0) || decide (ShortOK v h g)) &&
    (decide (RemainOK v h g) && decide (SmallOK v h g))

theorem nodeTest_sound {v h g : ℕ} (ht : nodeTest v h g = true) : NodeOK v h g := by
  simp only [nodeTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
  refine ⟨?_, ht.2.1, ht.2.2⟩
  rcases ht.1 with h0 | hs
  · intro n hn hg _
    exact absurd hg (by omega)
  · exact hs

/-- Depth-first traversal of the signed tree below `(v, h, g)`, up to `25` doublings. -/
def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, v, h, g =>
    nodeTest v h g &&
      ((decide (25 ≤ h) || walk f (2 * v) (h + 1) 0) &&
        (decide (v % 3 ≠ 1) || walk f ((2 * v + 1) / 3) h (g + 1)))

set_option profiler true in
set_option maxRecDepth 100000 in
theorem walk_root : walk 200 2 1 0 = true := by decide +kernel

theorem reach_walk {k : ℕ} {p : State} (hp : Reach k p) (hh : p.doubles ≤ 25) :
    ∃ f, walk f p.value p.doubles p.trailing = true := by
  induction hp with
  | first => exact ⟨200, walk_root⟩
  | @double k p hp ih =>
    change p.doubles + 1 ≤ 25 at hh
    obtain ⟨f, hf⟩ := ih (by omega)
    cases f with
    | zero => simp [walk] at hf
    | succ f =>
      simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      rcases hf.2.1 with h25 | hw
      · omega
      · exact ⟨f, hw⟩
  | @inverse k p hp hl ih =>
    obtain ⟨f, hf⟩ := ih hh
    cases f with
    | zero => simp [walk] at hf
    | succ f =>
      simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      rcases hf.2.2 with hne | hw
      · exact absurd hl hne
      · exact ⟨f, hw⟩

theorem reach_node {k : ℕ} {p : State} (hp : Reach k p) (hh : p.doubles ≤ 25) :
    NodeOK p.value p.doubles p.trailing := by
  obtain ⟨f, hf⟩ := reach_walk hp hh
  cases f with
  | zero => simp [walk] at hf
  | succ f =>
    simp only [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
    exact nodeTest_sound hf.1

theorem short_height {h n : ℕ} (hn : n < 10) (hs : 4 * 2 ^ h * 2 ^ n ≤ 5308443 * 3 ^ n) :
    h ≤ 25 := by
  by_contra hc
  have hp : 2 ^ 26 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
  interval_cases n <;> omega

theorem remain_clock {h e : ℕ} (hs : 4 * 2 ^ h * 3 ^ e ≤ 5308443 * 2 ^ e) : e < 35 := by
  by_contra hl
  obtain ⟨d, hd⟩ : ∃ d, e = 35 + d := ⟨e - 35, by omega⟩
  have hb : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) _
  have hp : 0 < (2 : ℕ) ^ d := by positivity
  have hh : 0 < (2 : ℕ) ^ h := by positivity
  have hbase : 5308443 * (2 : ℕ) ^ 35 < 4 * 3 ^ 35 := by decide
  have hbad : 5308443 * 2 ^ e < 4 * 2 ^ h * 3 ^ e := calc
    5308443 * 2 ^ e = (5308443 * 2 ^ 35) * 2 ^ d := by rw [hd, pow_add, Nat.mul_assoc]
    _ < (4 * 3 ^ 35) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hbase hp
    _ ≤ (4 * 3 ^ 35) * 3 ^ d := Nat.mul_le_mul_left _ hb
    _ = 4 * 3 ^ e := by rw [hd, pow_add, Nat.mul_assoc]
    _ ≤ 4 * 2 ^ h * 3 ^ e := Nat.mul_le_mul_right _ (by omega)
  exact Nat.not_lt_of_ge hs hbad

theorem remain_height {h e : ℕ} (hs : 4 * 2 ^ h * 3 ^ e ≤ 5308443 * 2 ^ e) : h ≤ 25 := by
  have hb : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by decide) _
  have hpe : 0 < (2 : ℕ) ^ e := by positivity
  have hmul : (4 * 2 ^ h) * 2 ^ e ≤ 5308443 * 2 ^ e :=
    (Nat.mul_le_mul_left _ hb).trans hs
  have hle : 4 * 2 ^ h ≤ 5308443 := Nat.le_of_mul_le_mul_right hmul hpe
  by_contra hc
  have hp : 2 ^ 26 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem not_dvd_of_mod_ne {A B M : ℕ} (h : A % M ≠ B % M) :
    ¬ ((M : ℤ) ∣ (A : ℤ) - (B : ℤ)) := by
  intro hd
  apply h
  have h2 : B ≡ A [MOD M] := (Nat.modEq_iff_dvd).2 hd
  exact h2.symm

/-- A signed prefix followed by fewer than ten letters `I` misses the target residue. -/
theorem no_short {k : ℕ} {p : State} {n : ℕ} (hp : Reach k p) (hn : n < 10)
    (ht : 10 ≤ n + p.trailing) (hs : 4 * 2 ^ p.doubles * 2 ^ n ≤ 5308443 * 3 ^ n) :
    ¬ ((3 : ℤ) ^ (n + 5) ∣
      2 ^ n * (2 ^ p.doubles * 504291 + 32 - 32 * (p.value : ℤ)) - 2176 * 3 ^ n) := by
  have hnode := (reach_node hp (short_height hn hs)).1 n hn ht hs
  obtain ⟨_, _, _, hw, _⟩ := reach_bounds hp
  have hle : 32 * p.value ≤ 2 ^ p.doubles * 504291 + 32 := by omega
  intro hdiv
  apply not_dvd_of_mod_ne hnode
  have e : (((2 ^ n * (2 ^ p.doubles * 504291 + 32 - 32 * p.value) : ℕ) : ℤ) -
      ((2176 * 3 ^ n : ℕ) : ℤ)) =
      2 ^ n * (2 ^ p.doubles * 504291 + 32 - 32 * (p.value : ℤ)) - 2176 * 3 ^ n := by
    first
      | (push_cast [Nat.cast_sub hle]; ring)
      | push_cast [Nat.cast_sub hle]
  rw [e]
  exact_mod_cast hdiv

/-- A signed word that ends `e ≥ 1` inverse letters early misses the target residue. -/
theorem no_remain {k : ℕ} {p : State} {e : ℕ} (hp : Reach k p) (ht : 10 ≤ p.trailing)
    (he : 1 ≤ e) (hs : 4 * 2 ^ p.doubles * 3 ^ e ≤ 5308443 * 2 ^ e) :
    ¬ ((243 : ℤ) ∣ 2 ^ p.doubles * 3 ^ e * 504291 - 32 * (67 + (p.value : ℤ)) * 2 ^ e) := by
  have hnode := (reach_node hp (remain_height hs)).2.1 ht e (remain_clock hs) he hs
  intro hdiv
  apply not_dvd_of_mod_ne hnode
  exact_mod_cast hdiv

/-- A signed prefix ending in `I` with fewer than five doublings is `(2,3)` or `(4,11)`. -/
theorem small_prefix {k : ℕ} {p : State} (hp : Reach k p) (hh : p.doubles < 5)
    (ht : 1 ≤ p.trailing) :
    (p.doubles = 2 ∧ p.value = 3) ∨ (p.doubles = 4 ∧ p.value = 11) :=
  (reach_node hp (by omega)).2.2 hh ht

/-- No pure tower of fewer than ten inverse letters starts at `504259/32`. -/
theorem no_pure : ∀ n < 10,
    ((2 : ℤ) ^ n * 504291 - 2176 * 3 ^ n) % 3 ^ (n + 5) ≠ 0 := by decide +kernel

#print axioms no_short
#print axioms no_remain
#print axioms small_prefix
#print axioms no_pure

end CollatzConjecture.DyadicMixedShort
