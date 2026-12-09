import Collatz.Community.Ledger.EditBoundaryCount

/-! Exact binary inverse trees in the actual shortcut Collatz graph.

The construction follows the six-step inverse block in the campaign's
`Every escaping component permits polynomially large balanced merger groups`.
All clocks and counts below refer to genuine integer trajectories.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CollatzConjecture.SynchronizedMerger

open Finset Function

theorem oddCount_add (i j n : ℕ) :
    shortcutOddCount (i + j) n =
      shortcutOddCount i n + shortcutOddCount j (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    rw [Nat.succ_add, shortcutOddCount, ih, iterate_succ_apply,
      shortcutOddCount]
    omega

def leftSeed : ℕ → ℕ
  | 1 => 20 | 2 => 40 | 4 => 85 | 5 => 106 | 7 => 149 | 8 => 170 | _ => 0

def rightSeed : ℕ → ℕ
  | 1 => 16 | 2 => 32 | 4 => 80 | 5 => 104 | 7 => 148 | 8 => 160 | _ => 0

def children (z : ℕ) : Finset ℕ :=
  {leftSeed (z % 9) + 192 * (z / 9), rightSeed (z % 9) + 192 * (z / 9)}

private theorem seed_certificate : ∀ r : Fin 9, r.val % 3 ≠ 0 →
    leftSeed r.val ≠ rightSeed r.val ∧
    (∀ c ∈ ({leftSeed r.val, rightSeed r.val} : Finset ℕ),
      0 < c ∧ c % 3 ≠ 0 ∧
      shortcutStep^[6] c = r.val ∧ shortcutOddCount 6 c = 1 ∧
      3 * c ≤ 64 * r.val ∧ 64 * r.val ≤ 3 * c + 32) := by
  decide

theorem children_spec {z : ℕ} (hz : 0 < z) (hu : z % 3 ≠ 0) :
    (children z).card = 2 ∧
    ∀ x ∈ children z, 0 < x ∧ x % 3 ≠ 0 ∧
      shortcutStep^[6] x = z ∧ shortcutOddCount 6 x = 1 ∧
      3 * x ≤ 64 * z ∧ 64 * z ≤ 3 * x + 32 ∧ z ≤ x := by
  let r : Fin 9 := ⟨z % 9, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    simpa only [r, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hu
  obtain ⟨hne, hs⟩ := seed_certificate r hr
  have hzq : r.val + 9 * (z / 9) = z := Nat.mod_add_div z 9
  constructor
  · have hne' : leftSeed (z % 9) + 192 * (z / 9) ≠
        rightSeed (z % 9) + 192 * (z / 9) := by
      change leftSeed (z % 9) ≠ rightSeed (z % 9) at hne
      omega
    exact card_pair hne'
  · intro x hx
    have hx' : ∃ c ∈ ({leftSeed r.val, rightSeed r.val} : Finset ℕ),
        x = c + 192 * (z / 9) := by
      simp only [children, mem_insert, mem_singleton] at hx
      rcases hx with h | h
      · exact ⟨_, by simp [r], h⟩
      · exact ⟨_, by simp [r], h⟩
    obtain ⟨c, hc, rfl⟩ := hx'
    obtain ⟨hcpos, hcu, hct, hcc, hcl, hcr⟩ := hs c hc
    have hshift := BoundaryCount.shortcut_shift 6 c (3 * (z / 9))
    have hrep : c + 2 ^ 6 * (3 * (z / 9)) = c + 192 * (z / 9) := by ring
    rw [hrep, hcc, hct] at hshift
    refine ⟨by omega, by omega, ?_, hshift.2, by omega, by omega, ?_⟩
    · calc
        _ = r.val + 3 * (3 * (z / 9)) := hshift.1
        _ = z := by omega
    · omega

def level (z : ℕ) : ℕ → Finset ℕ
  | 0 => {z}
  | k + 1 => (level z k).biUnion children

theorem level_spec {z : ℕ} (hz : 0 < z) (hu : z % 3 ≠ 0) (k : ℕ) :
    (level z k).card = 2 ^ k ∧
    ∀ x ∈ level z k, 0 < x ∧ x % 3 ≠ 0 ∧ z ≤ x ∧
      shortcutStep^[6 * k] x = z ∧ shortcutOddCount (6 * k) x = k ∧
      3 ^ k * x ≤ 64 ^ k * z ∧
      61 * 64 ^ k * z + 32 * 3 ^ k ≤
        61 * 3 ^ k * x + 32 * 64 ^ k := by
  induction k with
  | zero => simp [level, shortcutOddCount]; omega
  | succ k ih =>
    have hd : ∀ a ∈ level z k, ∀ b ∈ level z k, a ≠ b →
        Disjoint (children a) (children b) := by
      intro a ha b hb hab
      rw [Finset.disjoint_left]
      intro x hxa hxb
      have h1 := (children_spec (ih.2 a ha).1 (ih.2 a ha).2.1).2 x hxa
      have h2 := (children_spec (ih.2 b hb).1 (ih.2 b hb).2.1).2 x hxb
      exact hab (h1.2.2.1.symm.trans h2.2.2.1)
    constructor
    · rw [level, card_biUnion hd]
      calc
        ∑ a ∈ level z k, (children a).card = ∑ _a ∈ level z k, 2 := by
          apply sum_congr rfl
          intro a ha
          exact (children_spec (ih.2 a ha).1 (ih.2 a ha).2.1).1
        _ = 2 ^ (k + 1) := by simp [ih.1, pow_succ, Nat.mul_comm]
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      obtain ⟨ha0, hau, hza, hat, hac, hal, har⟩ := ih.2 a ha
      obtain ⟨hx0, hxu, hxt, hxc, hxl, hxr, hax⟩ :=
        (children_spec ha0 hau).2 x hxa
      refine ⟨hx0, hxu, hza.trans hax, ?_, ?_, ?_, ?_⟩
      · rw [show 6 * (k + 1) = 6 * k + 6 by omega, iterate_add_apply, hxt, hat]
      · rw [show 6 * (k + 1) = 6 + 6 * k by omega, oddCount_add, hxt, hxc, hac]
        omega
      · have hmul := Nat.mul_le_mul_left (3 ^ k) hxl
        have hmul' := Nat.mul_le_mul_left 64 hal
        simp only [pow_succ]
        nlinarith
      · have hmul := Nat.mul_le_mul_left (61 * 3 ^ k) hxr
        have hmul' := Nat.mul_le_mul_left 64 har
        simp only [pow_succ]
        nlinarith

end CollatzConjecture.SynchronizedMerger
