import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval
import Collatz.Community.Ledger.SelectiveQlist

/-!
# Leaf extraction and leaf rows for the selective cover

Part `lean-050b09019857`, on top of `SelectiveQlist`.  `leafAt`
navigation, residue-to-leaf lemma, and the finite leaf rows used by
`SelectiveInitialRun` (tower/base/`n`/lower-arm leaves), each row by
kernel extraction of the representative leaf from the assembled cover.
-/

namespace CollatzConjecture.SelectiveQlist

open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open TriplingJoint224225Seven (marks)
open TriplingJoint224225SevenInterval (cover)
open private stepForm follow from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-! ## 1. `leafAt` and navigation -/

/-- The leaf reached from `(a, s, k)` by exact two/three navigation,
with its coordinates. Mirrors the `GateLeaf`/`LeafSucc` recursion
(and the prototype `ProtoLeafExtract.lean`). -/
def leafAt : NCover → ℕ → ℕ → ℕ → NCover × ℕ × ℕ × ℕ
  | .word w, a, s, k => (.word w, a, s, k)
  | .fork pre l r, a, s, k => (.fork pre l r, a, s, k)
  | .two l r, a, s, k =>
      if k % 2 = 0 then leafAt l a (2 * s) (k / 2)
      else leafAt r (a + s) (2 * s) (k / 2)
  | .three l m r, a, s, k =>
      if k % 3 = 0 then leafAt l a (3 * s) (k / 3)
      else if k % 3 = 1 then leafAt m (a + s) (3 * s) (k / 3)
      else leafAt r (a + 2 * s) (3 * s) (k / 3)

/-- Generic navigation: any function of `(t, a, s, k)` satisfying the
exact two/three recursion equations is determined by the leaf reached.
Proved once, instantiated for the four `leaf*` functions below. -/
theorem apply_leafAt {α : Type*} (G : NCover → ℕ → ℕ → ℕ → α)
    (htwo : ∀ l r a s k, G (.two l r) a s k =
      if k % 2 = 0 then G l a (2 * s) (k / 2) else G r (a + s) (2 * s) (k / 2))
    (hthree : ∀ l m r a s k, G (.three l m r) a s k =
      if k % 3 = 0 then G l a (3 * s) (k / 3)
      else if k % 3 = 1 then G m (a + s) (3 * s) (k / 3)
      else G r (a + 2 * s) (3 * s) (k / 3))
    (t : NCover) :
    ∀ {a s k t' a' s' k'}, leafAt t a s k = (t', a', s', k') →
      G t a s k = G t' a' s' k' := by
  induction t with
  | word w =>
    intro a s k t' a' s' k' h
    simp only [leafAt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | fork pre l r =>
    intro a s k t' a' s' k' h
    simp only [leafAt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | two l r ihl ihr =>
    intro a s k t' a' s' k' h
    by_cases hk : k % 2 = 0
    · have h' : leafAt l a (2 * s) (k / 2) = (t', a', s', k') := by
        simpa only [leafAt, if_pos hk] using h
      rw [htwo, if_pos hk]
      exact ihl h'
    · have h' : leafAt r (a + s) (2 * s) (k / 2) = (t', a', s', k') := by
        simpa only [leafAt, if_neg hk] using h
      rw [htwo, if_neg hk]
      exact ihr h'
  | three l m r ihl ihm ihr =>
    intro a s k t' a' s' k' h
    by_cases hk0 : k % 3 = 0
    · have h' : leafAt l a (3 * s) (k / 3) = (t', a', s', k') := by
        simpa only [leafAt, if_pos hk0] using h
      rw [hthree, if_pos hk0]
      exact ihl h'
    · by_cases hk1 : k % 3 = 1
      · have h' : leafAt m (a + s) (3 * s) (k / 3) = (t', a', s', k') := by
          simpa only [leafAt, if_neg hk0, if_pos hk1] using h
        rw [hthree, if_neg hk0, if_pos hk1]
        exact ihm h'
      · have h' : leafAt r (a + 2 * s) (3 * s) (k / 3) = (t', a', s', k') := by
          simpa only [leafAt, if_neg hk0, if_neg hk1] using h
        rw [hthree, if_neg hk0, if_neg hk1]
        exact ihr h'

-- RISK: the four instantiations below discharge the two/three equations
-- by `simp only [leafGates]` etc., i.e. they rely on the equation lemmas
-- generated for the sibling definitions having exactly the plan §2 shape.
-- If a sibling definition is compiled by well-founded recursion with
-- different equation lemma names, `simp only [leafGates]` should still
-- pick up its equational lemmas; the `if` conditions must match verbatim.

theorem leafGates_leafAt {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k t' a' s' k'} (h : leafAt t a s k = (t', a', s', k')) :
    leafGates bl F t a s k = leafGates bl F t' a' s' k' :=
  apply_leafAt (leafGates bl F)
    (fun l r a s k => by simp only [leafGates])
    (fun l m r a s k => by simp only [leafGates]) t h

theorem leafSuccs_leafAt {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k t' a' s' k'} (h : leafAt t a s k = (t', a', s', k')) :
    leafSuccs bl F t a s k = leafSuccs bl F t' a' s' k' :=
  apply_leafAt (leafSuccs bl F)
    (fun l r a s k => by simp only [leafSuccs])
    (fun l m r a s k => by simp only [leafSuccs]) t h

theorem leafGatesChosen_leafAt {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k t' a' s' k'} (h : leafAt t a s k = (t', a', s', k')) :
    leafGatesChosen bl F t a s k = leafGatesChosen bl F t' a' s' k' :=
  apply_leafAt (leafGatesChosen bl F)
    (fun l r a s k => by simp only [leafGatesChosen])
    (fun l m r a s k => by simp only [leafGatesChosen]) t h

theorem leafSuccChosen_leafAt {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k t' a' s' k'} (h : leafAt t a s k = (t', a', s', k')) :
    leafSuccChosen bl F t a s k = leafSuccChosen bl F t' a' s' k' :=
  apply_leafAt (leafSuccChosen bl F)
    (fun l r a s k => by simp only [leafSuccChosen])
    (fun l m r a s k => by simp only [leafSuccChosen]) t h

/-- Word-leaf specialization, general `F` (the rows use `F = 38`, giving
budget `(38*a', 38*s')`). -/
theorem leafGates_word {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k a' s' k' w} (h : leafAt t a s k = (.word w, a', s', k')) :
    leafGates bl F t a s k = wordGates bl (F * a') (F * s') k' (a', s') w := by
  rw [leafGates_leafAt h]
  simp only [leafGates]

theorem leafGatesChosen_word {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k a' s' k' w} (h : leafAt t a s k = (.word w, a', s', k')) :
    leafGatesChosen bl F t a s k = wordGates bl (F * a') (F * s') k' (a', s') w := by
  rw [leafGatesChosen_leafAt h]
  simp only [leafGatesChosen]

theorem leafSuccs_word {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k a' s' k' w} (h : leafAt t a s k = (.word w, a', s', k')) :
    leafSuccs bl F t a s k =
      match follow (TriplingChargedClassRank.pay bl (F * a') (F * s')) (a', s') w with
      | some f => [value f k']
      | none => [] := by
  rw [leafSuccs_leafAt h]
  rfl

theorem leafSuccChosen_word {bl : List (ℕ × ℕ)} {F : ℕ} {t : NCover}
    {a s k a' s' k' w} (h : leafAt t a s k = (.word w, a', s', k')) :
    leafSuccChosen bl F t a s k =
      match follow (TriplingChargedClassRank.pay bl (F * a') (F * s')) (a', s') w with
      | some f => [value f k']
      | none => [] := by
  rw [leafSuccChosen_leafAt h]
  rfl

/-! ## 2. Residue-to-leaf

The invariant that makes this work: parametrize the second parameter by
an offset `m` in units of the *final* period ratio, `k' = k + m * (s₀/s)`.
At a `.two` node the representative path forces `s₀ = (2s) * q` (from
`leafAt_spec` applied to the subtree the representative actually took),
so `s₀/s = 2q`: the offset is a multiple of 2, hence `k'` takes the same
digit as `k`, and `k'/2 = k/2 + m * q = k/2 + m * (s₀/(2s))`, the same
invariant one level down with the same `m`. Likewise `.three` with
`s₀/s = 3q`. No congruence-mod-`s₀/s` arithmetic is needed beyond this. -/

/-- Coordinates of the leaf reached: final modulus is `s` times a
positive factor (the product of the branch factors along the path), and
the value `a + s*k` is invariant. -/
theorem leafAt_spec (t : NCover) :
    ∀ {a s k t' a' s' k'}, leafAt t a s k = (t', a', s', k') →
      ∃ m, 0 < m ∧ s' = s * m ∧ a + s * k = a' + s' * k' := by
  induction t with
  | word w =>
    intro a s k t' a' s' k' h
    simp only [leafAt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨1, one_pos, by ring, by ring⟩
  | fork pre l r =>
    intro a s k t' a' s' k' h
    simp only [leafAt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨1, one_pos, by ring, by ring⟩
  | two l r ihl ihr =>
    intro a s k t' a' s' k' h
    by_cases hk : k % 2 = 0
    · have h' : leafAt l a (2 * s) (k / 2) = (t', a', s', k') := by
        simpa only [leafAt, if_pos hk] using h
      obtain ⟨m, hm, hs', hval⟩ := ihl h'
      have hk_eq : k = 2 * (k / 2) := by omega
      refine ⟨2 * m, by omega, by rw [hs']; ring, ?_⟩
      have e : a + s * k = a + (2 * s) * (k / 2) := by linear_combination s * hk_eq
      rw [e]; exact hval
    · have h' : leafAt r (a + s) (2 * s) (k / 2) = (t', a', s', k') := by
        simpa only [leafAt, if_neg hk] using h
      obtain ⟨m, hm, hs', hval⟩ := ihr h'
      have hk_eq : k = 2 * (k / 2) + 1 := by omega
      refine ⟨2 * m, by omega, by rw [hs']; ring, ?_⟩
      have e : a + s * k = (a + s) + (2 * s) * (k / 2) := by linear_combination s * hk_eq
      rw [e]; exact hval
  | three l m r ihl ihm ihr =>
    intro a s k t' a' s' k' h
    by_cases hk0 : k % 3 = 0
    · have h' : leafAt l a (3 * s) (k / 3) = (t', a', s', k') := by
        simpa only [leafAt, if_pos hk0] using h
      obtain ⟨m, hm, hs', hval⟩ := ihl h'
      have hk_eq : k = 3 * (k / 3) := by omega
      refine ⟨3 * m, by omega, by rw [hs']; ring, ?_⟩
      have e : a + s * k = a + (3 * s) * (k / 3) := by linear_combination s * hk_eq
      rw [e]; exact hval
    · by_cases hk1 : k % 3 = 1
      · have h' : leafAt m (a + s) (3 * s) (k / 3) = (t', a', s', k') := by
          simpa only [leafAt, if_neg hk0, if_pos hk1] using h
        obtain ⟨m, hm, hs', hval⟩ := ihm h'
        have hk_eq : k = 3 * (k / 3) + 1 := by omega
        refine ⟨3 * m, by omega, by rw [hs']; ring, ?_⟩
        have e : a + s * k = (a + s) + (3 * s) * (k / 3) := by linear_combination s * hk_eq
        rw [e]; exact hval
      · have h' : leafAt r (a + 2 * s) (3 * s) (k / 3) = (t', a', s', k') := by
          simpa only [leafAt, if_neg hk0, if_neg hk1] using h
        obtain ⟨m, hm, hs', hval⟩ := ihr h'
        have hk_eq : k = 3 * (k / 3) + 2 := by omega
        refine ⟨3 * m, by omega, by rw [hs']; ring, ?_⟩
        have e : a + s * k = (a + 2 * s) + (3 * s) * (k / 3) := by linear_combination s * hk_eq
        rw [e]; exact hval

/-- Periodicity of navigation: shifting the parameter by `m` final
periods `s₀/s` reaches the same leaf with leaf parameter shifted by `m`.
Works for any leaf (word or fork); `0 < s` is needed so that `s₀/s` is
the genuine period ratio at a leaf (`s₀ = s`, ratio 1). -/
theorem leafAt_periodic (t : NCover) :
    ∀ {a s k m t' a₀ s₀ j}, 0 < s →
      leafAt t a s k = (t', a₀, s₀, j) →
      ∀ {k'}, k' = k + m * (s₀ / s) →
      leafAt t a s k' = (t', a₀, s₀, j + m) := by
  induction t with
  | word w =>
    intro a s k m t' a₀ s₀ j hs h k' hk'
    simp only [leafAt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Nat.div_self hs, mul_one] at hk'
    simp only [leafAt, hk']
  | fork pre l r =>
    intro a s k m t' a₀ s₀ j hs h k' hk'
    simp only [leafAt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [Nat.div_self hs, mul_one] at hk'
    simp only [leafAt, hk']
  | two l r ihl ihr =>
    intro a s k m t' a₀ s₀ j hs h k' hk'
    by_cases hk : k % 2 = 0
    · have h' : leafAt l a (2 * s) (k / 2) = (t', a₀, s₀, j) := by
        simpa only [leafAt, if_pos hk] using h
      obtain ⟨q, _hqpos, hs₀, _hval⟩ := leafAt_spec l h'
      -- hs₀ : s₀ = (2 * s) * q, so the period ratio s₀/s is 2q.
      have hratio : s₀ / s = 2 * q := by
        rw [hs₀, show (2 * s) * q = s * (2 * q) by ring]
        exact Nat.mul_div_cancel_left (2 * q) hs
      have hratio' : s₀ / (2 * s) = q := by
        rw [hs₀]
        exact Nat.mul_div_cancel_left q (by omega)
      rw [hratio] at hk'
      have hk_eq : k = 2 * (k / 2) := by omega
      have hk'eq : k' = 2 * (k / 2 + m * q) := by
        have hmq : m * (2 * q) = 2 * (m * q) := by ring
        omega
      have hk'mod : k' % 2 = 0 := by omega
      have hk'div : k' / 2 = k / 2 + m * (s₀ / (2 * s)) := by
        rw [hratio']; omega
      have ih := ihl (s := 2 * s) (k := k / 2) (by omega) h' hk'div
      simpa only [leafAt, if_pos hk'mod] using ih
    · have h' : leafAt r (a + s) (2 * s) (k / 2) = (t', a₀, s₀, j) := by
        simpa only [leafAt, if_neg hk] using h
      obtain ⟨q, _hqpos, hs₀, _hval⟩ := leafAt_spec r h'
      have hratio : s₀ / s = 2 * q := by
        rw [hs₀, show (2 * s) * q = s * (2 * q) by ring]
        exact Nat.mul_div_cancel_left (2 * q) hs
      have hratio' : s₀ / (2 * s) = q := by
        rw [hs₀]
        exact Nat.mul_div_cancel_left q (by omega)
      rw [hratio] at hk'
      have hk_eq : k = 2 * (k / 2) + 1 := by omega
      have hk'eq : k' = 2 * (k / 2 + m * q) + 1 := by
        have hmq : m * (2 * q) = 2 * (m * q) := by ring
        omega
      have hk'mod : ¬ k' % 2 = 0 := by omega
      have hk'div : k' / 2 = k / 2 + m * (s₀ / (2 * s)) := by
        rw [hratio']; omega
      have ih := ihr (s := 2 * s) (k := k / 2) (by omega) h' hk'div
      simpa only [leafAt, if_neg hk'mod] using ih
  | three l m' r ihl ihm ihr =>
    intro a s k m t' a₀ s₀ j hs h k' hk'
    by_cases hk0 : k % 3 = 0
    · have h' : leafAt l a (3 * s) (k / 3) = (t', a₀, s₀, j) := by
        simpa only [leafAt, if_pos hk0] using h
      obtain ⟨q, _hqpos, hs₀, _hval⟩ := leafAt_spec l h'
      have hratio : s₀ / s = 3 * q := by
        rw [hs₀, show (3 * s) * q = s * (3 * q) by ring]
        exact Nat.mul_div_cancel_left (3 * q) hs
      have hratio' : s₀ / (3 * s) = q := by
        rw [hs₀]
        exact Nat.mul_div_cancel_left q (by omega)
      rw [hratio] at hk'
      have hk_eq : k = 3 * (k / 3) := by omega
      have hk'eq : k' = 3 * (k / 3 + m * q) := by
        have hmq : m * (3 * q) = 3 * (m * q) := by ring
        omega
      have hk'mod : k' % 3 = 0 := by omega
      have hk'div : k' / 3 = k / 3 + m * (s₀ / (3 * s)) := by
        rw [hratio']; omega
      have ih := ihl (s := 3 * s) (k := k / 3) (by omega) h' hk'div
      simpa only [leafAt, if_pos hk'mod] using ih
    · by_cases hk1 : k % 3 = 1
      · have h' : leafAt m' (a + s) (3 * s) (k / 3) = (t', a₀, s₀, j) := by
          simpa only [leafAt, if_neg hk0, if_pos hk1] using h
        obtain ⟨q, _hqpos, hs₀, _hval⟩ := leafAt_spec m' h'
        have hratio : s₀ / s = 3 * q := by
          rw [hs₀, show (3 * s) * q = s * (3 * q) by ring]
          exact Nat.mul_div_cancel_left (3 * q) hs
        have hratio' : s₀ / (3 * s) = q := by
          rw [hs₀]
          exact Nat.mul_div_cancel_left q (by omega)
        rw [hratio] at hk'
        have hk_eq : k = 3 * (k / 3) + 1 := by omega
        have hk'eq : k' = 3 * (k / 3 + m * q) + 1 := by
          have hmq : m * (3 * q) = 3 * (m * q) := by ring
          omega
        have hk'mod0 : ¬ k' % 3 = 0 := by omega
        have hk'mod1 : k' % 3 = 1 := by omega
        have hk'div : k' / 3 = k / 3 + m * (s₀ / (3 * s)) := by
          rw [hratio']; omega
        have ih := ihm (s := 3 * s) (k := k / 3) (by omega) h' hk'div
        simpa only [leafAt, if_neg hk'mod0, if_pos hk'mod1] using ih
      · have h' : leafAt r (a + 2 * s) (3 * s) (k / 3) = (t', a₀, s₀, j) := by
          simpa only [leafAt, if_neg hk0, if_neg hk1] using h
        obtain ⟨q, _hqpos, hs₀, _hval⟩ := leafAt_spec r h'
        have hratio : s₀ / s = 3 * q := by
          rw [hs₀, show (3 * s) * q = s * (3 * q) by ring]
          exact Nat.mul_div_cancel_left (3 * q) hs
        have hratio' : s₀ / (3 * s) = q := by
          rw [hs₀]
          exact Nat.mul_div_cancel_left q (by omega)
        rw [hratio] at hk'
        have hk_eq : k = 3 * (k / 3) + 2 := by omega
        have hk'eq : k' = 3 * (k / 3 + m * q) + 2 := by
          have hmq : m * (3 * q) = 3 * (m * q) := by ring
          omega
        have hk'mod0 : ¬ k' % 3 = 0 := by omega
        have hk'mod1 : ¬ k' % 3 = 1 := by omega
        have hk'div : k' / 3 = k / 3 + m * (s₀ / (3 * s)) := by
          rw [hratio']; omega
        have ih := ihr (s := 3 * s) (k := k / 3) (by omega) h' hk'div
        simpa only [leafAt, if_neg hk'mod0, if_neg hk'mod1] using ih

/-- A congruent larger number is the representative plus a multiple of
the modulus. -/
theorem exists_add_mul_of_mod_eq {a z s : ℕ} (h : a ≤ z)
    (hmod : z % s = a % s) : ∃ m, z = a + m * s := by
  by_cases hs : s = 0
  · subst hs
    simp only [Nat.mod_zero] at hmod
    exact ⟨0, by omega⟩
  · -- RISK: lemma name/orientation. `Nat.modEq_iff_dvd'` should give
    -- `a ≡ z [MOD s] ↔ s ∣ z - a` under `a ≤ z`; `hmod.symm` is the
    -- `Nat.ModEq` `a % s = z % s` by definition. Fallback: div/mod
    -- representations of `a` and `z` with `Nat.div_le_div_right`.
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' h).mp hmod.symm
    exact ⟨m, by rw [mul_comm] at hm; omega⟩

/-- **Residue-to-leaf at the root.** If the representative `a₀` (with
`2 ≤ a₀`) reaches the word leaf `(.word w, a₀, s₀, 0)` — a finite
`decide +kernel` check per row — then every `z ≥ a₀` with
`z % s₀ = a₀ % s₀` reaches the same leaf with parameter `(z - a₀) / s₀`.
The hypotheses `2 ≤ a₀` and `a₀ ≤ z` are necessary: the root parameter
is `z - 2` (truncated), and a congruent `z < a₀` need not reach the leaf
at all. In every row below `a₀` is the least residue `≥ 2` of its class
except `(5, 4)` and `(2, 2)`, where `2 ≤ z` supplies `a₀ ≤ z`. -/
theorem leafAt_of_residue {z a₀ s₀ : ℕ} {w : List ℕ}
    (ha₀ : 2 ≤ a₀) (hz : a₀ ≤ z) (hs₀ : 0 < s₀)
    (hmod : z % s₀ = a₀ % s₀)
    (hrep : leafAt cover 2 1 (a₀ - 2) = (.word w, a₀, s₀, 0)) :
    leafAt cover 2 1 (z - 2) = (.word w, a₀, s₀, (z - a₀) / s₀) := by
  obtain ⟨m, hm⟩ := exists_add_mul_of_mod_eq hz hmod
  have hper := leafAt_periodic cover (a := 2) (s := 1) (k := a₀ - 2)
    (m := m) (t' := .word w) (a₀ := a₀) (s₀ := s₀) (j := 0)
    one_pos hrep (k' := z - 2) (by rw [Nat.div_one]; omega)
  have hm' : (z - a₀) / s₀ = m := by
    rw [hm, Nat.add_sub_cancel_left, Nat.mul_div_cancel m hs₀]
  rw [hm']
  simpa using hper

/-! ## 3. Word computations and leaf rows

Each `word_*` lemma is a closed computation at a concrete leaf form
with symbolic parameter `k`: the `stepForm` facts (and, for the
`[2,2,5]` rows, the gate `pay` fact) are `decide +kernel` on concrete
forms — `pay marks Ab Sb x` unfolds `marks` to its 12 concrete pairs and
checks `permit` (gcd conditions) and `small` (budget inequalities).
`wordGates` is then unfolded by its equation lemmas: at a non-gate op
the filter condition `(op = 4 ∨ op = 5) ∧ …` is false by `simp`; at the
op-5 gate the filter conditions are exactly `hpay` and the two mod
conditions on the gate form, discharged by `simp` from `hgate`/`hpay`.

RISK: (i) `decide +kernel` cost of the `stepForm`/`pay` facts — each is
a small closed computation, but `marks` unfolding goes through
`TriplingClockTwoNine.marks`; precedent `literal_mask` in the same
assembly file is `decide +kernel`. (ii) `simp [follow, hstep…]` relies
on `follow`'s equation shape `follow afford x (op :: rest) =
(stepForm afford x op).bind fun y => follow afford y rest` (plan §1);
if `follow` is a `foldlM`, the simp set needs adjusting, the `hstep`
facts are unchanged. (iii) `simp [wordGates, …]` relies on the sibling
`wordGates` equation lemmas matching plan §2. -/

/-- Tower leaf `(47,48)`, word `[3]`, finish form `(31,32)`. -/
theorem word_47_48 (k : ℕ) :
    wordGates marks (38 * 47) (38 * 48) k (47, 48) [3] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 47) (38 * 48)) (47, 48) [3]
      = some (31, 32) := by
  have hstep : stepForm (TriplingChargedClassRank.pay marks (38 * 47) (38 * 48))
      (47, 48) 3 = some (31, 32) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep]
  · simp [follow, hstep]

/-- Base leaf `(5,4)`, word `[2,1]`, finish form `(4,3)`. -/
theorem word_5_4 (k : ℕ) :
    wordGates marks (38 * 5) (38 * 4) k (5, 4) [2, 1] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 5) (38 * 4)) (5, 4) [2, 1]
      = some (4, 3) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 5) (38 * 4))
      (5, 4) 2 = some (8, 6) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 5) (38 * 4))
      (8, 6) 1 = some (4, 3) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2]
  · simp [follow, hstep1, hstep2]

/-- Base leaf `(2,2)`, word `[1]`, finish form `(1,1)`. -/
theorem word_2_2 (k : ℕ) :
    wordGates marks (38 * 2) (38 * 2) k (2, 2) [1] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 2) (38 * 2)) (2, 2) [1]
      = some (1, 1) := by
  have hstep : stepForm (TriplingChargedClassRank.pay marks (38 * 2) (38 * 2))
      (2, 2) 1 = some (1, 1) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep]
  · simp [follow, hstep]

/-- Base leaf `(11,48)`, word `[3]`, finish form `(7,32)`. -/
theorem word_11_48 (k : ℕ) :
    wordGates marks (38 * 11) (38 * 48) k (11, 48) [3] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 11) (38 * 48)) (11, 48) [3]
      = some (7, 32) := by
  have hstep : stepForm (TriplingChargedClassRank.pay marks (38 * 11) (38 * 48))
      (11, 48) 3 = some (7, 32) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep]
  · simp [follow, hstep]

/-- Base leaf `(31,144)`, word `[0,3,3]`, finish form `(27,128)`. -/
theorem word_31_144 (k : ℕ) :
    wordGates marks (38 * 31) (38 * 144) k (31, 144) [0, 3, 3] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 31) (38 * 144)) (31, 144)
      [0, 3, 3] = some (27, 128) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 31) (38 * 144))
      (31, 144) 0 = some (62, 288) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 31) (38 * 144))
      (62, 288) 3 = some (41, 192) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 31) (38 * 144))
      (41, 192) 3 = some (27, 128) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3]
  · simp [follow, hstep1, hstep2, hstep3]

/-- Lower-arm leaf `(139,144)`, word `[0,3,3]`, finish form `(123,128)`. -/
theorem word_139_144 (k : ℕ) :
    wordGates marks (38 * 139) (38 * 144) k (139, 144) [0, 3, 3] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 139) (38 * 144)) (139, 144)
      [0, 3, 3] = some (123, 128) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 139) (38 * 144))
      (139, 144) 0 = some (278, 288) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 139) (38 * 144))
      (278, 288) 3 = some (185, 192) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 139) (38 * 144))
      (185, 192) 3 = some (123, 128) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3]
  · simp [follow, hstep1, hstep2, hstep3]

/-- `n` leaf `(615,1728)` (`j % 9 ∈ {0,3,6}`), word `[2,2,5]`:
forms `(615,1728) → (923,2592) → (1385,3888) --op5--> (154,432)`;
the op-5 gate form is `(154,432)`, which is also the finish form. -/
theorem word_615_1728 (k : ℕ) :
    wordGates marks (38 * 615) (38 * 1728) k (615, 1728) [2, 2, 5]
      = [154 + 432 * k] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 615) (38 * 1728))
      (615, 1728) [2, 2, 5] = some (154, 432) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 615) (38 * 1728))
      (615, 1728) 2 = some (923, 2592) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 615) (38 * 1728))
      (923, 2592) 2 = some (1385, 3888) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 615) (38 * 1728))
      (1385, 3888) 5 = some (154, 432) := by decide +kernel
  have hgate : gateForm 5 (1385, 3888) = (154, 432) := by decide +kernel
  have hpay : TriplingChargedClassRank.pay marks (38 * 615) (38 * 1728)
      (154, 432) = true := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3, hgate, hpay, value]
  · simp [follow, hstep1, hstep2, hstep3]

/-- `n` leaf `(39,5184)` (`j % 9 = 8`), word `[2,2,5]`:
forms `(39,5184) → (59,7776) → (89,11664) --op5--> (10,1296)`. -/
theorem word_39_5184 (k : ℕ) :
    wordGates marks (38 * 39) (38 * 5184) k (39, 5184) [2, 2, 5]
      = [10 + 1296 * k] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 39) (38 * 5184))
      (39, 5184) [2, 2, 5] = some (10, 1296) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 39) (38 * 5184))
      (39, 5184) 2 = some (59, 7776) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 39) (38 * 5184))
      (59, 7776) 2 = some (89, 11664) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 39) (38 * 5184))
      (89, 11664) 5 = some (10, 1296) := by decide +kernel
  have hgate : gateForm 5 (89, 11664) = (10, 1296) := by decide +kernel
  have hpay : TriplingChargedClassRank.pay marks (38 * 39) (38 * 5184)
      (10, 1296) = true := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3, hgate, hpay, value]
  · simp [follow, hstep1, hstep2, hstep3]

/-- `n` leaf `(1191,5184)` (`j % 9 = 1`), word `[2,2,5]`:
forms `(1191,5184) → (1787,7776) → (2681,11664) --op5--> (298,1296)`. -/
theorem word_1191_5184 (k : ℕ) :
    wordGates marks (38 * 1191) (38 * 5184) k (1191, 5184) [2, 2, 5]
      = [298 + 1296 * k] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 1191) (38 * 5184))
      (1191, 5184) [2, 2, 5] = some (298, 1296) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 1191) (38 * 5184))
      (1191, 5184) 2 = some (1787, 7776) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 1191) (38 * 5184))
      (1787, 7776) 2 = some (2681, 11664) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 1191) (38 * 5184))
      (2681, 11664) 5 = some (298, 1296) := by decide +kernel
  have hgate : gateForm 5 (2681, 11664) = (298, 1296) := by decide +kernel
  have hpay : TriplingChargedClassRank.pay marks (38 * 1191) (38 * 5184)
      (298, 1296) = true := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3, hgate, hpay, value]
  · simp [follow, hstep1, hstep2, hstep3]

/-- `n` leaf `(4647,5184)` (`j % 9 = 7`), word `[2,2,5]`:
forms `(4647,5184) → (6971,7776) → (10457,11664) --op5--> (1162,1296)`. -/
theorem word_4647_5184 (k : ℕ) :
    wordGates marks (38 * 4647) (38 * 5184) k (4647, 5184) [2, 2, 5]
      = [1162 + 1296 * k] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 4647) (38 * 5184))
      (4647, 5184) [2, 2, 5] = some (1162, 1296) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 4647) (38 * 5184))
      (4647, 5184) 2 = some (6971, 7776) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 4647) (38 * 5184))
      (6971, 7776) 2 = some (10457, 11664) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 4647) (38 * 5184))
      (10457, 11664) 5 = some (1162, 1296) := by decide +kernel
  have hgate : gateForm 5 (10457, 11664) = (1162, 1296) := by decide +kernel
  have hpay : TriplingChargedClassRank.pay marks (38 * 4647) (38 * 5184)
      (1162, 1296) = true := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3, hgate, hpay, value]
  · simp [follow, hstep1, hstep2, hstep3]

/-- Lower-arm leaf `(7291,62208)`, word `[2,2,1,2,2,1,2,1]`, gate-free,
finish form `(6922,59049)`. Forms:
`(7291,62208) → (10937,93312) → (16406,139968) → (8203,69984) →
(12305,104976) → (18458,157464) → (9229,78732) → (13844,118098) →
(6922,59049)`. -/
theorem word_7291_62208 (k : ℕ) :
    wordGates marks (38 * 7291) (38 * 62208) k (7291, 62208)
      [2, 2, 1, 2, 2, 1, 2, 1] = [] ∧
    follow (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (7291, 62208) [2, 2, 1, 2, 2, 1, 2, 1] = some (6922, 59049) := by
  have hstep1 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (7291, 62208) 2 = some (10937, 93312) := by decide +kernel
  have hstep2 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (10937, 93312) 2 = some (16406, 139968) := by decide +kernel
  have hstep3 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (16406, 139968) 1 = some (8203, 69984) := by decide +kernel
  have hstep4 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (8203, 69984) 2 = some (12305, 104976) := by decide +kernel
  have hstep5 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (12305, 104976) 2 = some (18458, 157464) := by decide +kernel
  have hstep6 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (18458, 157464) 1 = some (9229, 78732) := by decide +kernel
  have hstep7 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (9229, 78732) 2 = some (13844, 118098) := by decide +kernel
  have hstep8 : stepForm (TriplingChargedClassRank.pay marks (38 * 7291) (38 * 62208))
      (13844, 118098) 1 = some (6922, 59049) := by decide +kernel
  refine ⟨?_, ?_⟩
  · simp [wordGates, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7, hstep8]
  · simp [follow, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7, hstep8]

/-- Row assembly: residue-to-leaf plus the four word-leaf navigation
equations at `F = 38`. The representative check `hrep` is the only
kernel extraction from `cover` per row.
RISK: `decide +kernel` cost of each `hrep` is unknown (prototype
examples queued, result unknown); the `(7291,62208)` extraction, inside
bank entry `(91,144)`, is the deepest. Representatives `(39,5184)`,
`(1191,5184)`, `(4647,5184)`, `(7291,62208)` use `z = a₀` itself rather
than the smallest `n`-row representative; this is forced by
`leafAt_periodic` from any known representative in the class, so it is
not an extra mathematical assumption, only a different kernel path. -/
theorem leaf_row_of_rep {z a₀ s₀ : ℕ} {w : List ℕ}
    (ha₀ : 2 ≤ a₀) (hz : a₀ ≤ z) (hs₀ : 0 < s₀)
    (hmod : z % s₀ = a₀ % s₀)
    (hrep : leafAt cover 2 1 (a₀ - 2) = (.word w, a₀, s₀, 0)) :
    leafGates marks 38 cover 2 1 (z - 2)
        = wordGates marks (38 * a₀) (38 * s₀) ((z - a₀) / s₀) (a₀, s₀) w ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2)
        = wordGates marks (38 * a₀) (38 * s₀) ((z - a₀) / s₀) (a₀, s₀) w ∧
    leafSuccs marks 38 cover 2 1 (z - 2)
        = (match follow (TriplingChargedClassRank.pay marks (38 * a₀) (38 * s₀))
            (a₀, s₀) w with
          | some f => [value f ((z - a₀) / s₀)]
          | none => []) ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2)
        = (match follow (TriplingChargedClassRank.pay marks (38 * a₀) (38 * s₀))
            (a₀, s₀) w with
          | some f => [value f ((z - a₀) / s₀)]
          | none => []) := by
  have hleaf := leafAt_of_residue ha₀ hz hs₀ hmod hrep
  exact ⟨leafGates_word hleaf, leafGatesChosen_word hleaf,
    leafSuccs_word hleaf, leafSuccChosen_word hleaf⟩

/-! ### Rows

Each row: gates (both and chosen), then successors (both and chosen).
The final `omega` identifies the affine finish/gate value at
`k = (z - a₀) / s₀` with the stated successor/gate formula, using the
residue hypothesis. -/

/-- Tower row: `z % 48 = 47`, leaf `(47,48)[3]`, gate-free,
successor `(2z-1)/3`. -/
theorem row_tower_47_48 {z : ℕ} (hz : z % 48 = 47) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [(2 * z - 1) / 3] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [(2 * z - 1) / 3] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 47) (s₀ := 48)
    (w := [3]) (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_47_48 ((z - 47) / 48)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- Base row: `z % 4 = 1`, `2 ≤ z` (so `5 ≤ z`), leaf `(5,4)[2,1]`,
gate-free, successor `(3z+1)/4`. -/
theorem row_5_4 {z : ℕ} (hz2 : 2 ≤ z) (hz : z % 4 = 1) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [(3 * z + 1) / 4] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [(3 * z + 1) / 4] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 5) (s₀ := 4)
    (w := [2, 1]) (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_5_4 ((z - 5) / 4)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- Base row: `z` even, `2 ≤ z`, leaf `(2,2)[1]`, gate-free,
successor `z/2`. -/
theorem row_2_2 {z : ℕ} (hz2 : 2 ≤ z) (hz : z % 2 = 0) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [z / 2] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [z / 2] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 2) (s₀ := 2)
    (w := [1]) (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_2_2 ((z - 2) / 2)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- Base row: `z % 48 = 11`, leaf `(11,48)[3]`, gate-free,
successor `(2z-1)/3`. -/
theorem row_11_48 {z : ℕ} (hz : z % 48 = 11) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [(2 * z - 1) / 3] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [(2 * z - 1) / 3] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 11) (s₀ := 48)
    (w := [3]) (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_11_48 ((z - 11) / 48)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- Base row: `z % 144 = 31`, leaf `(31,144)[0,3,3]`, gate-free,
successor `(8z-5)/9`. -/
theorem row_31_144 {z : ℕ} (hz : z % 144 = 31) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [(8 * z - 5) / 9] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [(8 * z - 5) / 9] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 31) (s₀ := 144)
    (w := [0, 3, 3]) (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_31_144 ((z - 31) / 144)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- Lower-arm row: `z % 144 = 139`, leaf `(139,144)[0,3,3]`, gate-free,
successor `(8z-5)/9` (finish form `(123,128)`:
`z = 139 + 144k ↦ 123 + 128k = (8z-5)/9`). -/
theorem row_139_144 {z : ℕ} (hz : z % 144 = 139) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [(8 * z - 5) / 9] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [(8 * z - 5) / 9] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 139) (s₀ := 144)
    (w := [0, 3, 3]) (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_139_144 ((z - 139) / 144)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- `n` row, `j % 9 ∈ {0,3,6}`: `n = 615 + 576j`, leaf `(615,1728)[2,2,5]`,
gates `[154 + 144j]` (i.e. `[B]`), successor `154 + 144j`.
RISK: the `omega` calls must split the disjunction `hj`; if they do not,
`rcases hj with hj | hj | hj` first and repeat the proof per case. -/
theorem row_n_036 {j : ℕ} (hj : j % 9 = 0 ∨ j % 9 = 3 ∨ j % 9 = 6) :
    leafGates marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafGatesChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccs marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := 615 + 576 * j)
    (a₀ := 615) (s₀ := 1728) (w := [2, 2, 5])
    (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_615_1728 ((615 + 576 * j - 615) / 1728)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- `n` row, `j % 9 = 8`: leaf `(39,5184)[2,2,5]`, gate form `(10,1296)`,
gates `[154 + 144j]`, successor `154 + 144j`. -/
theorem row_n_8 {j : ℕ} (hj : j % 9 = 8) :
    leafGates marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafGatesChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccs marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := 615 + 576 * j)
    (a₀ := 39) (s₀ := 5184) (w := [2, 2, 5])
    (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_39_5184 ((615 + 576 * j - 39) / 5184)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- `n` row, `j % 9 = 1`: leaf `(1191,5184)[2,2,5]`, gate form
`(298,1296)`, gates `[154 + 144j]`, successor `154 + 144j`. -/
theorem row_n_1 {j : ℕ} (hj : j % 9 = 1) :
    leafGates marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafGatesChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccs marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := 615 + 576 * j)
    (a₀ := 1191) (s₀ := 5184) (w := [2, 2, 5])
    (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_1191_5184 ((615 + 576 * j - 1191) / 5184)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-- `n` row, `j % 9 = 7`: leaf `(4647,5184)[2,2,5]`, gate form
`(1162,1296)`, gates `[154 + 144j]`, successor `154 + 144j`. -/
theorem row_n_7 {j : ℕ} (hj : j % 9 = 7) :
    leafGates marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafGatesChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccs marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] ∧
    leafSuccChosen marks 38 cover 2 1 ((615 + 576 * j) - 2) = [154 + 144 * j] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := 615 + 576 * j)
    (a₀ := 4647) (s₀ := 5184) (w := [2, 2, 5])
    (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_4647_5184 ((615 + 576 * j - 4647) / 5184)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

/-! ## 4. Lower-arm leaf row -/

/-- Lower-arm row: `z % 62208 = 7291`, leaf `(7291,62208)[2,2,1,2,2,1,2,1]`,
gate-free, successor `(243z+319)/256` (finish form `(6922,59049)`:
`z = 7291 + 62208k ↦ 6922 + 59049k`). -/
theorem row_lower_7291_62208 {z : ℕ} (hz : z % 62208 = 7291) :
    leafGates marks 38 cover 2 1 (z - 2) = [] ∧
    leafGatesChosen marks 38 cover 2 1 (z - 2) = [] ∧
    leafSuccs marks 38 cover 2 1 (z - 2) = [(243 * z + 319) / 256] ∧
    leafSuccChosen marks 38 cover 2 1 (z - 2) = [(243 * z + 319) / 256] := by
  obtain ⟨hg, hgc, hs, hsc⟩ := leaf_row_of_rep (z := z) (a₀ := 7291)
    (s₀ := 62208) (w := [2, 2, 1, 2, 2, 1, 2, 1])
    (by norm_num) (by omega) (by norm_num) (by omega)
    (by decide +kernel)
  have hw := word_7291_62208 ((z - 7291) / 62208)
  rw [hg, hgc, hs, hsc, hw.1, hw.2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [value] <;> omega

end CollatzConjecture.SelectiveQlist
