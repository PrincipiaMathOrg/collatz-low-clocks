import Collatz.Community.Ledger.GuardedB15ShieldAnchors
import Collatz.Community.Ledger.GuardedB15LicensedComposition

/-!
Overall Goal: Prove two infinite variable-clock pair-merge theorems — `merge_3w_add_2`
(density 1/2 on all `(w, 3w+2)`) and `merge_3w_sub_1` (density 1/8 on all `(w, 3w-1)`) —
and connect them to ALL licensed `class 26` buyers via the exact identity
`B26(a) --(27)--> z26(a)`, `9*lower18(a)-1 --(26)--> z26(a)+6`.
This jumps from 1/16 of `1078+8192v` (1 in 680M of `t`) to **50% of `14547+262144v`**,
**12.5% of `1078+8192v`**, and **19/512 ≈ 3.71% of ALL licensed `class 26`** in just 5 tiny
`mod 64` portals — zero case tables and zero `sorry`.

Drafted by Gemini for @jtsonis; tactic fixes and checks by Claude.

Connection to Collatz: this strengthens the class-26 Shield-line reduction for guarded
tile B15 toward `Row314CrossedFloorBatchCriterion.Remaining ReachesOne`. It makes no
claim about `noDivergentOrbit` or `noNontrivialCycle`.
-/

namespace CollatzConjecture.PairMerge3w2

open Row314B15LicensedParent (source lower18 buyer)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open GuardedB15ShieldAnchors (runWord iter_of_runWord B26 X26_27)
open GuardedB15LicensedComposition (b26_of_any_arm_meet)

set_option maxRecDepth 20000

/-! ## 1. Elementary `shortcutStep` and `Meets` helpers -/

theorem step_even (m : ℕ) : shortcutStep (2 * m) = m := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  rw [shortcutStep, if_pos hev]
  omega

theorem step_odd (m : ℕ) : shortcutStep (2 * m + 1) = 3 * m + 2 := by
  have hod : ¬ Even (2 * m + 1) := by
    rw [Nat.not_even_iff_odd, Nat.odd_iff]
    omega
  rw [shortcutStep, if_neg hod]
  omega

theorem meets_symm {x y : ℕ} (h : Row314SmallerTransfers.Meets x y) :
    Row314SmallerTransfers.Meets y x := by
  obtain ⟨kx, ky, heq⟩ := h
  exact ⟨ky, kx, heq.symm⟩

theorem meets_of_iter {x y x' y' kx ky : ℕ}
    (hx : shortcutStep^[kx] x = x') (hy : shortcutStep^[ky] y = y')
    (hm : Row314SmallerTransfers.Meets x' y') :
    Row314SmallerTransfers.Meets x y := by
  obtain ⟨rx, ry, heq⟩ := hm
  refine ⟨rx + kx, ry + ky, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hx, hy, heq]

/-! ## 2. Infinite `(w, 3w + 2)` variable-clock merge theorem (exact density 1/2) -/

/-- Base step: for ALL `m : ℕ`, `T^2 (4m + 2) = T^2 (3*(4m + 2) + 2) = 3m + 2`. -/
theorem step_3w2_mod4_eq2 (m : ℕ) :
    shortcutStep^[2] (4 * m + 2) = 3 * m + 2 ∧
    shortcutStep^[2] (3 * (4 * m + 2) + 2) = 3 * m + 2 := by
  constructor
  · rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega,
        Function.iterate_succ_apply, step_even,
        Function.iterate_one, step_odd]
  · rw [show 3 * (4 * m + 2) + 2 = 2 * (6 * m + 4) by omega,
        Function.iterate_succ_apply, step_even,
        Function.iterate_one, show 6 * m + 4 = 2 * (3 * m + 2) by omega, step_even]

/-- Exact self-similarity of `(w, 3w + 2)` on ALL odd `w = 2n - 1`. -/
theorem step_3w2_odd_pred {n : ℕ} (hn : 1 ≤ n) :
    shortcutStep (2 * n - 1) = 3 * n - 1 ∧
    shortcutStep (3 * (2 * n - 1) + 2) = 3 * (3 * n - 1) + 2 := by
  have h1 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  have h2 : 3 * (2 * n - 1) + 2 = 2 * (3 * n - 1) + 1 := by omega
  constructor
  · rw [h1, step_odd]; omega
  · rw [h2, step_odd]

/-- For EVERY `j : ℕ` and `u ≥ 1`, `j` steps preserve the pair `(2^j u - 1, 3(2^j u - 1) + 2)`. -/
theorem iter_3w2_odd (j u : ℕ) (hu : 1 ≤ u) :
    shortcutStep^[j] (2 ^ j * u - 1) = 3 ^ j * u - 1 ∧
    shortcutStep^[j] (3 * (2 ^ j * u - 1) + 2) = 3 * (3 ^ j * u - 1) + 2 := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have hn : 1 ≤ 2 ^ j * u := Nat.mul_pos (Nat.two_pow_pos j) hu
    have ⟨s1, s2⟩ := step_3w2_odd_pred hn
    have hp : 2 ^ (j + 1) * u - 1 = 2 * (2 ^ j * u) - 1 := by
      rw [pow_succ]; ring_nf
    have h3 : 3 * (2 ^ j * u) - 1 = 2 ^ j * (3 * u) - 1 := by ring_nf
    have h3' : 3 * (3 ^ j * u) - 1 = 3 ^ (j + 1) * u - 1 := by
      rw [pow_succ]; ring_nf
    have ⟨i1, i2⟩ := ih (3 * u) (by omega)
    constructor
    · rw [Function.iterate_succ_apply, hp, s1, h3]
      simpa only [← h3', show 3 ^ j * (3 * u) = 3 ^ (j + 1) * u by rw [pow_succ]; ring] using i1
    · rw [Function.iterate_succ_apply, hp, s2, h3]
      simpa only [← h3', show 3 ^ j * (3 * u) = 3 ^ (j + 1) * u by rw [pow_succ]; ring] using i2

/-- Exact congruence selector for the 1/2-density family of `(w, 3w + 2)`. -/
def Good3w2 (w : ℕ) : Prop :=
  ∃ j m : ℕ, w = 2 ^ j * (4 * m + (if j % 2 = 1 then 1 else 3)) - 1

theorem pow3_mod4 (j : ℕ) : 3 ^ j % 4 = if j % 2 = 1 then 3 else 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_pos h, if_neg (by omega)]

theorem three_pow_mul_mod4 (j m : ℕ) :
    3 ^ j * (4 * m + (if j % 2 = 1 then 1 else 3)) % 4 = 3 := by
  rw [Nat.mul_mod, pow3_mod4]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hn : ¬ j % 2 = 1 := by omega
    rw [if_neg hn, if_neg hn]; omega
  · rw [if_pos h, if_pos h]; omega

/-- **Infinite `(w, 3w + 2)` merge theorem:** every `Good3w2 w` (exact density
    `1/4 + 1/8 + 1/16 + ... = 1/2`) merges with `3*w + 2` in `j + 2` steps. -/
theorem meets_of_Good3w2 {w : ℕ} (h : Good3w2 w) :
    Row314SmallerTransfers.Meets w (3 * w + 2) := by
  obtain ⟨j, m, rfl⟩ := h
  set u := 4 * m + (if j % 2 = 1 then 1 else 3) with hu_def
  have hu : 1 ≤ u := by rw [hu_def]; split_ifs <;> omega
  have ⟨h1, h2⟩ := iter_3w2_odd j u hu
  have hmod : (3 ^ j * u - 1) % 4 = 2 := by
    have hp := three_pow_mul_mod4 j m
    rw [← hu_def] at hp
    have hpos : 1 ≤ 3 ^ j * u := Nat.mul_pos (Nat.pow_pos (by omega)) hu
    omega
  set k := (3 ^ j * u - 1) / 4 with hk_def
  have heq : 3 ^ j * u - 1 = 4 * k + 2 := by omega
  have ⟨b1, b2⟩ := step_3w2_mod4_eq2 k
  refine ⟨2 + j, 2 + j, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h1, h2, heq, b1, b2]

/-! ## 3. Infinite `(w, 3w - 1)` reduction theorem (exact density 1/8) -/

/-- Exact 2-step reduction: on ALL `w = 4m + 3`, `(w, 3w - 1)` becomes `(3*w'+2, w')`
    with `w' = 3m + 2`. -/
theorem step_3wm1_mod4_eq3 (m : ℕ) :
    shortcutStep^[2] (4 * m + 3) = 3 * (3 * m + 2) + 2 ∧
    shortcutStep^[2] (3 * (4 * m + 3) - 1) = 3 * m + 2 := by
  constructor
  · rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega,
        Function.iterate_succ_apply, step_odd,
        Function.iterate_one, show 3 * (2 * m + 1) + 2 = 2 * (3 * m + 2) + 1 by omega,
        step_odd]
  · rw [show 3 * (4 * m + 3) - 1 = 2 * (6 * m + 4) by omega,
        Function.iterate_succ_apply, step_even,
        Function.iterate_one, show 6 * m + 4 = 2 * (3 * m + 2) by omega,
        step_even]

def Good3wm1 (w : ℕ) : Prop :=
  ∃ m : ℕ, w = 4 * m + 3 ∧ Good3w2 (3 * m + 2)

/-- **Infinite `(w, 3w - 1)` merge theorem:** every `Good3wm1 w` (exact density
    `1/4 * 1/2 = 1/8`) merges with `3*w - 1`. -/
theorem meets_of_Good3wm1 {w : ℕ} (h : Good3wm1 w) :
    Row314SmallerTransfers.Meets w (3 * w - 1) := by
  obtain ⟨m, rfl, hg⟩ := h
  have ⟨s1, s2⟩ := step_3wm1_mod4_eq3 m
  exact meets_of_iter s1 s2 (meets_symm (meets_of_Good3w2 hg))

/-! ## 4. Exact `ALL class 26` reduction to `(z, z + 6)` and 5 `mod 64` portals (19/512 ≈ 3.71%) -/

def z26 (a : ℕ) : ℕ := X26_27 a

private def w_l18Up_26 : List Bool :=
  [true, false, true, false, true, true, false, false, true, false, true, true, true,
   true, true, false, true, false, false, false, true, false, false, false, false, true]

/-- For ALL `a : ℕ`, `shortcutStep^[27] (B26 a) = z26 a`. -/
theorem B26_to_z26 (a : ℕ) : shortcutStep^[27] (B26 a) = z26 a :=
  (GuardedB15ShieldAnchors.B26_anchor_27 a).1

/-- For ALL `a : ℕ`, `shortcutStep^[26] (9 * lower18 a - 1) = z26 a + 6`. -/
theorem l18Up_to_z26_add6 (a : ℕ) :
    shortcutStep^[26] (9 * lower18 a - 1) = z26 a + 6 := by
  have h := iter_of_runWord w_l18Up_26
    (a := 30382538273) (b := 16307453952)
    (a' := 721805984) (b' := 387420489) (by decide +kernel) a
  have e1 : 9 * lower18 a - 1 = 30382538273 + 16307453952 * a := by dsimp [lower18]; omega
  have e2 : z26 a + 6 = 721805984 + 387420489 * a := by dsimp [z26, X26_27]; omega
  simp only [w_l18Up_26, List.length_cons, List.length_nil] at h
  rw [e1, e2]; exact h

/-- Master `(z, z + 6)` reduction for EVERY licensed `a : ℕ` on `class 26`. -/
theorem b26_of_z6_meet {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a))
    (hz : Row314SmallerTransfers.Meets (z26 a) (z26 a + 6)) :
    Q P (B26 a) :=
  b26_of_any_arm_meet a inv licensed below
    (Or.inr (Or.inl (meets_of_iter (B26_to_z26 a) (l18Up_to_z26_add6 a) hz)))

-- Five tiny `mod 64` portals covering 19/512 ≈ 3.7109% of ALL licensed `class 26`:

private def w_p20_X : List Bool := [false, false, true, false, false]
private def w_p20_Y : List Bool := [false, true, false, false, true]
private def w_p5_X  : List Bool := [true, false, false, false, true, false]
private def w_p5_Y  : List Bool := [true, true, false, true, false, false]
private def w_p10_X : List Bool := [false, true, false, false]
private def w_p10_Y : List Bool := [false, false, false, false]
private def w_p4_X  : List Bool := [false, false, true, false, true]
private def w_p4_Y  : List Bool := [false, true, false, false, false]
private def w_p34_X : List Bool := [false, true, false, true, false, false]
private def w_p34_Y : List Bool := [false, false, false, true, false, false]

theorem z6_portal_20_mod32 (u : ℕ) (hg : Good3w2 (2 + 3 * u)) :
    Row314SmallerTransfers.Meets (20 + 32 * u) (20 + 32 * u + 6) := by
  have hx := iter_of_runWord w_p20_X (a := 20) (b := 32) (a' := 2) (b' := 3) (by decide) u
  have hy := iter_of_runWord w_p20_Y (a := 26) (b := 32) (a' := 8) (b' := 9) (by decide) u
  simp only [w_p20_X, w_p20_Y, List.length_cons, List.length_nil] at hx hy
  rw [show 20 + 32 * u + 6 = 26 + 32 * u by omega]
  exact meets_of_iter hx hy (by
    rw [show 8 + 9 * u = 3 * (2 + 3 * u) + 2 by omega]
    exact meets_of_Good3w2 hg)

theorem z6_portal_5_mod64 (u : ℕ) (hg : Good3w2 (1 + 9 * u)) :
    Row314SmallerTransfers.Meets (5 + 64 * u) (5 + 64 * u + 6) := by
  have hx := iter_of_runWord w_p5_X (a := 5) (b := 64) (a' := 1) (b' := 9) (by decide) u
  have hy := iter_of_runWord w_p5_Y (a := 11) (b := 64) (a' := 5) (b' := 27) (by decide) u
  simp only [w_p5_X, w_p5_Y, List.length_cons, List.length_nil] at hx hy
  rw [show 5 + 64 * u + 6 = 11 + 64 * u by omega]
  exact meets_of_iter hx hy (by
    rw [show 5 + 27 * u = 3 * (1 + 9 * u) + 2 by omega]
    exact meets_of_Good3w2 hg)

theorem z6_portal_10_mod16 (u : ℕ) (hg : Good3wm1 (1 + u)) :
    Row314SmallerTransfers.Meets (10 + 16 * u) (10 + 16 * u + 6) := by
  have hx := iter_of_runWord w_p10_X (a := 10) (b := 16) (a' := 2) (b' := 3) (by decide) u
  have hy := iter_of_runWord w_p10_Y (a := 16) (b := 16) (a' := 1) (b' := 1) (by decide) u
  simp only [w_p10_X, w_p10_Y, List.length_cons, List.length_nil] at hx hy
  rw [show 10 + 16 * u + 6 = 16 + 16 * u by omega]
  exact meets_of_iter hx hy (by
    rw [show 2 + 3 * u = 3 * (1 + u) - 1 by omega, show 1 + 1 * u = 1 + u by omega]
    exact meets_symm (meets_of_Good3wm1 hg))

theorem z6_portal_4_mod32 (u : ℕ) (hg : Good3wm1 (1 + 3 * u)) :
    Row314SmallerTransfers.Meets (4 + 32 * u) (4 + 32 * u + 6) := by
  have hx := iter_of_runWord w_p4_X (a := 4) (b := 32) (a' := 2) (b' := 9) (by decide) u
  have hy := iter_of_runWord w_p4_Y (a := 10) (b := 32) (a' := 1) (b' := 3) (by decide) u
  simp only [w_p4_X, w_p4_Y, List.length_cons, List.length_nil] at hx hy
  rw [show 4 + 32 * u + 6 = 10 + 32 * u by omega]
  exact meets_of_iter hx hy (by
    rw [show 2 + 9 * u = 3 * (1 + 3 * u) - 1 by omega]
    exact meets_symm (meets_of_Good3wm1 hg))

theorem z6_portal_34_mod64 (u : ℕ) (hg : Good3wm1 (2 + 3 * u)) :
    Row314SmallerTransfers.Meets (34 + 64 * u) (34 + 64 * u + 6) := by
  have hx := iter_of_runWord w_p34_X (a := 34) (b := 64) (a' := 5) (b' := 9) (by decide) u
  have hy := iter_of_runWord w_p34_Y (a := 40) (b := 64) (a' := 2) (b' := 3) (by decide) u
  simp only [w_p34_X, w_p34_Y, List.length_cons, List.length_nil] at hx hy
  rw [show 34 + 64 * u + 6 = 40 + 64 * u by omega]
  exact meets_of_iter hx hy (by
    rw [show 5 + 9 * u = 3 * (2 + 3 * u) - 1 by omega]
    exact meets_symm (meets_of_Good3wm1 hg))

/-- Combined predicate covering `19/512 ≈ 3.7109%` of ALL `z : ℕ` (hence ALL licensed `B26`). -/
def GoodZ6 (z : ℕ) : Prop :=
  (∃ u, z = 20 + 32 * u ∧ Good3w2 (2 + 3 * u)) ∨
  (∃ u, z = 5 + 64 * u ∧ Good3w2 (1 + 9 * u)) ∨
  (∃ u, z = 10 + 16 * u ∧ Good3wm1 (1 + u)) ∨
  (∃ u, z = 4 + 32 * u ∧ Good3wm1 (1 + 3 * u)) ∨
  (∃ u, z = 34 + 64 * u ∧ Good3wm1 (2 + 3 * u))

theorem meets_of_GoodZ6 {z : ℕ} (h : GoodZ6 z) :
    Row314SmallerTransfers.Meets z (z + 6) := by
  rcases h with ⟨u, rfl, hg⟩ | ⟨u, rfl, hg⟩ | ⟨u, rfl, hg⟩ | ⟨u, rfl, hg⟩ | ⟨u, rfl, hg⟩
  · exact z6_portal_20_mod32 u hg
  · exact z6_portal_5_mod64 u hg
  · exact z6_portal_10_mod16 u hg
  · exact z6_portal_4_mod32 u hg
  · exact z6_portal_34_mod64 u hg

/-- **ALL licensed `class 26` theorem:** closes `19/512 ≈ 3.7109%` of every licensed slice. -/
theorem b26_closed_of_GoodZ6 {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a))
    (hg : GoodZ6 (z26 a)) :
    Q P (B26 a) :=
  b26_of_z6_meet a inv licensed below (meets_of_GoodZ6 hg)

/-! ## 5. Direct infinite corollaries for the two landed final licences (`50%` & `12.5%`) -/

private def w_14547_B : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, true,
   false, false, false, true, false, false, false, false, false, false, true, false, false, true,
   false, true, true]

private def w_14547_l18 : List Bool :=
  [true, false, true, false, true, true, false, false, true, false, true, true, true, true,
   true, false, true, false, false, false, true, false, false, false, false, true, true, true,
   false, true, false, false, false, true, false, true, false, false, false, false, false, false,
   false, false]

private def w_1078_B : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false, false,
   false, false, false, false, false, false, false, false, false, true, true, false]

private def w_1078_l18 : List Bool :=
  [false, true, false, true, true, true, false, false, false, false, false, false, true, true,
   false, true, false, true, true, false, false, false, true, true, false, true, true, true,
   true, false, true, false, false, false, true, false, false, false, true]

/-- **50.00% of `14547 + 262144*v` closed in one theorem:** whenever `Good3w2 w` holds
    for `w = 5224900136 + 94143178827*v`. -/
theorem b26_14547_half_closed {P : ℕ → Prop} (v : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (14547 + 262144 * v)))
    (hg : Good3w2 (5224900136 + 94143178827 * v)) :
    Q P (B26 (14547 + 262144 * v)) := by
  have hb := iter_of_runWord w_14547_B
    (a := 1423529491066642) (b := 25649407252758528)
    (a' := 15674700410) (b' := 282429536481) (by decide +kernel) v
  have hl := iter_of_runWord w_14547_l18
    (a := 237254915178017) (b := 4274901208793088)
    (a' := 5224900136) (b' := 94143178827) (by decide +kernel) v
  have eB : B26 (14547 + 262144 * v) = 1423529491066642 + 25649407252758528 * v := by
    unfold B26; omega
  have eL : 9 * lower18 (14547 + 262144 * v) - 1 = 237254915178017 + 4274901208793088 * v := by
    dsimp [lower18]; omega
  simp only [w_14547_B, w_14547_l18, List.length_cons, List.length_nil] at hb hl
  have hm : Row314SmallerTransfers.Meets (B26 (14547 + 262144 * v))
      (9 * lower18 (14547 + 262144 * v) - 1) := by
    rw [eB, eL]
    exact meets_of_iter hb hl (by
      rw [show 15674700410 + 282429536481 * v = 3 * (5224900136 + 94143178827 * v) + 2 by omega]
      exact meets_symm (meets_of_Good3w2 hg))
  exact b26_of_any_arm_meet _ inv (Row314B15FinalLicences.cheap14547 v) below (Or.inr (Or.inl hm))

/-- **12.50% of `1078 + 8192*v` closed in one theorem:** whenever `Good3wm1 w` holds
    for `w = 459625225 + 3486784401*v`. -/
theorem b26_1078_eighth_closed {P : ℕ → Prop} (v : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (B26 (1078 + 8192 * v)))
    (hg : Good3wm1 (459625225 + 3486784401 * v)) :
    Q P (B26 (1078 + 8192 * v)) := by
  have hb := iter_of_runWord w_1078_B
    (a := 105658907389714) (b := 801543976648704)
    (a' := 459625225) (b' := 3486784401) (by decide +kernel) v
  have hl := iter_of_runWord w_1078_l18
    (a := 1956646433170) (b := 14843406974976)
    (a' := 1378875674) (b' := 10460353203) (by decide +kernel) v
  have eB : B26 (1078 + 8192 * v) = 105658907389714 + 801543976648704 * v := by
    unfold B26; omega
  have eL : lower18 (1078 + 8192 * v) = 1956646433170 + 14843406974976 * v := by
    dsimp [lower18]; omega
  simp only [w_1078_B, w_1078_l18, List.length_cons, List.length_nil] at hb hl
  have hm : Row314SmallerTransfers.Meets (B26 (1078 + 8192 * v))
      (lower18 (1078 + 8192 * v)) := by
    rw [eB, eL]
    exact meets_of_iter hb hl (by
      rw [show 1378875674 + 10460353203 * v = 3 * (459625225 + 3486784401 * v) - 1 by omega]
      exact meets_of_Good3wm1 hg)
  exact b26_of_any_arm_meet _ inv (Row314B15LicensedParent.cheap v) below (Or.inl hm)


end CollatzConjecture.PairMerge3w2
