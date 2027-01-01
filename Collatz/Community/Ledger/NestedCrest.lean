import Collatz.Community.Ledger.CrestComplementMergers

/-!
# Nested crests: the merge funnel and the crest restart

Write `T` for `shortcutStep`. A *crest pair* is a pair `(X, Y)` with `X + 1 = 3^e (Y + 1)`.
`CrestComplementMergers` reduces the complementary crest half to the question whether the crest
pair `(3^d (Y+1) - 1, Y)` merges at an equal clock.

* **Funnel** (`one_step_merge`, `funnel`, `first_merge_funnel`). Two distinct numbers merge in one
  step only as `(3y+1, y)` with `y` odd. Hence every first equal-clock merge `T^(u+2) x = T^(u+2) y`,
  `T^(u+1) x ≠ T^(u+1) y`, passes at clock `u` through the `d = 1` crest `(3b+2, b)`, `b ≡ 2 (mod 4)`
  (the crest merge of `two_endings`), or through the side door `(9b+5, b)`, `b ≡ 3 (mod 4)`
  (`side_door`), in either order. So every merge of every pair is a *fresh* `d = 1` crest merge,
  apart from the side door.
* **Crest dynamics** (`crest_hold`, `crest_run`, `crest_entry_even`, `crest_entry_up`,
  `crest_entry_down`). Odd steps of `Y` keep a crest pair a crest pair with the same `e`, and these
  three one-step rows are the fresh crest entries.
* **Restart** (`crest_restart`, `crest_restart_cert`). Once the pair walk is in a crest state, the
  rest of the merge question is the original one with `d = e`, whatever the history.
* **Recursive certificates** (`NestedCert`, `NestedCert.merge`, `meetsSmaller_of_nestedCert`).
  A chain of residue-class prefixes, each ending in a crest state (with either orientation),
  closed by a `PairCert`, certifies an equal-clock merge, and so `MeetsSmaller` for every crest
  length.
-/

namespace CollatzConjecture.NestedCrest

open Function CollatzConjecture.MersenneMergerFamilies CollatzConjecture.CrestComplementMergers

private theorem sodd {w : ℕ} (hw : w % 2 = 1) : shortcutStep w = (3 * w + 1) / 2 := by
  have : ¬Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

private theorem seven {w : ℕ} (hw : w % 2 = 0) : shortcutStep w = w / 2 := by
  have : Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

/-! ## 1. The merge funnel -/

/-- Two distinct numbers with the same image are `(3y+1, y)` with `y` odd, in some order. -/
theorem one_step_merge {x y : ℕ} (hxy : x ≠ y) (h : shortcutStep x = shortcutStep y) :
    (y % 2 = 1 ∧ x = 3 * y + 1) ∨ (x % 2 = 1 ∧ y = 3 * x + 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rw [seven hx, seven hy] at h; omega
  · rw [seven hx, sodd hy] at h; omega
  · rw [sodd hx, seven hy] at h; omega
  · rw [sodd hx, sodd hy] at h; omega

/-- **Two-step funnel.** A merge at the second step (and not the first) comes from the `d = 1`
crest `(3y+2, y)`, `y ≡ 2 (mod 4)`, or from the side door `(9y+5, y)`, `y ≡ 3 (mod 4)`. -/
theorem funnel {x y : ℕ} (h2 : shortcutStep^[2] x = shortcutStep^[2] y)
    (h1 : shortcutStep x ≠ shortcutStep y) :
    (y % 4 = 2 ∧ x = 3 * y + 2) ∨ (y % 4 = 3 ∧ x = 9 * y + 5) ∨
      (x % 4 = 2 ∧ y = 3 * x + 2) ∨ (x % 4 = 3 ∧ y = 9 * x + 5) := by
  have h2' : shortcutStep (shortcutStep x) = shortcutStep (shortcutStep y) := h2
  have h := one_step_merge h1 h2'
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rw [seven hx, seven hy] at h; omega
  · rw [seven hx, sodd hy] at h; omega
  · rw [sodd hx, seven hy] at h; omega
  · rw [sodd hx, sodd hy] at h; omega

/-- The side door does merge at the second step. -/
theorem side_door (y : ℕ) (hy : y % 4 = 3) :
    shortcutStep^[2] (9 * y + 5) = shortcutStep^[2] y := by
  show shortcutStep (shortcutStep (9 * y + 5)) = shortcutStep (shortcutStep y)
  rw [seven (by omega : (9 * y + 5) % 2 = 0), seven (by omega : (9 * y + 5) / 2 % 2 = 0),
    sodd (by omega : y % 2 = 1), sodd (by omega : (3 * y + 1) / 2 % 2 = 1)]
  omega

/-- **Every first equal-clock merge goes through the funnel.** If `T^(u+2) x = T^(u+2) y` but
`T^(u+1) x ≠ T^(u+1) y`, then at clock `u` the pair is the `d = 1` crest `(3b+2, b)` with
`b ≡ 2 (mod 4)` or the side door `(9b+5, b)` with `b ≡ 3 (mod 4)`, in some order. -/
theorem first_merge_funnel {x y u : ℕ}
    (h : shortcutStep^[u + 2] x = shortcutStep^[u + 2] y)
    (hne : shortcutStep^[u + 1] x ≠ shortcutStep^[u + 1] y) :
    let a := shortcutStep^[u] x
    let b := shortcutStep^[u] y
    (b % 4 = 2 ∧ a = 3 * b + 2) ∨ (b % 4 = 3 ∧ a = 9 * b + 5) ∨
      (a % 4 = 2 ∧ b = 3 * a + 2) ∨ (a % 4 = 3 ∧ b = 9 * a + 5) := by
  intro a b
  apply funnel
  · rw [← iterate_add_apply, ← iterate_add_apply, show 2 + u = u + 2 by omega]
    exact h
  · intro heq
    apply hne
    rw [iterate_succ_apply', iterate_succ_apply']
    exact heq

/-! ## 2. Crest states: holding, odd runs and fresh entries -/

/-- An odd step of `Y` keeps the crest state `X + 1 = 3^e (Y + 1)`. -/
theorem crest_hold {X Y e : ℕ} (h : X + 1 = 3 ^ e * (Y + 1)) (hy : Y % 2 = 1) :
    shortcutStep X + 1 = 3 ^ e * (shortcutStep Y + 1) := by
  obtain ⟨q, hq⟩ : ∃ q, Y + 1 = 2 * q := ⟨(Y + 1) / 2, by omega⟩
  have hX : X + 1 = 2 * (3 ^ e * q) := by rw [h, hq]; ring
  rw [sodd (by omega : X % 2 = 1), sodd hy]
  have e2 : (3 * Y + 1) / 2 + 1 = 3 * q := by omega
  generalize hr : 3 ^ e * q = r at hX
  have e1 : (3 * X + 1) / 2 + 1 = 3 * r := by omega
  rw [e1, e2, ← hr]
  ring

/-- A whole odd run of `Y` keeps the crest state: if `Y + 1 = 2^j k` then
`T^j X + 1 = 3^e (T^j Y + 1)`. -/
theorem crest_run {X Y e j k : ℕ} (h : X + 1 = 3 ^ e * (Y + 1)) (hy : Y + 1 = 2 ^ j * k) :
    shortcutStep^[j] X + 1 = 3 ^ e * (shortcutStep^[j] Y + 1) := by
  have hX : X + 1 = 2 ^ j * (3 ^ e * k) := by rw [h, hy]; ring
  rw [odd_run j X _ hX, odd_run j Y k hy]
  ring

/-- Fresh crest entry, same level: `X + 2 = 3^e (Y + 2)` with `Y` even. -/
theorem crest_entry_even {X Y e : ℕ} (h : X + 2 = 3 ^ e * (Y + 2)) (hy : Y % 2 = 0) :
    shortcutStep X + 1 = 3 ^ e * (shortcutStep Y + 1) := by
  obtain ⟨q, hq⟩ : ∃ q, Y + 2 = 2 * q := ⟨(Y + 2) / 2, by omega⟩
  have hX : X + 2 = 2 * (3 ^ e * q) := by rw [h, hq]; ring
  rw [seven (by omega : X % 2 = 0), seven hy]
  have e2 : Y / 2 + 1 = q := by omega
  rw [e2]
  generalize 3 ^ e * q = r at hX ⊢
  omega

/-- Fresh crest entry, one level up: `X + 1 = 3^e (Y + 2)` with `Y` even. -/
theorem crest_entry_up {X Y e : ℕ} (h : X + 1 = 3 ^ e * (Y + 2)) (hy : Y % 2 = 0) :
    shortcutStep X + 1 = 3 ^ (e + 1) * (shortcutStep Y + 1) := by
  obtain ⟨q, hq⟩ : ∃ q, Y + 2 = 2 * q := ⟨(Y + 2) / 2, by omega⟩
  have hX : X + 1 = 2 * (3 ^ e * q) := by rw [h, hq]; ring
  rw [sodd (by omega : X % 2 = 1), seven hy]
  have e2 : Y / 2 + 1 = q := by omega
  rw [e2, pow_succ]
  generalize 3 ^ e = P at hX ⊢
  generalize hr : P * q = r at hX
  have e1 : (3 * X + 1) / 2 + 1 = 3 * r := by omega
  rw [e1, ← hr]
  ring

/-- Fresh crest entry, one level down: `X + 2 = 3^(e+1) (Y + 1)` with `Y` odd. -/
theorem crest_entry_down {X Y e : ℕ} (h : X + 2 = 3 ^ (e + 1) * (Y + 1)) (hy : Y % 2 = 1) :
    shortcutStep X + 1 = 3 ^ e * (shortcutStep Y + 1) := by
  obtain ⟨q, hq⟩ : ∃ q, Y + 1 = 2 * q := ⟨(Y + 1) / 2, by omega⟩
  have hX : X + 2 = 2 * (3 ^ e * (3 * q)) := by rw [h, hq, pow_succ]; ring
  rw [seven (by omega : X % 2 = 0), sodd hy]
  have e2 : (3 * Y + 1) / 2 + 1 = 3 * q := by omega
  rw [e2]
  generalize 3 ^ e * (3 * q) = r at hX ⊢
  omega

/-! ## 3. The crest restart -/

/-- **Crest restart.** If after `a` steps the pair is a crest pair of level `e`, and the fresh
crest pair `(3^e (Z+1) - 1, Z)`, `Z = T^a Y`, merges at clock `u`, then `X` and `Y` merge at the
equal clock `u + a`. -/
theorem crest_restart {X Y a e u : ℕ}
    (hc : shortcutStep^[a] X + 1 = 3 ^ e * (shortcutStep^[a] Y + 1))
    (hm : shortcutStep^[u] (3 ^ e * (shortcutStep^[a] Y + 1) - 1) =
      shortcutStep^[u] (shortcutStep^[a] Y)) :
    shortcutStep^[u + a] X = shortcutStep^[u + a] Y := by
  rw [iterate_add_apply, iterate_add_apply,
    show shortcutStep^[a] X = 3 ^ e * (shortcutStep^[a] Y + 1) - 1 by omega]
  exact hm

/-- The restart with a landed `PairCert` for the new level. -/
theorem crest_restart_cert {e : PairCert} (he : e.Valid) {X Y a : ℕ}
    (hc : shortcutStep^[a] X + 1 = 3 ^ e.d * (shortcutStep^[a] Y + 1))
    (hr : shortcutStep^[a] Y % 2 ^ e.u = e.c) :
    shortcutStep^[e.u + a] X = shortcutStep^[e.u + a] Y :=
  crest_restart hc (PairCert.merge he _ hr)

/-! ## 4. Recursive (nested) certificates -/

/-- A prefix certificate: for every `Y ≡ c (mod 2^a)`, after `a` steps the pair
`(3^d (Y+1) - 1, Y)` is a crest pair of level `e`; with `swap` the roles are exchanged, i.e.
`T^a Y + 1 = 3^e (T^a X + 1)`. -/
structure PrefixCert where
  d : ℕ
  a : ℕ
  c : ℕ
  e : ℕ
  swap : Bool
  deriving DecidableEq

def PrefixCert.Valid (p : PrefixCert) : Prop :=
  p.c < 2 ^ p.a ∧
    if p.swap then
      shortcutStep^[p.a] p.c + 1 = 3 ^ p.e * (shortcutStep^[p.a] (3 ^ p.d * (p.c + 1) - 1) + 1) ∧
        shortcutSlope p.a p.c = 3 ^ p.e * (shortcutSlope p.a (3 ^ p.d * (p.c + 1) - 1) * 3 ^ p.d)
    else
      shortcutStep^[p.a] (3 ^ p.d * (p.c + 1) - 1) + 1 = 3 ^ p.e * (shortcutStep^[p.a] p.c + 1) ∧
        shortcutSlope p.a (3 ^ p.d * (p.c + 1) - 1) * 3 ^ p.d = 3 ^ p.e * shortcutSlope p.a p.c

instance (p : PrefixCert) : Decidable p.Valid := by unfold PrefixCert.Valid; infer_instance

/-- Translation of the crest pair along the class `Y ≡ c (mod 2^a)`. -/
private theorem prefix_split (d a c Y : ℕ) (hY : Y % 2 ^ a = c) :
    shortcutStep^[a] (3 ^ d * (Y + 1) - 1) =
        shortcutStep^[a] (3 ^ d * (c + 1) - 1) +
          shortcutSlope a (3 ^ d * (c + 1) - 1) * (3 ^ d * (Y / 2 ^ a)) ∧
      shortcutStep^[a] Y = shortcutStep^[a] c + shortcutSlope a c * (Y / 2 ^ a) := by
  have hdiv := Nat.mod_add_div Y (2 ^ a)
  rw [hY] at hdiv
  set q := Y / 2 ^ a
  have h3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 1 ≤ 3 ^ d * (c + 1) := Nat.le_trans h3 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hX : 3 ^ d * (Y + 1) - 1 = (3 ^ d * (c + 1) - 1) + 2 ^ a * (3 ^ d * q) := by
    have : 3 ^ d * (Y + 1) = 3 ^ d * (c + 1) + 2 ^ a * (3 ^ d * q) := by
      rw [← hdiv]; ring
    omega
  refine ⟨?_, ?_⟩
  · rw [hX, shortcutIterate_add_pow]
  · conv_lhs => rw [← hdiv]
    rw [shortcutIterate_add_pow]

/-- The lower member of the crest pair after the prefix. -/
def PrefixCert.lower (p : PrefixCert) (Y : ℕ) : ℕ :=
  if p.swap then shortcutStep^[p.a] (3 ^ p.d * (Y + 1) - 1) else shortcutStep^[p.a] Y

/-- The upper member of the crest pair after the prefix. -/
def PrefixCert.upper (p : PrefixCert) (Y : ℕ) : ℕ :=
  if p.swap then shortcutStep^[p.a] Y else shortcutStep^[p.a] (3 ^ p.d * (Y + 1) - 1)

theorem PrefixCert.crest {p : PrefixCert} (hp : p.Valid) (Y : ℕ) (hY : Y % 2 ^ p.a = p.c) :
    p.upper Y + 1 = 3 ^ p.e * (p.lower Y + 1) := by
  obtain ⟨-, hv⟩ := hp
  obtain ⟨hXs, hYs⟩ := prefix_split p.d p.a p.c Y hY
  unfold PrefixCert.upper PrefixCert.lower
  cases hs : p.swap
  · rw [hs] at hv
    simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
    obtain ⟨hb, hsl⟩ := hv
    rw [hXs, hYs, ← mul_assoc, hsl]
    calc shortcutStep^[p.a] (3 ^ p.d * (p.c + 1) - 1) + 3 ^ p.e * shortcutSlope p.a p.c * (Y / 2 ^ p.a) + 1
        = (shortcutStep^[p.a] (3 ^ p.d * (p.c + 1) - 1) + 1) + 3 ^ p.e * shortcutSlope p.a p.c * (Y / 2 ^ p.a) := by ring
      _ = 3 ^ p.e * (shortcutStep^[p.a] p.c + shortcutSlope p.a p.c * (Y / 2 ^ p.a) + 1) := by rw [hb]; ring
  · rw [hs] at hv
    simp only [↓reduceIte] at hv ⊢
    obtain ⟨hb, hsl⟩ := hv
    rw [hXs, hYs, hsl]
    calc shortcutStep^[p.a] p.c + 3 ^ p.e * (shortcutSlope p.a (3 ^ p.d * (p.c + 1) - 1) * 3 ^ p.d) * (Y / 2 ^ p.a) + 1
        = (shortcutStep^[p.a] p.c + 1) + 3 ^ p.e * (shortcutSlope p.a (3 ^ p.d * (p.c + 1) - 1) * 3 ^ p.d) * (Y / 2 ^ p.a) := by ring
      _ = 3 ^ p.e * (shortcutStep^[p.a] (3 ^ p.d * (p.c + 1) - 1) + shortcutSlope p.a (3 ^ p.d * (p.c + 1) - 1) * (3 ^ p.d * (Y / 2 ^ p.a)) + 1) := by rw [hb]; ring

/-- Nested certificates: prefixes from crest to crest, closed by a `PairCert`. -/
inductive NestedCert where
  | leaf (e : PairCert)
  | node (p : PrefixCert) (r : NestedCert)

namespace NestedCert

def d : NestedCert → ℕ
  | leaf e => e.d
  | node p _ => p.d

def clock : NestedCert → ℕ
  | leaf e => e.u
  | node p r => r.clock + p.a

def Valid : NestedCert → Prop
  | leaf e => e.Valid
  | node p r => p.Valid ∧ r.d = p.e ∧ r.Valid

instance : (C : NestedCert) → Decidable C.Valid
  | leaf e => inferInstanceAs (Decidable e.Valid)
  | node p r =>
    have := (inferInstance : Decidable p.Valid)
    have : Decidable r.Valid := instDecidableValid r
    inferInstanceAs (Decidable (p.Valid ∧ r.d = p.e ∧ r.Valid))

/-- The residue conditions met by `Y` along the chain. -/
def Holds : NestedCert → ℕ → Prop
  | leaf e, Y => Y % 2 ^ e.u = e.c
  | node p r, Y => Y % 2 ^ p.a = p.c ∧ r.Holds (p.lower Y)

/-- **Soundness of nested certificates.** -/
theorem merge : ∀ (C : NestedCert), C.Valid → ∀ Y, C.Holds Y →
    shortcutStep^[C.clock] (3 ^ C.d * (Y + 1) - 1) = shortcutStep^[C.clock] Y
  | leaf e, hv, Y, hY => PairCert.merge hv Y hY
  | node p r, ⟨hp, hd, hr⟩, Y, ⟨hY, hrest⟩ => by
    have hcr := p.crest hp Y hY
    have ih := merge r hr (p.lower Y) hrest
    rw [hd] at ih
    have hlow : 1 ≤ 3 ^ p.e * (p.lower Y + 1) :=
      Nat.mul_pos (pow_pos (by norm_num) _) (Nat.succ_pos _)
    have hup : p.upper Y = 3 ^ p.e * (p.lower Y + 1) - 1 := by omega
    rw [← hup] at ih
    show shortcutStep^[r.clock + p.a] (3 ^ p.d * (Y + 1) - 1) = shortcutStep^[r.clock + p.a] Y
    rw [iterate_add_apply, iterate_add_apply]
    unfold PrefixCert.upper PrefixCert.lower at ih
    cases hs : p.swap
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at ih
      exact ih
    · simp only [hs, ↓reduceIte] at ih
      exact ih.symm

end NestedCert

/-- Any valid nested certificate gives `MeetsSmaller` for every crest length. -/
theorem meetsSmaller_of_nestedCert {C : NestedCert} (hC : C.Valid) (hd : 1 ≤ C.d) (j k n : ℕ)
    (hn : n + 1 = 2 ^ (j + C.d) * k) (hpos : 2 ≤ 2 ^ j * k) (hH : C.Holds (3 ^ j * k - 1)) :
    MeetsSmaller n := by
  refine meetsSmaller_of_crest_pair j C.d k n C.clock hd hn hpos ?_
  have hk : 1 ≤ 3 ^ j * k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hpos; simp at hpos
    · exact Nat.mul_pos (pow_pos (by norm_num : (0:ℕ) < 3) j) h0
  have h := C.merge hC _ hH
  rwa [Nat.sub_add_cancel hk] at h

/-! ## 5. Examples -/

/-- The `d = 1` crest merge as a `PairCert` (`two_endings`). -/
def hartLeaf : PairCert := ⟨1, 2, 2⟩

theorem hartLeaf_valid : hartLeaf.Valid := by decide

/-- The cheapest complementary class `Y ≡ 184 (mod 256)` (`crest_complement_43`) is a fresh,
role-swapped `d = 1` crest after 6 steps, followed by the crest merge. -/
def nested43 : NestedCert := .node ⟨1, 6, 56, 1, true⟩ (.leaf hartLeaf)

theorem nested43_valid : nested43.Valid := by decide

end CollatzConjecture.NestedCrest
