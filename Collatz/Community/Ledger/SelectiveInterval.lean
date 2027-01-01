import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

/-!
# Selective queried-set interval lemma

The interval lemma `TriplingChargedClassRank.interval_of` funds every admitted
comparison below a wallet bound. Here the funding hypothesis is weakened to
exactly the gate values encountered while descending `x` through a checked
cover: `Queried bl t x c` means `c` is a gate value (op 4 or op 5) in the leaf
word reached at some descent step from `x`, with both fork branches included
but the exact two/three branch and the exact finish-form successor relation.
`interval_of_selective` then gives `P x ↔ P 1` from comparisons at queried
helpers only, and `stop_selective` is the funded corollary. Queried helpers
satisfy `c < 38 * x`, `c % 9 = 1` and `Free bl c` (`Queried.bounds`).
-/

namespace CollatzConjecture.SelectiveInterval

open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute
open private small_sound finish_sound test_mod linear double_label odd_label
  from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The form whose comparison an op 4 / op 5 gate queries, at current form `f`. -/
def gateForm (op : ℕ) (f : Form) : Form :=
  if op = 4 then f else ((f.1 + 1) / 9, f.2 / 9)

/-- `c` is a gate value encountered following word `w` from leaf form `(a, s)`
at parameter `k`, under budget `(Ab, Sb)`. The pay and mod conditions are the
ones `stepForm` checks when the gate actually fires; carrying them here makes
the bounds provable. -/
def GateWord (bl : List (ℕ × ℕ)) (Ab Sb a s k : ℕ) (w : List ℕ) (c : ℕ) : Prop :=
  ∃ pre op post f, w = pre ++ op :: post ∧ (op = 4 ∨ op = 5) ∧
    follow (TriplingChargedClassRank.pay bl Ab Sb) (a, s) pre = some f ∧
    TriplingChargedClassRank.pay bl Ab Sb (gateForm op f) = true ∧
    (gateForm op f).1 % 9 = 1 ∧ (gateForm op f).2 % 9 = 0 ∧
    c = value (gateForm op f) k

/-- Gate values in a cover leaf at `(a, s, k)` under factor `F`: exact
two/three branch, both fork branches under the original budget `(F*a, F*s)`. -/
def GateLeaf (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → ℕ → Prop
  | .word w, a, s, k, c => GateWord bl (F * a) (F * s) a s k w c
  | .fork pre l r, a, s, k, c =>
      GateWord bl (F * a) (F * s) a s k pre c ∨
      ∃ x, follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre = some x ∧
        (GateWord bl (F * a) (F * s) ((x.1 - 1) / 2) (x.2 / 2) k l c ∨
         GateWord bl (F * a) (F * s) (2 * x.1 + 1) (2 * x.2) k r c)
  | .two l r, a, s, k, c =>
      if k % 2 = 0 then GateLeaf bl F l a (2 * s) (k / 2) c
      else GateLeaf bl F r (a + s) (2 * s) (k / 2) c
  | .three l m r, a, s, k, c =>
      if k % 3 = 0 then GateLeaf bl F l a (3 * s) (k / 3) c
      else if k % 3 = 1 then GateLeaf bl F m (a + s) (3 * s) (k / 3) c
      else GateLeaf bl F r (a + 2 * s) (3 * s) (k / 3) c

/-- Possible descent successors of a cover leaf: finish-form values, exact
two/three branch, both fork branches. -/
def LeafSucc (bl : List (ℕ × ℕ)) (F : ℕ) : NCover → ℕ → ℕ → ℕ → ℕ → Prop
  | .word w, a, s, k, y =>
      ∃ f, follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) w = some f ∧
        y = value f k
  | .fork pre l r, a, s, k, y =>
      ∃ x, follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre = some x ∧
        ((∃ f, follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
            ((x.1 - 1) / 2, x.2 / 2) l = some f ∧ y = value f k) ∨
         (∃ f, follow (TriplingChargedClassRank.pay bl (F * a) (F * s))
            (2 * x.1 + 1, 2 * x.2) r = some f ∧ y = value f k))
  | .two l r, a, s, k, y =>
      if k % 2 = 0 then LeafSucc bl F l a (2 * s) (k / 2) y
      else LeafSucc bl F r (a + s) (2 * s) (k / 2) y
  | .three l m r, a, s, k, y =>
      if k % 3 = 0 then LeafSucc bl F l a (3 * s) (k / 3) y
      else if k % 3 = 1 then LeafSucc bl F m (a + s) (3 * s) (k / 3) y
      else LeafSucc bl F r (a + 2 * s) (3 * s) (k / 3) y

/-- `c` is queried while descending `z` through cover `t`: a gate value at the
leaf for `z`, or queried from a possible successor. -/
inductive Queried (bl : List (ℕ × ℕ)) (t : NCover) : ℕ → ℕ → Prop
  | here {z c : ℕ} (hz : 2 ≤ z) (h : GateLeaf bl 38 t 2 1 (z - 2) c) :
      Queried bl t z c
  | step {z y c : ℕ} (hz : 2 ≤ z) (hy : 0 < y) (hlt : y < z)
      (succ : LeafSucc bl 38 t 2 1 (z - 2) y) (h : Queried bl t y c) :
      Queried bl t z c

theorem GateWord.bounds {bl : List (ℕ × ℕ)} {Ab Sb a s k : ℕ} {w : List ℕ} {c : ℕ}
    (h : GateWord bl Ab Sb a s k w c) :
    c < Ab + Sb * k ∧ c % 9 = 1 ∧ Free bl c := by
  obtain ⟨pre, op, post, f, -, -, -, hpay, h1, h2, rfl⟩ := h
  obtain ⟨hpermit, hsmall⟩ := Bool.and_eq_true_iff.mp hpay
  have strict : 1 * value (gateForm op f) k < Ab + Sb * k := small_sound hsmall k
  rw [one_mul] at strict
  refine ⟨strict, ?_, permit_free hpermit k⟩
  exact test_mod _ _ k 9 1 h1 h2

theorem GateLeaf.bounds {bl : List (ℕ × ℕ)} {F : ℕ} (t : NCover) (a s k c : ℕ)
    (h : GateLeaf bl F t a s k c) :
    c < F * (a + s * k) ∧ c % 9 = 1 ∧ Free bl c := by
  induction t generalizing a s k with
  | word w =>
    obtain ⟨h1, h2, h3⟩ := GateWord.bounds h
    refine ⟨?_, h2, h3⟩
    have e : F * (a + s * k) = F * a + F * s * k := by ring
    rw [e]; exact h1
  | fork pre l r =>
    rcases h with h | ⟨x, -, h | h⟩ <;>
      (obtain ⟨h1, h2, h3⟩ := GateWord.bounds h;
       refine ⟨?_, h2, h3⟩;
       have e : F * (a + s * k) = F * a + F * s * k := by ring;
       rw [e]; exact h1)
  | two l r hl hr =>
    by_cases hk : k % 2 = 0
    · simp only [GateLeaf, if_pos hk] at h
      obtain ⟨h1, h2, h3⟩ := hl _ _ _ h
      refine ⟨?_, h2, h3⟩
      have e : a + 2 * s * (k / 2) = a + s * k := by
        have hk2 : k = 2 * (k / 2) := by omega
        conv_rhs => rw [hk2]
        ring
      rwa [e] at h1
    · simp only [GateLeaf, if_neg hk] at h
      obtain ⟨h1, h2, h3⟩ := hr _ _ _ h
      refine ⟨?_, h2, h3⟩
      have e : a + s + 2 * s * (k / 2) = a + s * k := by
        have hk2 : k = 2 * (k / 2) + 1 := by omega
        conv_rhs => rw [hk2]
        ring
      rwa [e] at h1
  | three l m r hl hm hr =>
    by_cases hk : k % 3 = 0
    · simp only [GateLeaf, if_pos hk] at h
      obtain ⟨h1, h2, h3⟩ := hl _ _ _ h
      refine ⟨?_, h2, h3⟩
      have e : a + 3 * s * (k / 3) = a + s * k := by
        have hk3 : k = 3 * (k / 3) := by omega
        conv_rhs => rw [hk3]
        ring
      rwa [e] at h1
    · by_cases hk1 : k % 3 = 1
      · simp only [GateLeaf, if_neg hk, if_pos hk1] at h
        obtain ⟨h1, h2, h3⟩ := hm _ _ _ h
        refine ⟨?_, h2, h3⟩
        have e : a + s + 3 * s * (k / 3) = a + s * k := by
          have hk3 : k = 3 * (k / 3) + 1 := by omega
          conv_rhs => rw [hk3]
          ring
        rwa [e] at h1
      · simp only [GateLeaf, if_neg hk, if_neg hk1] at h
        obtain ⟨h1, h2, h3⟩ := hr _ _ _ h
        refine ⟨?_, h2, h3⟩
        have e : a + 2 * s + 3 * s * (k / 3) = a + s * k := by
          have hk3 : k = 3 * (k / 3) + 2 := by omega
          conv_rhs => rw [hk3]
          ring
        rwa [e] at h1

theorem Queried.bounds {bl : List (ℕ × ℕ)} {t : NCover} {x c : ℕ}
    (h : Queried bl t x c) : c < 38 * x ∧ c % 9 = 1 ∧ Free bl c := by
  induction h with
  | here hz h =>
    obtain ⟨h1, h2, h3⟩ := GateLeaf.bounds t 2 1 _ _ h
    exact ⟨by omega, h2, h3⟩
  | step hz hy hlt succ h ih =>
    exact ⟨by omega, ih.2.1, ih.2.2⟩

/-- A gate occurrence in a word: gate form `g` is queried at some position. -/
def Occurs (fee : Form → Bool) (x : Form) (w : List ℕ) (g : Form) : Prop :=
  ∃ pre op post f, w = pre ++ op :: post ∧ (op = 4 ∨ op = 5) ∧
    follow fee x pre = some f ∧ g = gateForm op f

private theorem move_label_sel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {fee : Form → Bool} {k : ℕ} {x : Form} {op : ℕ}
    (gate : ∀ g : Form, g = gateForm op x → (op = 4 ∨ op = 5) → fee g = true →
      g.1 % 9 = 1 → g.2 % 9 = 0 → 0 < value g k → value g k % 9 = 1 →
      (P (value g k) ↔ P (9 * value g k - 1)))
    (y : Form) (hm : stepForm fee x op = some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a, s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [stepForm] at hm; subst y
    simpa [value, Nat.mul_add, Nat.mul_assoc] using (double_label hp (a + s * k)).symm
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a / 2) (s / 2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero, Nat.one_mul] at eqn
      change P (a + s * k) ↔ P (a / 2 + s / 2 * k)
      nth_rw 1 [← eqn]; exact double_label hp _
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3 * a + 1) / 2) (3 * s / 2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2 * a - 1) / 3) (2 * s / 3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9 * a - 1) (9 * s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a + s * k := by omega
      have g := gate (a, s) (by simp [gateForm]) (Or.inl rfl) h.2.2 h.1 h.2.1 pos mod
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9 * (a + s * k) - 1 = (9 * a - 1) + 9 * s * k by omega]
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a + 1) / 9) (s / 9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a + 1) / 9) (s / 9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a + 1) / 9 + s / 9 * k := by omega
      have g := gate ((a + 1) / 9, s / 9) (by simp [gateForm]) (Or.inr rfl) h.2.2
        (by omega) (by omega) pos mod
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9 * ((a + 1) / 9 + s / 9 * k) - 1 = a + s * k by omega]
    · contradiction
  · simp [stepForm] at hm

private theorem walk_label_sel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {fee : Form → Bool} {k : ℕ} (word : List ℕ) (x y : Form)
    (hw : follow fee x word = some y)
    (gate : ∀ g : Form, Occurs fee x word g → fee g = true →
      g.1 % 9 = 1 → g.2 % 9 = 0 → 0 < value g k → value g k % 9 = 1 →
      (P (value g k) ↔ P (9 * value g k - 1))) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil =>
    simpa [follow] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [follow] at hw
    cases e : stepForm fee x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      refine (move_label_sel hp (x := x) (op := op) ?_ z e).trans (ih z hw ?_)
      · intro g hg hop hfee h1 h2 hpos hmod
        exact gate g ⟨[], op, rest, x, rfl, hop, rfl, hg⟩ hfee h1 h2 hpos hmod
      · intro g hocc hfee h1 h2 hpos hmod
        obtain ⟨pre, op', post, f, hw', hop, hfol, hg⟩ := hocc
        refine gate g ⟨op :: pre, op', post, f, ?_, hop, ?_, hg⟩ hfee h1 h2 hpos hmod
        · simp [hw']
        · show follow fee x (op :: pre) = some f
          simp only [follow, e, Option.bind_some]
          exact hfol

private theorem g_label_sel {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {Ab Sb a s k : ℕ} {w : List ℕ} {y : Form}
    (gate : ∀ c, GateWord bl Ab Sb a s k w c → 0 < c → c % 9 = 1 →
      (P c ↔ P (9 * c - 1)))
    (h : follow (TriplingChargedClassRank.pay bl Ab Sb) (a, s) w = some y) :
    P (a + s * k) ↔ P (value y k) := by
  have hwalk := walk_label_sel hp (fee := TriplingChargedClassRank.pay bl Ab Sb)
    (k := k) w (a, s) y h ?_
  · exact hwalk
  · intro g hocc hfee h1 h2 hpos hmod
    obtain ⟨pre, op, post, f, hw', hop, hfol, hg⟩ := hocc
    exact gate (value g k) ⟨pre, op, post, f, hw', hop, hfol,
      by rw [← hg]; exact hfee, by rw [← hg]; exact h1, by rw [← hg]; exact h2,
      by rw [hg]⟩ hpos hmod

private theorem gPlain_sound_sel {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s F den k : ℕ} {w : List ℕ}
    (h : gPlain bl a s F den w = true)
    (gate : ∀ c, GateLeaf bl F (.word w) a s k c → 0 < c → c % 9 = 1 →
      (P c ↔ P (9 * c - 1))) :
    ∃ y, 0 < y ∧ den * y < F * (a + s * k) ∧ (P (a + s * k) ↔ P y) ∧
      LeafSucc bl F (.word w) a s k y := by
  obtain ⟨x, hx, pos, fee⟩ := finish_sound h k
  refine ⟨value x k, pos, ?_, g_label_sel hp gate hx, ⟨x, hx, rfl⟩⟩
  have e : F * (a + s * k) = F * a + F * s * k := by ring
  rw [e]; exact fee

private theorem gFork_sound_sel {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s F den k : ℕ} {pre wa wb : List ℕ}
    (h : gFork bl a s F den pre wa wb = true)
    (gate : ∀ c, GateLeaf bl F (.fork pre wa wb) a s k c → 0 < c → c % 9 = 1 →
      (P c ↔ P (9 * c - 1))) :
    ∃ y, 0 < y ∧ den * y < F * (a + s * k) ∧ (P (a + s * k) ↔ P y) ∧
      LeafSucc bl F (.fork pre wa wb) a s k y := by
  unfold gFork at h
  cases hx : follow (TriplingChargedClassRank.pay bl (F * a) (F * s)) (a, s) pre with
  | none => simp [hx] at h
  | some x =>
    simp only [hx, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd, even⟩, fa⟩, fb⟩ := h
    have first : P (a + s * k) ↔ P (value x k) :=
      g_label_sel hp (fun c hc => gate c (Or.inl hc)) hx
    have vodd : value x k % 2 = 1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya, hya, posa, feea⟩ := finish_sound fa k
    obtain ⟨yb, hyb, posb, feeb⟩ := finish_sound fb k
    have la := g_label_sel hp
      (fun c hc => gate c (Or.inr ⟨x, hx, Or.inl hc⟩)) hya
    have lb := g_label_sel hp
      (fun c hc => gate c (Or.inr ⟨x, hx, Or.inr hc⟩)) hyb
    have va : value ((x.1 - 1) / 2, x.2 / 2) k = (value x k - 1) / 2 := by
      change (x.1 - 1) / 2 + x.2 / 2 * k = (x.1 + x.2 * k - 1) / 2
      have hs : x.2 * k = 2 * (x.2 / 2 * k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2 * x.1 + 1, 2 * x.2) k = 2 * value x k + 1 := by
      change 2 * x.1 + 1 + 2 * x.2 * k = 2 * (x.1 + x.2 * k) + 1
      ring
    -- `la`/`lb` start from the continuation leaf values; rewrite to fork values
    have la' : P ((value x k - 1) / 2) ↔ P (value ya k) := by
      have e1 : (x.1 - 1) / 2 + x.2 / 2 * k = (value x k - 1) / 2 := va
      rwa [e1] at la
    have lb' : P (2 * value x k + 1) ↔ P (value yb k) := by
      have e2 : 2 * x.1 + 1 + 2 * x.2 * k = 2 * value x k + 1 := vb
      rwa [e2] at lb
    have e : F * (a + s * k) = F * a + F * s * k := by ring
    rcases tower_fork hp vodd with t | t
    · exact ⟨value ya k, posa, by rw [e]; exact feea, first.trans (t.trans la'),
        ⟨x, hx, Or.inl ⟨ya, hya, rfl⟩⟩⟩
    · exact ⟨value yb k, posb, by rw [e]; exact feeb, first.trans (t.trans lb'),
        ⟨x, hx, Or.inr ⟨yb, hyb, rfl⟩⟩⟩

/-- Every point of an accepted cover descends, querying only `GateLeaf` gates. -/
theorem gSafe_sound_sel {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {F den : ℕ}
    (t : NCover) (a s k : ℕ) (h : gSafe bl F den t a s = true)
    (gate : ∀ c, GateLeaf bl F t a s k c → 0 < c → c % 9 = 1 →
      (P c ↔ P (9 * c - 1))) :
    ∃ y, 0 < y ∧ den * y < F * (a + s * k) ∧ (P (a + s * k) ↔ P y) ∧
      LeafSucc bl F t a s k y := by
  induction t generalizing a s k with
  | word w =>
    simp only [gSafe] at h
    exact gPlain_sound_sel hp h gate
  | fork p wa wb =>
    simp only [gSafe] at h
    exact gFork_sound_sel hp h gate
  | two l r hl hr =>
    simp only [gSafe, Bool.and_eq_true] at h
    obtain ⟨j, e⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rcases e with e | e
    · have eq : a + s * k = a + 2 * s * j := by rw [e]; ring
      obtain ⟨y, ypos, ylt, lab, succ⟩ := hl _ _ _ h.1 (fun c hc hpos hmod =>
        gate c (by simp only [GateLeaf, if_pos (by omega : k % 2 = 0),
          show k / 2 = j by omega]; exact hc) hpos hmod)
      exact ⟨y, ypos, by rwa [eq], by rwa [← eq] at lab,
        by simp only [LeafSucc, if_pos (by omega : k % 2 = 0), show k / 2 = j by omega]; exact succ⟩
    · have eq : a + s * k = a + s + 2 * s * j := by rw [e]; ring
      obtain ⟨y, ypos, ylt, lab, succ⟩ := hr _ _ _ h.2 (fun c hc hpos hmod =>
        gate c (by simp only [GateLeaf, if_neg (by omega : ¬k % 2 = 0),
          show k / 2 = j by omega]; exact hc) hpos hmod)
      exact ⟨y, ypos, by rwa [eq], by rwa [← eq] at lab,
        by simp only [LeafSucc, if_neg (by omega : ¬k % 2 = 0), show k / 2 = j by omega]; exact succ⟩
  | three l m r hl hm hr =>
    simp only [gSafe, Bool.and_eq_true] at h
    obtain ⟨j, e⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
    rcases e with e | e | e
    · have eq : a + s * k = a + 3 * s * j := by rw [e]; ring
      obtain ⟨y, ypos, ylt, lab, succ⟩ := hl _ _ _ h.1.1 (fun c hc hpos hmod =>
        gate c (by simp only [GateLeaf, if_pos (by omega : k % 3 = 0),
          show k / 3 = j by omega]; exact hc) hpos hmod)
      exact ⟨y, ypos, by rwa [eq], by rwa [← eq] at lab,
        by simp only [LeafSucc, if_pos (by omega : k % 3 = 0), show k / 3 = j by omega]; exact succ⟩
    · have eq : a + s * k = a + s + 3 * s * j := by rw [e]; ring
      obtain ⟨y, ypos, ylt, lab, succ⟩ := hm _ _ _ h.1.2 (fun c hc hpos hmod =>
        gate c (by simp only [GateLeaf, if_neg (by omega : ¬k % 3 = 0),
          if_pos (by omega : k % 3 = 1), show k / 3 = j by omega]; exact hc) hpos hmod)
      exact ⟨y, ypos, by rwa [eq], by rwa [← eq] at lab,
        by simp only [LeafSucc, if_neg (by omega : ¬k % 3 = 0),
          if_pos (by omega : k % 3 = 1), show k / 3 = j by omega]; exact succ⟩
    · have eq : a + s * k = a + 2 * s + 3 * s * j := by rw [e]; ring
      obtain ⟨y, ypos, ylt, lab, succ⟩ := hr _ _ _ h.2 (fun c hc hpos hmod =>
        gate c (by simp only [GateLeaf, if_neg (by omega : ¬k % 3 = 0),
          if_neg (by omega : ¬k % 3 = 1), show k / 3 = j by omega]; exact hc) hpos hmod)
      exact ⟨y, ypos, by rwa [eq], by rwa [← eq] at lab,
        by simp only [LeafSucc, if_neg (by omega : ¬k % 3 = 0),
          if_neg (by omega : ¬k % 3 = 1), show k / 3 = j by omega]; exact succ⟩

private theorem interval_base {bl : List (ℕ × ℕ)} {t : NCover} {P : ℕ → Prop}
    (x : ℕ) (hx : x ≤ Nat.zero) (hpos : 0 < x) (hgate : (∀ c, Queried bl t x c → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1)))) :
    P x ↔ P 1 := by
  have hx0 : x = 0 := Nat.le_zero.mp hx
  subst hx0
  exact absurd hpos (by simp)

private theorem interval_step {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (fuel : ℕ)
    (ih : ∀ x : ℕ, x ≤ fuel → 0 < x → (∀ c, Queried bl t x c → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1))) → (P x ↔ P 1))
    (x : ℕ) (hx : x ≤ Nat.succ fuel) (hpos : 0 < x) (hgate : (∀ c, Queried bl t x c → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1)))) :
    P x ↔ P 1 := by
  by_cases hx1 : x = 1
  · subst hx1; exact Iff.rfl
  · have hx2 : 2 ≤ x := by omega
    obtain ⟨y, ypos, ylt, lab, succ⟩ := gSafe_sound_sel hp t 2 1 (x - 2) ht
      (fun c hc hpos hmod => hgate c (Queried.here hx2 hc) hpos hmod)
    have e : 2 + 1 * (x - 2) = x := by omega
    rw [e] at lab ylt
    have hylt : y < x := by omega
    have hyfuel : y ≤ fuel := by omega
    exact lab.trans (ih y hyfuel ypos (fun c hc hpos hmod =>
      hgate c (Queried.step hx2 ypos hylt succ hc) hpos hmod))

private theorem interval_aux {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (fuel x : ℕ), x ≤ fuel → 0 < x → (∀ c, Queried bl t x c → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1))) → (P x ↔ P 1) :=
  fun fuel => @Nat.rec
    (fun fuel : ℕ => ∀ x : ℕ, x ≤ fuel → 0 < x → (∀ c, Queried bl t x c → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1))) → (P x ↔ P 1))
    (@interval_base bl t P)
    (interval_step ht hp)
    fuel

/-- Selective interval lemma: comparisons at queried helpers only. -/
theorem interval_of_selective {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (pos : 0 < x)
    (gate : (∀ c, Queried bl t x c → 0 < c → c % 9 = 1 → (P c ↔ P (9 * c - 1)))) :
    P x ↔ P 1 :=
  interval_aux ht hp x x le_rfl pos gate

/-- Selective stop: funding only the queried helpers suffices. -/
theorem stop_selective {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1 = true)
    {W : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b x : ℕ} (pos : 0 < x) (below : TriplingAgreementBelowWith W P b)
    (fund : ∀ c, Queried bl t x c → W c < W b) :
    P x ↔ P 1 :=
  interval_of_selective ht hp pos
    (fun c hc hpos hmod => below c hpos hmod (fund c hc))

/-- Selective stop at the checked 38-cover with the joint marks. -/
theorem stop_selective_cover {W : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {b x : ℕ} (pos : 0 < x) (below : TriplingAgreementBelowWith W P b)
    (fund : ∀ c, Queried TriplingJoint224225Seven.marks
      TriplingJoint224225SevenInterval.cover x c → W c < W b) :
    P x ↔ P 1 :=
  stop_selective TriplingJoint224225SevenInterval.checked hp pos below fund

end CollatzConjecture.SelectiveInterval
